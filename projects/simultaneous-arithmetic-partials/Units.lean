module

public import ArithmeticDerivative.Partial.Rational.Search
public import NumberTheory.PrimeSets
public import Mathlib.Topology.Instances.Rat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rational dilations preserving a finite set of valuations

The density argument needs only multipliers of valuation zero at
each support prime. A rational grid gives such multipliers directly.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory Finset

/-- A rational multiplier invisible to all primes in the support. -/
def Off (s : Finset ℕ) (c : ℚ) : Prop := c ≠ 0 ∧ ∀ p ∈ s, padicValRat p c = 0

theorem Off.mono {s t : Finset ℕ} {c : ℚ} (h : Off s c) (ht : t ⊆ s) : Off t c :=
  ⟨h.1,fun p hp => h.2 p (ht hp)⟩

/-- A map equivariant under multiplication by units at its support primes. -/
structure Op where
  run : ℚ → ℚ
  support : Finset ℕ
  primes : PrimeSet support
  scale : ∀ {c}, Off support c → ∀ x, run (c*x) = c * run x

namespace Op

instance : CoeFun Op (fun _ => ℚ → ℚ) := ⟨run⟩

def axis (p : ℕ) (hp : p.Prime) : Op where
  run := dp p
  support := {p}
  primes := by simpa [PrimeSet]
  scale := by
    intro c hc x
    by_cases hx : x = 0
    · rw [hx,mul_zero,(dp_estimate hp).zero,mul_zero]
    have : Fact p.Prime := ⟨hp⟩
    rw [dp_eq hp,dp_eq hp,padicValRat.mul hc.1 hx,hc.2 p (mem_singleton_self _),zero_add]
    ring

end Op

variable {s : Finset ℕ} {c : ℚ}

theorem Off.div {d : ℚ} (hs : PrimeSet s) (hc : Off s c) (hd : Off s d) : Off s (c/d) := by
  refine ⟨div_ne_zero hc.1 hd.1,fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hs _ hp⟩
  rw [padicValRat.div hc.1 hd.1,hc.2 _ hp,hd.2 _ hp,sub_self]

/-- Ratios of positive integers congruent to 1 modulo the product of
the support primes are dense in the positive half-line. -/
theorem off_dense (hs : PrimeSet s) : Dense {c : ℚ | Off s c} := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hs p hp).pos
  have hpq : 0 < (P:ℚ) := by exact_mod_cast hP
  have ok (k : ℕ) : Off s (↑(P*k+1 : ℕ) : ℚ) := by
    refine ⟨by positivity,fun p hp => ?_⟩
    have hd : p ∣ P*k := dvd_mul_of_dvd_left (dvd_prod_of_mem id hp) k
    have hn : ¬p ∣ P*k+1 := fun hh => (hs p hp).not_dvd_one ((Nat.dvd_add_right hd).mp hh)
    rw [padicValRat.of_nat,← Nat.factorization_def _ (hs p hp),
      Nat.factorization_eq_zero_of_not_dvd hn,Nat.cast_zero]
  have H {a b : ℚ} (ha : 0 < b) (h : a < b) :
      ∃ c : ℚ, Off s c ∧ a < c ∧ c < b := by
    obtain ⟨u,hu,hb⟩ := exists_between (max_lt h ha)
    have hu' : 0 < u := (le_max_right ..).trans_lt hu
    obtain ⟨n,hn⟩ := exists_nat_gt (((P:ℚ)+1)/(b-u))
    let T := (↑(P*n+1 : ℕ):ℚ)
    have hT : 0 < T := by unfold T; positivity
    have hnt : (n:ℚ) ≤ T := by
      unfold T
      exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n hP).trans (Nat.le_succ _))
    have hgap := (div_lt_iff₀ (sub_pos.mpr hb)).mp (hn.trans_le hnt)
    let m := ⌊u*T/P⌋₊ + 1
    have hlow := (div_lt_iff₀ hpq).mp (Nat.lt_floor_add_one (u*T/P))
    have hhigh := (le_div_iff₀ hpq).mp (Nat.floor_le (show 0 ≤ u*T/P by positivity))
    refine ⟨_,(ok m).div hs (ok n),?_⟩
    rw [lt_div_iff₀ hT,div_lt_iff₀ hT]
    unfold m
    push_cast
    constructor <;> nlinarith [(le_max_left a 0).trans_lt hu]
  rw [dense_iff_exists_between]
  intro a b hab
  by_cases hb : 0 < b
  · exact H hb hab
  obtain ⟨c,hc,h₁,h₂⟩ := H (show 0 < -a by linarith) (neg_lt_neg hab)
  exact ⟨-c,⟨neg_ne_zero.mpr hc.1,fun p hp => by rw [padicValRat.neg,hc.2 p hp]⟩,
    by linarith,by linarith⟩

theorem dense_of_off {x : ℚ} {P : ℚ → Prop} (hs : PrimeSet s) (hx : x ≠ 0)
    (h : ∀ c, Off s c → P (c*x)) : Dense {y : ℚ | P y} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨a,ha⟩
  have hv : ((fun y => y*x) ⁻¹' U).Nonempty :=
    ⟨a/x, by simpa [Set.mem_preimage, div_mul_cancel₀ _ hx]⟩
  obtain ⟨c,hc,ht⟩ := (off_dense hs).exists_mem_open
    (hu.preimage (continuous_id.mul continuous_const)) hv
  exact ⟨_,ht,h c hc⟩

end ArithmeticDerivative.PartialQ
