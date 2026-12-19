module

public import NumberTheory.PrimeSets
public import NumberTheory.RationalHeight.Finite
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Operator estimates and rational dilations
The height estimate controls exceptional solutions. Density of the other
solutions only needs an elementary mesh of rationals with prescribed units.
-/

@[expose] public section
namespace NumberTheory
open Finset

theorem PrimeSet.union {s t : Finset ℕ} (hs : PrimeSet s) (ht : PrimeSet t) :
    PrimeSet (s ∪ t) := by
  intro p hp
  exact (mem_union.mp hp).elim (hs p) (ht p)

end NumberTheory

namespace ArithmeticDerivative.PartialQ

open NumberTheory.RationalHeight Finset

variable {p : ℕ} {a x : ℚ}

/-- The arithmetic partial derivative at one prime. -/
def dp (p : ℕ) (x : ℚ) :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

theorem dp_eq (hp : p.Prime) (x : ℚ) : dp p x = x*(padicValRat p x : ℚ)/p := by
  rw [dp,padicValRat_def,padicValInt,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem dp_estimate (hp : p.Prime) : Estimate (dp p) p 1 1 := by
  refine ⟨hp.pos,fun x => ⟨_,dp_eq hp x,?_⟩⟩
  simpa using val_bits hp x

open NumberTheory NumberTheory.RationalHeight
open Finset

/-- A rational multiplier invisible to all primes in the support. -/
def Off (s : Finset ℕ) (c : ℚ) : Prop := c ≠ 0 ∧ ∀ p ∈ s, padicValRat p c = 0

theorem Off.mono {s t : Finset ℕ} {c : ℚ} (h : Off s c) (ht : t ⊆ s) : Off t c :=
  ⟨h.1,fun p hp => h.2 p (ht hp)⟩

/-- An executable operator with a quantitative bound and a finite list
of primes controlling equivariance. -/
structure Op where
  run : ℚ → ℚ
  den : ℕ
  coeff : ℕ
  degree : ℕ
  support : Finset ℕ
  primes : PrimeSet support
  estimate : Estimate run den coeff degree
  scale : ∀ {c}, Off support c → ∀ x, run (c*x) = c * run x

namespace Op

instance : CoeFun Op (fun _ => ℚ → ℚ) := ⟨run⟩

def scalar (c : ℚ) : Op where
  run x := c*x
  den := c.den
  coeff := c.num.natAbs
  degree := 0
  support := ∅
  primes := by simp [PrimeSet]
  estimate := scalar_estimate _
  scale := fun _ _ => mul_left_comm ..

def axis (p : ℕ) (hp : p.Prime) : Op where
  run := dp p
  den := p
  coeff := 1
  degree := 1
  support := {p}
  primes := by simpa [PrimeSet]
  estimate := dp_estimate hp
  scale := by
    intro c hc x
    by_cases hx : x = 0
    · rw [hx,mul_zero,(dp_estimate hp).zero,mul_zero]
    have : Fact p.Prime := ⟨hp⟩
    rw [dp_eq hp,dp_eq hp,padicValRat.mul hc.1 hx,hc.2 p (mem_singleton_self _),zero_add]
    ring

def add (F G : Op) : Op where
  run x := F x + G x
  den := F.den*G.den
  coeff := F.coeff*G.den+G.coeff*F.den
  degree := max F.degree G.degree
  support := F.support ∪ G.support
  primes := F.primes.union G.primes
  estimate := F.estimate.add G.estimate
  scale := by
    intro c hc x
    rw [F.scale (hc.mono subset_union_left),G.scale (hc.mono subset_union_right),mul_add]

def neg (F : Op) : Op where
  run x := -(F x)
  den := F.den
  coeff := F.coeff
  degree := F.degree
  support := F.support
  primes := F.primes
  estimate := F.estimate.neg
  scale := by intro c hc x; rw [F.scale hc,mul_neg]

def sub (F G : Op) := F.add G.neg

def comp (G F : Op) : Op where
  run x := G (F x)
  den := F.den*G.den
  coeff := F.coeff*G.coeff*(F.den*(F.coeff+1)+(F.degree+1))^G.degree
  degree := F.degree+G.degree
  support := F.support ∪ G.support
  primes := F.primes.union G.primes
  estimate := G.estimate.comp F.estimate
  scale := by
    intro c hc x
    rw [F.scale (hc.mono subset_union_left),G.scale (hc.mono subset_union_right)]

theorem uniform (F : Op) {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ F x = a*x^j} := F.estimate.uniform_finite ha

theorem finite (F : Op) {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | F x = a} := F.estimate.fiber_finite ha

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

theorem dense_of_off {P : ℚ → Prop} (hs : PrimeSet s) (hx : x ≠ 0)
    (h : ∀ c, Off s c → P (c*x)) : Dense {y : ℚ | P y} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨a,ha⟩
  have hv : ((fun y => y*x) ⁻¹' U).Nonempty :=
    ⟨a/x, by simpa [Set.mem_preimage, div_mul_cancel₀ _ hx]⟩
  obtain ⟨c,hc,ht⟩ := (off_dense hs).exists_mem_open
    (hu.preimage (continuous_id.mul continuous_const)) hv
  exact ⟨_,ht,h c hc⟩

theorem Op.common_iff {F G : Op} (hF : F 1 = 0) (hG : G 1 = 0) (a b : ℚ) :
    Dense {x : ℚ | F x = a ∧ G x = b} ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · by_contra ha
      exact h.infinite ((F.finite ha).subset fun _ hx => hx.1)
    · by_contra hb
      exact h.infinite ((G.finite hb).subset fun _ hx => hx.2)
  · rintro ⟨rfl,rfl⟩
    apply dense_of_off (F.primes.union G.primes) (one_ne_zero : (1:ℚ) ≠ 0)
    intro c hc
    rw [F.scale (hc.mono subset_union_left),G.scale (hc.mono subset_union_right),hF,hG,mul_zero]
    exact ⟨rfl,rfl⟩

theorem Op.dense_iff_zero {F : Op} (hF : F 1 = 0) (a : ℚ) :
    Dense {x : ℚ | F x = a} ↔ a = 0 := by
  simpa only [and_self] using Op.common_iff hF hF a a

@[simp] theorem dp_one (p : ℕ) : dp p 1 = 0 := by simp [dp]

@[simp] theorem dp_zero (p : ℕ) : dp p 0 = 0 := by simp [dp]

end ArithmeticDerivative.PartialQ

namespace ArithmeticDerivative.HigherOperators

open ArithmeticDerivative.PartialQ

def partialD (p : ℕ) (x : ℚ) : ℚ :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

/-- Generators and operations for the arithmetic differential operators. -/
inductive BuiltOn (S : Set ℕ) : (ℚ → ℚ) → Prop where
  | scalar (a : ℚ) : BuiltOn S (fun x => a*x)
  | axis (p : ℕ) (hp : p.Prime) (hs : p ∈ S) : BuiltOn S (partialD p)
  | add {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f x + g x)
  | sub {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f x - g x)
  | comp {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f (g x))

abbrev Built := BuiltOn Set.univ

theorem asOp {P : Set ℕ} {f : ℚ → ℚ} (h : BuiltOn P f) :
    ∃ F : Op, F.run = f := by
  induction h with
  | scalar a => exact ⟨Op.scalar a,rfl⟩
  | axis p hp _ => exact ⟨Op.axis p hp,rfl⟩
  | add _ _ h g =>
    obtain ⟨F,rfl⟩ := h
    obtain ⟨G,rfl⟩ := g
    exact ⟨F.add G,rfl⟩
  | sub _ _ h g =>
    obtain ⟨F,rfl⟩ := h
    obtain ⟨G,rfl⟩ := g
    exact ⟨F.sub G,funext fun _ => (sub_eq_add_neg ..).symm⟩
  | comp _ _ h g =>
    obtain ⟨F,rfl⟩ := h
    obtain ⟨G,rfl⟩ := g
    exact ⟨F.comp G,rfl⟩

end ArithmeticDerivative.HigherOperators
