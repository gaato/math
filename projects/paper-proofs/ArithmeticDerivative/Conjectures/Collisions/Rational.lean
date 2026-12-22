module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite collision criterion for rational logarithmic derivatives

After normalizing L(r) = 1, the prime denominators can be cleared separately:
reduce each signed exponent modulo the denominator of L(p). The remaining
integer can be supplied by a power of r if the drop covers the residue cost.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision.Rational
open Finset

variable {L : ℕ → ℚ}

/-- Complete additivity only on positive inputs, with no condition at zero. -/
def AdditiveSlope (L : ℕ → ℚ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → L (x*y) = L x + L y

/-- Cost of representing a residue using the primes of n. -/
def cost (L : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ p ∈ n.primeFactors, |((L p).num : ℚ)|

theorem AdditiveSlope.power (h : AdditiveSlope L) {p : ℕ} (hp : 0 < p) (r : ℕ) :
    L (p^r) = r * L p := by
  induction r with
  | zero =>
    have he := h 1 1 Nat.one_pos Nat.one_pos
    simp only [one_mul] at he
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ r ih =>
    rw [pow_succ, h _ _ (pow_pos hp _) hp, ih, Nat.cast_succ, add_mul, one_mul]

private theorem digit (x : ℚ) (t : ℤ) :
    ∃ r : ℕ, ∃ z : ℤ, (t:ℚ)*x = r*x + z ∧ (r:ℚ)*x ≤ |(x.num:ℚ)| := by
  have hd : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  let r := (t % x.den).toNat
  have hr : (r:ℤ) = t % x.den := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have hle : (r:ℤ) ≤ x.den := hr.le.trans (Int.emod_lt_of_pos _ hd).le
  have hx := x.den_mul_eq_num
  refine ⟨r,(t / x.den)*x.num,?_,?_⟩
  · have ht : (t:ℚ) = r + (x.den:ℚ) * ((t / x.den : ℤ):ℚ) := by
      exact_mod_cast (show t = (r:ℤ) + x.den * (t / x.den) by rw [hr, Int.emod_add_mul_ediv])
    rw [Int.cast_mul, ← hx]
    linear_combination x * ht
  · calc
      _ ≤ |(r:ℚ)*x| := le_abs_self _
      _ = (r:ℚ)*|x| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (x.den:ℚ)*|x| := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (abs_nonneg _)
      _ = _ := by
        simpa only [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ x.den by positivity)] using congrArg abs hx

private theorem represent (h : AdditiveSlope L) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 0 < p) (e : ℕ → ℕ) (t : ℤ) :
    ∃ w : ℕ, 0 < w ∧ ∃ z : ℤ,
      (t:ℚ)*L (∏ p ∈ s, p ^ e p) = L w + z ∧ L w ≤ ∑ p ∈ s, |((L p).num:ℚ)| := by
  induction s using Finset.induction_on with
  | empty =>
    have ho : L 1 = 0 := by simpa using h.power Nat.one_pos 0
    exact ⟨1,Nat.one_pos,0,by simp [ho],by simp [ho]⟩
  | @insert p s hn ih =>
    have hpos := hp p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, 0 < q := fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨w,hw,z,hz,hl⟩ := ih hs
    obtain ⟨r,d,hd,hr⟩ := digit (L p) (t * e p)
    refine ⟨p^r*w,mul_pos (pow_pos hpos _) hw,d+z,?_,?_⟩
    · have hprod : 0 < ∏ q ∈ s, q ^ e q :=
        Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun q hq => (pow_pos (hs q hq) _).ne')
      rw [prod_insert hn,h _ _ (pow_pos hpos _) hprod,
        h _ _ (pow_pos hpos _) hw,h.power hpos,h.power hpos,Int.cast_add]
      rw [Int.cast_mul,Int.cast_natCast] at hd
      linear_combination hd + hz
    · rw [h _ _ (pow_pos hpos _) hw,h.power hpos,sum_insert hn]
      exact add_le_add hr hl

theorem residue (h : AdditiveSlope L) {n : ℕ} (hn : 0 < n) (t : ℤ) :
    ∃ w : ℕ, 0 < w ∧ ∃ z : ℤ, (t:ℚ)*L n = L w + z ∧ L w ≤ cost L n := by
  have he := represent h n.primeFactors (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
    n.factorization t
  rwa [← Nat.prod_primeFactors_pow_factorization hn.ne'] at he

/-- A prescribed divisor m of the gap can be inserted as m^den(L(m)).
It costs exactly the integer num(L(m)). -/
theorem match_drop (h : AdditiveSlope L) {r m n : ℕ} (hr : 0 < r) (hu : L r = 1)
    (hm : 0 < m) (hn : 0 < n)
    (hd : cost L n + cost L (n+1) + (L m).num ≤ n * L n - (n+1:ℕ) * L (n+1)) :
    ∃ c : ℕ, 0 < c ∧ m ∣ c ∧ L c = n * L n - (n+1:ℕ) * L (n+1) := by
  obtain ⟨u,hu',i,hi,ha⟩ := residue h hn n
  obtain ⟨v,hv,j,hj,hb⟩ := residue h (Nat.succ_pos n) (-↑(n+1:ℕ))
  rw [Int.cast_natCast] at hi
  rw [Int.cast_neg,Int.cast_natCast] at hj
  let z := i+j-(L m).num
  have hz : (0:ℚ) ≤ z := by unfold z; push_cast; linarith
  have he : (z.toNat:ℚ) = (i:ℚ)+j-(L m).num := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast hz)
  refine ⟨m^(L m).den * (u*v*r^z.toNat),by positivity,
    dvd_mul_of_dvd_left (dvd_pow dvd_rfl (L m).den_ne_zero) _,?_⟩
  rw [h _ _ (by positivity) (by positivity),h _ _ (mul_pos hu' hv) (by positivity),
    h _ _ hu' hv,h.power hm,h.power hr,hu,mul_one,he,Rat.den_mul_eq_num]
  linarith

theorem collision_of_match (h : AdditiveSlope L) {c n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (he : L c = n * L n - (n+1:ℕ) * L (n+1)) :
    (↑(c*n):ℚ)*L (c*n) = (↑(c*(n+1)):ℚ)*L (c*(n+1)) := by
  rw [h _ _ hc hn,h _ _ hc (Nat.succ_pos n),he]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one]
  ring

/-- Finite step of Theorem 4.1. The derivative is n ↦ n L(n). -/
theorem collision_of_drop (h : AdditiveSlope L) (h₂ : L 2 = 1)
    {n : ℕ} (hn : 0 < n)
    (hd : cost L n + cost L (n+1) ≤ n * L n - (n+1:ℕ) * L (n+1)) :
    ∃ c : ℕ, 0 < c ∧ (↑(c*n):ℚ)*L (c*n) = (↑(c*(n+1)):ℚ)*L (c*(n+1)) := by
  have h₁ : L 1 = 0 := by simpa using h.power Nat.one_pos 0
  obtain ⟨c,hc,_,he⟩ := match_drop h (by decide : 0 < 2) h₂ Nat.one_pos hn
    (by simpa [h₁] using hd)
  exact ⟨c,hc,collision_of_match h hc hn he⟩

end ArithmeticDerivative.Collision.Rational
