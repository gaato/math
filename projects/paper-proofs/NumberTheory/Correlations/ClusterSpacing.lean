module

public import NumberTheory.Correlations.ClosestPowers
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fourth-power spacing in every large interval

The only external input is the two-prime consequence of Maynard's
Theorem 3.4 for fixed translates on [x, 3x/2]. The admissible family,
its placement, and the passage to the minimum are proved here.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations

open Finset Filter Topology

/-- A specialization of Maynard, Dense clusters of primes in subsets,
Theorem 3.4, with m = 2, ε = 1/12 and y = x/2. The bound on x may
depend on the fixed translates. Infinitely many pairs would not suffice. -/
def PrimeClusters : Prop :=
  ∃ k : ℕ, ∀ t : Fin k → ℕ, StrictMono t →
    (∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ i, ¬ p ∣ b + t i) →
    ∀ᶠ x : ℕ in atTop, ∃ n : ℕ, x ≤ n ∧ n ≤ x + x/2 ∧
      ∃ i j, i < j ∧ (n + t i).Prime ∧ (n + t j).Prime

/-- A bounded gap somewhere in the upper half, for every sufficiently
large cutoff. Multiples of k! make admissibility explicit. -/
theorem PrimeClusters.upper_half (h : PrimeClusters) :
    ∃ D : ℕ, ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧ q - p ≤ D := by
  obtain ⟨k,h⟩ := h
  let t (i : Fin k) := k.factorial * (i.val+1)
  have mono : StrictMono t := fun _ _ hij =>
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) k.factorial_pos
  have adm (p : ℕ) (hp : p.Prime) : ∃ b : ℕ, ∀ i, ¬ p ∣ b + t i := by
    by_cases hpk : p ≤ k
    · refine ⟨1,fun i => ?_⟩
      have hd : p ∣ t i := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hpk) _
      rw [Nat.dvd_add_left hd]
      exact hp.not_dvd_one
    · refine ⟨0,fun i => ?_⟩
      unfold t
      rw [zero_add,hp.dvd_mul]
      exact not_or.mpr ⟨(mt hp.dvd_factorial.mp hpk),
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h t mono adm)
  refine ⟨k.factorial*k,?_⟩
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop (4*(k.factorial*k+2))] with M hm hb
  obtain ⟨n,hn,hn',i,j,hij,hp,hq⟩ := hN (M/2+1) (by omega)
  have ht : t j ≤ k.factorial*k := Nat.mul_le_mul_left _ j.isLt
  have hlt := mono hij
  exact ⟨_,_,hp,hq,by omega,by omega,by omega,by omega⟩

/-- The finitely many limits for gaps at most D give a uniform constant,
even when the particular gap changes with the cutoff. -/
theorem PrimeClusters.close_primes (h : PrimeClusters) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧
      |coefficient p - coefficient q| < B / (M:ℝ)^4 := by
  obtain ⟨D,gaps⟩ := h.upper_half
  have uniform : ∀ᶠ p : ℕ in atTop, ∀ d ∈ Iic D, scaled p d < 3*(D:ℝ)+1 := by
    apply (Iic D).eventually_all.mpr
    intro d hd
    exact (scaled_limit d).eventually (gt_mem_nhds (by
      linarith only [Nat.cast_le (α := ℝ) |>.mpr (mem_Iic.mp hd)]))
  obtain ⟨N,hN⟩ := eventually_atTop.mp uniform
  refine ⟨16 * (3*(D:ℝ)+1),by positivity,?_⟩
  filter_upwards [gaps,eventually_ge_atTop (2*N),eventually_gt_atTop 0] with M h hm hm'
  obtain ⟨p,q,hp,hq,hl,hpq,hqM,hd⟩ := h
  have hq' : (p+(q-p)).Prime := by rwa [Nat.add_sub_of_le hpq.le]
  have hx := (prime_scaled hp hq' (by omega)).trans_lt (hN p (by omega) _ (mem_Iic.mpr hd))
  rw [Nat.add_sub_of_le hpq.le] at hx
  refine ⟨p,q,hp,hq,hl,hpq,hqM,?_⟩
  rw [lt_div_iff₀ (by positivity),mul_comm]
  have hle : (M:ℝ)^4 ≤ (2*(q:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show M ≤ 2*q by omega)) _
  refine (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt ?_
  rw [mul_pow,mul_assoc,show (2:ℝ)^4 = 16 by norm_num]
  exact mul_lt_mul_of_pos_left hx (by norm_num)

/-- At every large cutoff the least spacing of two prime powers is
attained by primes and lies between two positive multiples of M⁻⁴. -/
theorem PrimeClusters.minimum (h : PrimeClusters) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ M : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ M ∧
      6 / (M:ℝ)^4 ≤ |coefficient p - coefficient q| ∧
      |coefficient p - coefficient q| < B / (M:ℝ)^4 ∧
      ∀ a b : ℕ, IsPrimePow a → IsPrimePow b → a < b → b ≤ M →
        |coefficient p - coefficient q| ≤ |coefficient a - coefficient b| := by
  obtain ⟨B,hB,hclose⟩ := h.close_primes
  refine ⟨B,hB,?_⟩
  filter_upwards [hclose,eventually_ge_atTop 5] with M hw hm
  obtain ⟨u,v,hu,hv,_,huv,hvM,hgap⟩ := hw
  obtain ⟨p,q,hp,hq,hlt,hqM,_,hmin⟩ := closest_powers hm
  have least (a b : ℕ) (ha : IsPrimePow a) (hb : IsPrimePow b) (hab : a < b) (hbM : b ≤ M) :
      |coefficient p - coefficient q| ≤ |coefficient a - coefficient b| := by
    rcases em (a ≠ p ∨ b ≠ q) with h|h
    · exact (hmin a b ha hb hab hbM h).le
    push Not at h
    rw [h.1,h.2]
  exact ⟨p,q,hp,hq,hlt,hqM,power_separation_six (prime_shift_power hp) (prime_shift_power hq)
    (hlt.le.trans hqM) hqM hlt.ne,
    (least u v (prime_shift_power hu) (prime_shift_power hv) huv hvM).trans_lt hgap,least⟩

end NumberTheory.Correlations
