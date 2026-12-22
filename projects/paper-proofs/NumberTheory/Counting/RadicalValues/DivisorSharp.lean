module

public import NumberTheory.Counting.RadicalValues.Reducible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp dependence on the number of coprime divisors

The first r nonnegative integers are roots, and zero is a double root.
At the cutoff Y = N^r every input from r to N contributes.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues

open Finset Polynomial Real Filter UniqueFactorizationMonoid

variable {r : ℕ}

/-- One extra copy of X leaves the radical unchanged at positive values. -/
def repeatedRoot (r : ℕ) : ℤ[X] := X * ∏ i ∈ range r, (X - C (i:ℤ))

theorem repeatedRoot_bound (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      ((radicalInputs (repeatedRoot r) x y).card : ℝ) ≤ A * x^σ * y^(1/(r:ℝ)) := by
  let : NeZero r := ⟨hr.ne'⟩
  let t : Fin r → ℚ := fun i => i.val
  have inj : Function.Injective t := fun _ _ h => Fin.ext (Nat.cast_injective h)
  let F : Fin r → ℚ[X] := fun i => X - C (t i)
  have hd (i) : 0 < (F i).natDegree := by simp [F]
  have hv (i) : F i ∣ (repeatedRoot r).map (Int.castRingHom ℚ) := by
    rw [repeatedRoot, Polynomial.map_mul, Polynomial.map_prod]
    apply dvd_mul_of_dvd_right
    convert dvd_prod_of_mem (fun j : ℕ =>
      (X - C (j:ℤ) : ℤ[X]).map (Int.castRingHom ℚ)) (mem_range.mpr i.isLt) using 1
    simp [F,t]
  simpa only [Fintype.card_fin] using
    coprime_factor_count F hd hv (pairwise_coprime_X_sub_C inj) hσ

private theorem repeatedRoot_eval {n : ℕ} (hn : r ≤ n) :
    (repeatedRoot r).eval (n:ℤ) = ((n * ∏ i ∈ range r, (n-i) : ℕ) : ℤ) := by
  rw [repeatedRoot,eval_mul,eval_X,eval_prod,Nat.cast_mul,Nat.cast_prod]
  congr 1
  exact prod_congr rfl fun i hi => by
    rw [eval_sub,eval_X,eval_C,Nat.cast_sub ((mem_range.mp hi).le.trans hn)]

theorem repeatedRoot_inputs (hr : 0 < r) (N : ℕ) :
    radicalInputs (repeatedRoot r) N ((N:ℝ)^r) = Icc r N := by
  ext n
  rw [radicalInputs,Nat.floor_natCast,mem_filter,mem_Icc,mem_Icc]
  constructor
  · rintro ⟨⟨_,hle⟩,hp,_⟩
    refine ⟨le_of_not_gt fun h => ?_,hle⟩
    have hz : (repeatedRoot r).eval (n:ℤ) = 0 := by
      rw [repeatedRoot,eval_mul,eval_prod]
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_range.mpr h) (by simp))
    exact hp.ne' hz
  rintro ⟨hn,hN⟩
  let u := ∏ i ∈ range r, (n-i)
  have hu : 0 < u := prod_pos fun i hi => Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hn)
  have huN : u ≤ N^r := by
    simpa only [card_range] using prod_le_pow_card (range r) (fun i => n-i) N
      (fun i _ => (Nat.sub_le n i).trans hN)
  have hd : n ∣ u := by
    simpa using dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hr)
  have hv : n*u ∣ u^2 := by rw [sq]; exact mul_dvd_mul_right hd _
  have hrad := radical_dvd_radical hv (pow_ne_zero _ hu.ne')
  rw [radical_pow _ (by decide : (2:ℕ) ≠ 0)] at hrad
  have low := hr.trans_le hn
  refine ⟨⟨low,hN⟩,?_,?_⟩
  · rw [repeatedRoot_eval hn]
    exact_mod_cast Nat.mul_pos low hu
  · rw [values,repeatedRoot_eval hn,Int.natAbs_natCast]
    exact_mod_cast (Nat.le_of_dvd hu (hrad.trans radical_dvd_self)).trans huN

/-- A uniform bound with exponents σ, θ costs at least one power of N
on the diagonal (N, N^r). -/
theorem repeatedRoot_necessary (hr : 0 < r) {σ θ A : ℝ}
    (h : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      ((radicalInputs (repeatedRoot r) x y).card : ℝ) ≤ A * x^σ * y^θ) :
    1 ≤ σ + r*θ := by
  by_contra! he
  have ht := (tendsto_rpow_atTop (sub_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,hbig⟩ := ((eventually_ge_atTop (2*r)).and
    (ht.eventually (eventually_gt_atTop (2*A)))).exists
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hx
  have hupper := h N ((N:ℝ)^r) hx (one_le_pow₀ hx)
  rw [repeatedRoot_inputs hr,Nat.card_Icc,← rpow_natCast_mul hp.le,
    mul_assoc,← rpow_add hp] at hupper
  have hl : (N:ℝ) ≤ 2 * (↑(N+1-r : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 2 * (N+1-r) by omega)
  change 2*A < (N:ℝ)^(1-(σ+r*θ)) at hbig
  have hi := mul_lt_mul_of_pos_right hbig (rpow_pos_of_pos hp (σ+r*θ))
  rw [← rpow_add hp,sub_add_cancel,rpow_one,mul_assoc] at hi
  exact hi.not_ge (hl.trans (mul_le_mul_of_nonneg_left hupper (by norm_num)))

/-- Allowing every positive loss on the input length still cannot lower 1/r. -/
theorem repeatedRoot_optimal (hr : 0 < r) {θ : ℝ}
    (h : ∀ σ : ℝ, 0 < σ → ∃ A : ℝ, 0 < A ∧ ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      ((radicalInputs (repeatedRoot r) x y).card : ℝ) ≤ A * x^σ * y^θ) :
    1/(r:ℝ) ≤ θ := by
  rw [div_le_iff₀' (by positivity)]
  by_contra! he
  obtain ⟨_,_,hA⟩ := h ((1-r*θ)/2) (by linarith)
  linarith [repeatedRoot_necessary hr hA]

end NumberTheory.Counting.RadicalValues
