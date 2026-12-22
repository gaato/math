module

public import ArithmeticDerivative.Partial.Rational.Minimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Arbitrary multiplicity for a first-order affine equation

Multiplication by p^(pA) turns Dₚ(x) = 1 - Ax into a constant-level
problem. The record levels therefore also give the least positive A
giving at least k+2 solutions. At that first coefficient there are
exactly k+2 solutions and p does not divide A. A final example treats
the rational-function bound of Choque, Theorem 4.6.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open NumberTheory.ValuationEquations

variable {p : ℕ}

/-- A change of variables reduces the affine equation to a single fiber. -/
theorem affine_iff (hp : p.Prime) (A : ℕ) (x : ℚ) :
    dp p x = 1 - A*x ↔ dp p ((p : ℚ)^(p*A) * x) = (p : ℚ)^(p*A) := by
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hc := pow_ne_zero (p*A) hn
  have : Fact p.Prime := ⟨hp⟩
  suffices dp p ((p : ℚ)^(p*A) * x) = (p : ℚ)^(p*A) * (dp p x + A*x) by
    rw [this, mul_eq_left₀ hc, eq_sub_iff_add_eq]
  by_cases hx : x = 0
  · simp [hx, dp_eq hp]
  rw [dp_eq hp, dp_eq hp, padicValRat.mul hc hx, padicValRat.pow,
    padicValRat.self hp.one_lt, mul_one]
  push_cast
  field_simp
  ring

/-- Count using the index 1+pA without constructing the large target. -/
theorem affine_card (hp : p.Prime) (A : ℕ) :
    Set.ncard {x : ℚ | dp p x = 1 - A*x} = (levels p (↑(p*A : ℕ) + 1)).card := by
  let c := (p : ℚ)^(p*A)
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have he : {x : ℚ | dp p x = 1 - A*x} = (fun x => c*x) ⁻¹' {y : ℚ | dp p y = c} :=
    Set.ext (affine_iff hp A)
  have hl : level p c = ↑(p*A : ℕ) + 1 := by
    simpa only [c, zpow_natCast] using level_pow hp (↑(p*A : ℕ))
  rw [he, Set.ncard_preimage_of_injective_subset_range
    (fun _ _ h => mul_left_cancel₀ hc h) (fun y _ => ⟨y/c, mul_div_cancel₀ y hc⟩),
    ncard hp hc, hl]

/-- Coefficients indexed by the number of solutions beyond the first two. -/
def affineRecord (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => affineRecord p k + p^(p * affineRecord p k)

theorem affineRecord_unit (hp : p.Prime) (k : ℕ) : ¬p ∣ affineRecord p k := by
  induction k with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
    have h : affineRecord p k ≠ 0 := fun e => ih (e ▸ dvd_zero p)
    rw [affineRecord, ← Nat.dvd_add_iff_left (dvd_pow_self p (mul_ne_zero hp.ne_zero h))]
    exact ih

private theorem affine_level (p k : ℕ) :
    p * affineRecord p k + 1 = record p (k+2) := by
  induction k with
  | zero => simp [record, step, affineRecord, add_comm]
  | succ k ih =>
    rw [record, step, ← ih, affineRecord, pow_succ]
    ring

/-- Every multiplicity k+2 occurs with both coefficients p-adic units. -/
theorem affine_exact (hp : p.Prime) (k : ℕ) :
    Set.ncard {x : ℚ | dp p x = 1 - affineRecord p k*x} = k+2 := by
  rw [affine_card hp, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, affine_level, record_card hp.one_lt]

/-- The first coefficient giving at least k+2 solutions already gives
exactly that many. The comparison allows all natural coefficients. -/
theorem affine_minimum (hp : p.Prime) (k : ℕ) :
    IsLeast {A : ℕ | k+2 ≤ Set.ncard {x : ℚ | dp p x = 1 - A*x}} (affineRecord p k) := by
  refine ⟨(affine_exact hp k).ge, ?_⟩
  intro A h
  rw [Set.mem_ofPred, affine_card hp] at h
  have hl := pos_bound hp.one_lt (by positivity) h
  rw [← affine_level, Nat.cast_add, Nat.cast_one, add_le_add_iff_right] at hl
  exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp hl) hp.pos

/-- Choque's Theorem 4.6 gives a bound of two for degrees (2,1).
All three witnesses avoid the pole, independently of division at zero. -/
theorem rationalCounterexample :
    ∀ x ∈ ({1, 2, 5} : Set ℚ), 2*x + 2 ≠ 0 ∧
      dp 5 x = ((x-1)*(x-2)) / (2*x+2) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

end ArithmeticDerivative.PartialQ
