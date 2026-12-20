module

public import NumberTheory.RationalHeight.Estimate
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A finite set for all nonhomogeneous power equations

Compare rational height after division by the nonzero input. Each
integer exponent other than one gives the same lower bound.
-/

@[expose] public section
namespace NumberTheory.RationalHeight

variable {f : ℚ → ℚ} {m C d : ℕ} {a x : ℚ} {j : ℤ}

namespace Estimate

theorem zero (hf : Estimate f m C d) : f 0 = 0 := by
  obtain ⟨z,h,_⟩ := hf.bound 0
  simpa using h

/-- No division at zero is used, even for negative exponents. -/
theorem power_bound (hf : Estimate f m C d) (ha : a ≠ 0)
    (hx : x ≠ 0) (he : f x = a*x^j) :
    height x ^ (j-1).natAbs ≤ m*height a*C * bits x^d := by
  obtain ⟨z,hz,h⟩ := hf.bound x
  have hm := hf.pos
  have hn : z ≠ 0 := by
    intro h'
    apply mul_ne_zero ha (zpow_ne_zero j hx)
    rw [← he,hz,h']
    simp
  have hv : x^(j-1) = (z : ℚ)/(m*a) := by
    rw [zpow_sub₀ hx,zpow_one]
    have h' := he.symm.trans hz
    field_simp at h' ⊢
    linear_combination h'
  calc
    _ = height ((z : ℚ)/(m*a)) := by rw [← hv,height_zpow]
    _ ≤ height (z : ℚ) * height (m*a) := height_div_le ..
    _ ≤ (C*bits x^d)*(m*height a) := by
      rw [height_int hn]
      exact Nat.mul_le_mul h (by simpa only [height_nat hm] using height_mul_le (m : ℚ) a)
    _ = _ := by ring

theorem solution_bound (hf : Estimate f m C d) (ha : a ≠ 0)
    (hx : x ≠ 0) (hj : j ≠ 1) (he : f x = a*x^j) :
    height x ≤ cutoff (m*height a*C) d :=
  height_cutoff_refined ((Nat.le_self_pow
    (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hj)) _).trans (hf.power_bound ha hx he))

/-- The same finite search works for all exponents except one. -/
theorem uniform_finite (hf : Estimate f m C d) (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ f x = a*x^j} := by
  refine ((height_finite (cutoff (m*height a*C) d)).insert 0).subset ?_
  rintro x ⟨j,hj,he⟩
  by_cases hx : x = 0
  · exact Or.inl hx
  exact Or.inr (hf.solution_bound ha hx hj he)

theorem finite (hf : Estimate f m C d) (ha : a ≠ 0) (hj : j ≠ 1) :
    Set.Finite {x : ℚ | f x = a*x^j} :=
  (hf.uniform_finite ha).subset fun _ h => ⟨j,hj,h⟩

theorem fiber_finite (hf : Estimate f m C d) (ha : a ≠ 0) :
    Set.Finite {x : ℚ | f x = a} := by
  simpa using hf.finite ha (by decide : (0 : ℤ) ≠ 1)

/-- A nonzero constant right hand side already gives a direct
archimedean bound by clearing the fixed multiplier denominator. -/
theorem size (hf : Estimate f m C d) (ha : a ≠ 0) (he : f x = a) :
    |x| ≤ m*|a| := by
  obtain ⟨z,hz,_⟩ := hf.bound x
  have hm := hf.pos
  have hn : z ≠ 0 := fun h => ha (by rw [← he,hz,h]; simp)
  have hz' : (1 : ℚ) ≤ |(z : ℚ)| := by
    have : (1 : ℤ) ≤ |z| := le_of_not_gt (mt Int.abs_lt_one_iff.mp hn)
    exact_mod_cast this
  rw [← he,hz,abs_div,abs_mul,abs_of_pos (by positivity : (0 : ℚ) < m),
    mul_div_cancel₀ _ (by positivity)]
  exact le_mul_of_one_le_right (abs_nonneg _) hz'

end Estimate

end NumberTheory.RationalHeight
