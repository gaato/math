module

public import ArithmeticDerivative.Conjectures.Collisions.Steps
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Controlling the logarithm of a reduced input

The bound on n+1 from the elementary argument yields a logarithmic
bound with the same quality parameter T.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ}

/-- The drop dominates the local logarithm and the initial slope simultaneously. -/
structure GoodDrop (d : ℕ → ℤ) (n T : ℕ) : Prop where
  index : T < n
  start : 0 < d n
  large : (T : ℤ) < dropAt d n
  slope : (T : ℤ) * d n < (n : ℤ) * dropAt d n
  log : (T : ℝ) * Real.log ↑(n+1) < (dropAt d n : ℝ)

theorem GoodDrop.mono {n T S : ℕ} (g : GoodDrop d n T) (h : S ≤ T) : GoodDrop d n S := by
  refine ⟨by have := g.index; omega, g.start, by have := g.large; omega, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.start.le).trans_lt g.slope
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega)))).trans_lt g.log

/-- Use log(n+1) ≤ log(k+1) + k log u ≤ (1+u) k. -/
theorem SteepDrop.good {n T : ℕ} (g : SteepDrop d n T) : GoodDrop d n T := by
  refine ⟨g.index, g.start, g.large, g.slope, ?_⟩
  obtain ⟨u, k, hu, hhi, hd⟩ := g.size
  have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have he : Real.log ↑(n+1) ≤ (1 + (u : ℝ)) * k := by
    refine (Real.log_le_log (by positivity) (show (↑(n+1) : ℝ) ≤ ↑((k + 1) * u ^ k)
      by exact_mod_cast hhi)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have e₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ↑(k + 1) by positivity)
    rw [Nat.cast_add, Nat.cast_one] at e₁ ⊢
    have e₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu')
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [e₁, e₂, Nat.cast_nonneg (α := ℝ) k]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg T)).trans_lt ?_
  rw [← mul_assoc]
  exact_mod_cast hd

end ArithmeticDerivative.Collision
