module

public import ArithmeticDerivative.RationalDynamics.Image
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The recurrence of the logarithmic derivative and its products
-/

@[expose] public section
namespace ArithmeticDerivative
open Function Finset

/-- The evolution of x'/x, on both integer and rational orbits. -/
def slopeStep (s : ℚ) := s + Lq s

@[simp] theorem slopeStep_zero : slopeStep 0 = 0 := by simp [slopeStep]

theorem rational_slope_step (x : ℚ) : Lq (Dq x) = slopeStep (Lq x) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : Lq x = 0
  · simp [Dq,hy]
  exact Lq_mul hx hy

theorem rational_slope_iterate (x : ℚ) (i : ℕ) : Lq (Dq^[i] x) = slopeStep^[i] (Lq x) :=
  (show Semiconj Lq Dq slopeStep from rational_slope_step).iterate_right i x

theorem slope_step (n : ℕ) : L (D n) = slopeStep (L n) := by
  simpa using rational_slope_step n

theorem slope_iterate (n i : ℕ) : L (D^[i] n) = slopeStep^[i] (L n) :=
  (show Semiconj L D slopeStep from slope_step).iterate_right i n

theorem slope_zero_iff (a : ℕ) : L a = 0 ↔ a ≤ 1 := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have hd : D a = 0 := by
      apply Nat.cast_injective (R := ℚ)
      rw [cast_D,h,mul_zero,Nat.cast_zero]
    rcases (D_eq_zero_iff _).mp hd with rfl|rfl <;> decide
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> simp

theorem rational_iterate_nat (n i : ℕ) : Dq^[i] (n : ℚ) = (D^[i] n : ℚ) :=
  ((show Semiconj (Nat.cast : ℕ → ℚ) D Dq from fun n => (Dq_natCast n).symm).iterate_right i n).symm

theorem rational_iterate_neg (x : ℚ) (i : ℕ) : Dq^[i] (-x) = -Dq^[i] x :=
  ((show Function.Commute Neg.neg Dq from fun y => (Dq_neg y).symm).iterate_right i x).symm

namespace RationalDynamics

variable {s x y : ℚ}

theorem squarefree_step (hs : Squarefree s.den) : Squarefree (slopeStep s).den := by
  obtain ⟨x,_,rfl⟩ := image_iff.mpr hs
  rw [← rational_slope_step]
  exact slope_squarefree _

theorem squarefree_iterate (hs : Squarefree s.den) (i : ℕ) :
    Squarefree (slopeStep^[i] s).den := by
  induction i with
  | zero => exact hs
  | succ i ih => rw [iterate_succ_apply']; exact squarefree_step ih

/-- The product of the first i slopes, starting at s. -/
def gain (s : ℚ) (i : ℕ) : ℚ := ∏ j ∈ range i, slopeStep^[j] s

theorem gain_mul (x : ℚ) (i : ℕ) : Dq^[i] x = x * gain (Lq x) i := by
  induction i with
  | zero => simp [gain]
  | succ i ih =>
    rw [iterate_succ_apply',Dq,rational_slope_iterate,ih,gain,gain,prod_range_succ,mul_assoc]

theorem proportional (h : Lq x = Lq y) (i : ℕ) :
    x * Dq^[i] y = y * Dq^[i] x := by
  rw [gain_mul,gain_mul,h,mul_left_comm]

theorem gain_repeat {i : ℕ} (h : slopeStep^[i] (Lq x) = Lq x) (j : ℕ) :
    Dq^[i*j] x = x * (gain (Lq x) i)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : Lq (Dq^[i*j] x) = Lq x := by
      rw [rational_slope_iterate]
      exact (show IsPeriodicPt slopeStep i (Lq x) from h).mul_const j
    rw [Nat.mul_succ,add_comm,iterate_add_apply,gain_mul _ i,hs,ih,pow_succ,mul_assoc]

end RationalDynamics
end ArithmeticDerivative
