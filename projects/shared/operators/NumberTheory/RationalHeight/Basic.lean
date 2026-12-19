module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive height and finite balls in the rationals
-/

@[expose] public section
namespace NumberTheory.RationalHeight

open Finset

/-- Naive multiplicative height, using the reduced fraction. -/
def height (x : ℚ) := max x.num.natAbs x.den

def ball (N : ℕ) : Finset ℚ :=
  ((((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ Ioc 0 N).image fun z => (z.1:ℚ)/z.2).filter fun x => height x ≤ N)

variable {x : ℚ} {N : ℕ}

theorem height_iff : height x ≤ N ↔ x.num.natAbs ≤ N ∧ x.den ≤ N := max_le_iff

@[simp] theorem mem_ball : x ∈ ball N ↔ height x ≤ N := by
  rw [ball,mem_filter,and_iff_right_iff_imp]
  intro h
  obtain ⟨hl,hr⟩ := height_iff.mp h
  refine mem_image.mpr ⟨(x.num,x.den),mem_product.mpr
    ⟨mem_Icc.mpr ?_,mem_Ioc.mpr ⟨x.den_pos,hr⟩⟩,x.num_div_den⟩
  dsimp
  omega

theorem height_finite (N : ℕ) : Set.Finite {x : ℚ | height x ≤ N} := by
  exact (ball N).finite_toSet.subset fun _ h => mem_ball.mpr h

end NumberTheory.RationalHeight
