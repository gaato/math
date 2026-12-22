module

public import ArithmeticDerivative.Pasten.ExceptionalSums
public import NumberTheory.Counting.RadicalValues.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the radical cutoff with the count of neighbouring powers
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Finset Generalized UniqueFactorizationMonoid
open scoped Classical

open Real Filter NumberTheory.Counting.RadicalValues

variable {ε s : ℝ}

private theorem from_moving {η : ℝ} (hη : 0 < η) (he : η < 2*ε)
    (hm : Summable (fun c : ℕ => if Moving (1/2-η) c then (c:ℝ)^(-s) else 0)) :
    Summable (obstructionWeight ε s) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Summable.of_norm_bounded_eventually_nat hm
  filter_upwards [ht.eventually (eventually_ge_atTop
    (threshold (min (min ((2*ε-η)/4) (1/2)) η)))] with c hc
  rw [obstructionWeight]
  split
  next hf =>
    obtain ⟨x,q,j,hn,hx,hm,hr⟩ := hf.small_pair hη he hc
    have hh : Moving (1/2-η) c :=
      ⟨q,j,x,hn.1.one_lt,hn.2.2.1,hx,Nat.le_floor hr.le,hn.2.2.2.symm,hm⟩
    rw [ite_eq_left hh,Real.norm_of_nonneg (by positivity)]
  rw [norm_zero]
  split <;> positivity

/-- Use the size of the radical even after restricting to neighbours
of powers. The exponent improves strictly on 1/4 for every ε > 0. -/
theorem obstruction_summable_of_neighbours (hε : 0 < ε)
    (hs : max (1/5) (1/4-ε) < s) :
    Summable (obstructionWeight ε s) := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
  obtain ⟨η,hl,hu⟩ := exists_between
    (show max 0 (1/2-2*s) < min (1/2) (2*ε) from
      max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨hη,hη'⟩ := max_lt_iff.mp hl
  obtain ⟨hp,he⟩ := lt_min_iff.mp hu
  exact from_moving hη he (moving_summable (by linarith) (max_lt h₁ (by linarith)))

/-- The complementary estimate for a low radical cutoff. -/
theorem obstruction_summable_two_thirds (hε : 0 < ε)
    (hs : 1/3-4*ε/3 < s) : Summable (obstructionWeight ε s) := by
  by_cases h : 1/4 ≤ ε
  · exact obstruction_summable_of_radical hε (by linarith)
  obtain ⟨η,hl,he⟩ := exists_between
    (show max 0 (1/2-3*s/2) < 2*ε from max_lt (by linarith) (by linarith))
  obtain ⟨hη,hη'⟩ := max_lt_iff.mp hl
  exact from_moving hη he (moving_summable_small (by linarith) (by linarith))

/-- Strict improvement over the basic count ends at the quarter endpoint.
At equality both thresholds are zero, so the strict test still requires s > 0. -/
theorem refined_threshold_iff :
    min (max (1/5) (1/4-ε)) (1/3-4*ε/3) < min (1/4) (1/2-2*ε) ↔
      0 < ε ∧ ε < 1/4 := by
  rw [min_lt_iff,max_lt_iff,lt_min_iff,lt_min_iff,lt_min_iff]
  constructor
  · rintro (⟨⟨_,hb⟩,ha,_⟩|⟨ha,hb⟩) <;> constructor <;> linarith
  · rintro ⟨ha,hb⟩
    by_cases he : ε ≤ 1/10
    · left
      exact ⟨⟨by norm_num,by linarith⟩,by linarith,by linarith⟩
    right
    constructor <;> linarith

/-- Use the stronger of the two complementary counts. -/
theorem obstruction_summable_refined (hε : 0 < ε)
    (hs : min (max (1/5) (1/4-ε)) (1/3-4*ε/3) < s) :
    Summable (obstructionWeight ε s) :=
  (min_lt_iff.mp hs).elim (obstruction_summable_of_neighbours hε)
    (obstruction_summable_two_thirds hε)

/-- Count each exceptional sum only once, even if δ varies with the triple. -/
theorem obstruction_count_refined (hε : 0 < ε)
    (hs : min (max (1/5) (1/4-ε)) (1/3-4*ε/3) < s) (hs' : 0 ≤ s) :
    ∃ C : ℝ, ∀ X : ℕ, ((exceptionalSums ε X).card:ℝ) ≤ C * (X:ℝ)^s :=
  obstruction_count_of_summable (obstruction_summable_refined hε hs) hs'

end ArithmeticDerivative.Pasten
