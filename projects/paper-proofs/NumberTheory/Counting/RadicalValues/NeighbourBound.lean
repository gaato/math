module

public import NumberTheory.Counting.RadicalValues.NeighbourCount
public import NumberTheory.Counting.RadicalValues.TwoCutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform count of distinct neighbours with two real cutoffs -/

public section
namespace NumberTheory.Counting.RadicalValues

open Real Finset

/-- Both upper bounds hold simultaneously, even when Y exceeds X. -/
theorem neighbour_uniform {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      ((neighbours ⌊X⌋₊ ⌊Y⌋₊).card:ℝ) ≤
        C*X^σ * min (max (X^((1:ℝ)/5)) (√Y)) (Y^((2:ℝ)/3)) := by
  classical
  obtain ⟨A,hA,ha⟩ := neighbour_count (s := 1/10+σ/10) (by linarith)
  obtain ⟨B,hB,hb⟩ := neighbour_small hσ
  refine ⟨max (max A 1) B,by positivity,fun X Y hx hy => ?_⟩
  have h₁ := Nat.floor_le (by positivity : 0 ≤ X)
  have h₂ := Nat.floor_le (by positivity : 0 ≤ Y)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ((hb _ _).trans ?_)
  · refine le_trans (b := max A 1 * X^σ * max (X^((1:ℝ)/5)) (√Y)) ?_ ?_
    · apply balance_count (k := 2) (by decide) (by norm_num) hx hy hA hσ
      · exact le_trans (Nat.cast_le.mpr ((card_le_card (filter_subset ..)).trans
          (by rw [Nat.card_Icc]; omega))) h₁
      have h := ha ⌊X⌋₊ ⌊Y⌋₊
      push_cast at h
      exact h.trans (by gcongr)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (by positivity)) (by positivity)
  gcongr
  exact le_max_right ..

/-- A quantitative lower bound from the squares alone. -/
theorem neighbour_sqrt_lower {X Y : ℝ} (hy : 36 ≤ Y) (hx : Y ≤ X) :
    √Y ≤ 2 * ((neighbours ⌊X⌋₊ ⌊Y⌋₊).card:ℝ) := by
  let N := (neighbours ⌊X⌋₊ ⌊Y⌋₊).card
  have hl : ⌊Y⌋₊ ≤ (N+2)^2 := by
    have h := Nat.lt_succ_sqrt' (⌊Y⌋₊-1)
    have h' : (⌊Y⌋₊-1).sqrt+1 ≤ N+2 :=
      Nat.add_le_add_right (neighbour_lower (Nat.floor_mono hx)) 1
    have h'' : ⌊Y⌋₊-1 < (N+2)^2 := h.trans_le (Nat.pow_le_pow_left h' 2)
    have hp := Nat.floor_pos.mpr (by linarith : 1 ≤ Y)
    omega
  have hl' : (⌊Y⌋₊:ℝ) ≤ ((N:ℝ)+2)^2 := by exact_mod_cast hl
  have h : √Y ≤ (N:ℝ)+3 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Nat.lt_floor_add_one Y, Nat.cast_nonneg (α := ℝ) N]⟩
  have : 6 ≤ √Y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  change √Y ≤ 2*(N:ℝ)
  linarith

end NumberTheory.Counting.RadicalValues
