module

public import NumberTheory.Counting.RadicalValues.NeighbourCount
public import NumberTheory.Counting.RankSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moving radical cutoff at the larger endpoint
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open Real

def Moving (α : ℝ) (c : ℕ) := NextToPower ⌊(c:ℝ)^α⌋₊ c

private theorem subset {α : ℝ} (hα : 0 ≤ α) (X : ℕ) :
    (Icc 1 X).filter (Moving α) ⊆ neighbours X ⌊(X:ℝ)^α⌋₊ := by
  intro c hc
  obtain ⟨hm,q,j,x,hq,hj,hh,hr,he,hn⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hm,q,j,x,hq,hj,hh,hr.trans (Nat.floor_mono ?_),he,hn⟩
  exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr (mem_Icc.mp hm).2) hα

private theorem count_at {α u : ℝ} (hα : 0 ≤ α) (hu : 1/10 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (((Icc 1 X).filter (Moving α)).card:ℝ) ≤ C*(X:ℝ)^(max 2 (5*α)*u) := by
  obtain ⟨C,hC,h⟩ := neighbour_count hu
  refine ⟨C,hC,fun X => ?_⟩
  rcases X.eq_zero_or_pos with rfl|hx
  · simp only [show Icc 1 0 = (∅ : Finset ℕ) by decide,filter_empty,card_empty,Nat.cast_zero]
    positivity
  let Y := ⌊(X:ℝ)^α⌋₊
  apply (Nat.cast_le.mpr (card_le_card (subset hα X))).trans
  apply (h X Y).trans
  rw [rpow_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply rpow_le_rpow (by positivity) _ (by linarith)
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  rw [Nat.cast_max,Nat.cast_pow,Nat.cast_pow]
  apply max_le
  · rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hx' (by push_cast; exact le_max_left ..)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg Y) (Nat.floor_le (by positivity)) 5).trans
  rw [← rpow_mul_natCast (by positivity)]
  exact rpow_le_rpow_of_exponent_le hx' (by push_cast; rw [mul_comm]; exact le_max_right ..)

/-- At exponent α the convergence threshold is at most max(1/5, α/2). -/
theorem moving_summable {α s : ℝ} (hα : 0 ≤ α) (hs : max (1/5) (α/2) < s) :
    Summable (fun c : ℕ => if Moving α c then (c:ℝ)^(-s) else 0) := by
  have hp : 0 < max 2 (5*α) := by positivity
  have h : 1/10 < s/max 2 (5*α) := by
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
    rw [lt_div_iff₀ hp]
    rcases le_total 2 (5*α) with h|h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h]; linarith
  obtain ⟨u,hu,ht⟩ := exists_between h
  have h' := (lt_div_iff₀ hp).mp ht
  rw [mul_comm] at h'
  have hu' : 0 < u := by linarith
  obtain ⟨C,hC,hb⟩ := count_at hα hu
  refine summable_of_count (P := Moving α) ?_ (by positivity) h' hC hb
  rintro c ⟨q,j,x,_,_,hx,_,_,he⟩
  omega

/-- For small α, the two-factor grouping improves the threshold to 2α/3. -/
theorem moving_summable_small {α s : ℝ} (hα : 0 ≤ α) (hs : α*(2/3) < s) :
    Summable (fun c : ℕ => if Moving α c then (c:ℝ)^(-s) else 0) := by
  obtain ⟨u,hu,ht⟩ := exists_between hs
  let σ := u-α*(2/3)
  have hσ : 0 < σ := sub_pos.mpr hu
  have hu' : 0 < u := lt_of_le_of_lt (by positivity) hu
  obtain ⟨C,hC,h⟩ := neighbour_small hσ
  refine summable_of_count (P := Moving α) ?_ hu' ht hC ?_
  · rintro c ⟨q,j,x,_,_,hx,_,_,he⟩
    omega
  intro X
  apply (Nat.cast_le.mpr (card_le_card (subset hα X))).trans
  apply (h X _).trans
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^α)) (by norm_num : (0:ℝ) ≤ 2/3))
    (by positivity : 0 ≤ C * (X:ℝ)^σ)).trans
  rcases X.eq_zero_or_pos with rfl|hp
  · rw [Nat.cast_zero,zero_rpow hσ.ne',mul_zero,zero_mul]
    positivity
  rw [mul_assoc,← rpow_mul (by positivity),← rpow_add (by positivity),
    show σ + α*(2/3) = u by unfold σ; ring]

end NumberTheory.Counting.RadicalValues
