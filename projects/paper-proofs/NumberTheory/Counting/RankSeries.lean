module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summability from the counting function of a set of positive integers
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting
open Finset
open scoped Classical

open Real

variable {P : ℕ → Prop}

private def indices (P : ℕ → Prop) (X : ℕ) := (Icc 1 X).filter P

private theorem index_lt {x y : ℕ} (hy : P y) (h : x < y) :
    (indices P x).card < (indices P y).card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun h' => ?_⟩
  · intro c hc
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hc).1,((mem_Icc.mp hc).2).trans h.le⟩,he⟩
  have hm : y ∈ indices P y := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hy⟩
  exact h.not_ge (mem_Icc.mp (mem_filter.mp (h' hm)).1).2

/-- Index each element by its rank among the integers satisfying P.
A p-series in the rank controls the exceptional subseries. -/
theorem summable_of_count {s u C : ℝ} (hpos : ∀ n, P n → 0 < n)
    (hp : 0 < u) (h : u < s) (hC : 0 < C)
    (hbd : ∀ X : ℕ, (((Icc 1 X).filter P).card:ℝ) ≤ C*(X:ℝ)^u) :
    Summable (fun c : ℕ => if P c then (c:ℝ)^(-s) else 0) := by
  let S := {n : ℕ | P n}
  let i (x : S) := (indices P x.val).card
  have hi : Function.Injective i := by
    intro x y he
    exact Subtype.ext (le_antisymm (not_lt.mp fun h => (index_lt x.property h).ne he.symm)
      (not_lt.mp fun h => (index_lt y.property h).ne he))
  have ht : 1 < s/u := (one_lt_div hp).mpr h
  have hsum : Summable (fun n : ℕ => (n:ℝ)^(-(s/u))) := summable_nat_rpow.mpr (by linarith)
  change Summable (S.indicator (fun n : ℕ => (n:ℝ)^(-s)))
  apply summable_subtype_iff_indicator.mp
  refine Summable.of_nonneg_of_le (fun n => by simp only [Function.comp_apply]; positivity)
    (fun n => ?_) ((hsum.comp_injective hi).mul_left (C^(s/u)))
  have hn := hpos n.val n.property
  have hi' := index_lt (P := P) n.property hn
  have he' : 0 < (i n:ℝ) := by exact_mod_cast (show 0 < i n by unfold i; omega)
  have hh := rpow_le_rpow_of_nonpos he' (hbd n.val) (by linarith : -(s/u) ≤ 0)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C^(s/u)))
  simp only [Function.comp_apply]
  rw [mul_rpow hC.le (by positivity),← mul_assoc,← rpow_add hC,add_neg_cancel,rpow_zero,
    one_mul,← rpow_mul (by positivity),mul_neg,mul_div_cancel₀ _ hp.ne']

end NumberTheory.Counting
