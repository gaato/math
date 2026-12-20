module

public import NumberTheory.Counting.PowerNeighbours.Quarter
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The convergence exponent of the neighbouring sums
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open Real

private theorem index_lt {x y : ℕ} (hy : Candidate y) (h : x < y) :
    (candidates x).card < (candidates y).card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun h' => ?_⟩
  · intro c hc
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hc).1,((mem_Icc.mp hc).2).trans h.le⟩,he⟩
  have hm : y ∈ candidates y := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hy⟩
  exact h.not_ge (mem_Icc.mp (mem_filter.mp (h' hm)).1).2

/-- Index each candidate by the number of candidates up to it.
A p-series in the index controls the exceptional subseries. -/
theorem summable {s : ℝ} (hs : 1/4 < s) :
    Summable (fun c : ℕ => if Candidate c then (c:ℝ)^(-s) else 0) := by
  obtain ⟨u,hu,h⟩ := exists_between hs
  have hp : 0 < u := by linarith
  obtain ⟨C,hC,hbd⟩ := quarter_count hu
  let S := {n : ℕ | Candidate n}
  let i (x : S) := (candidates x.val).card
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
  obtain ⟨q,j,x,hq,hj,hx,_,_,he⟩ := n.property
  have hn : 0 < n.val := by omega
  have hi' := index_lt n.property hn
  have he' : 0 < (i n:ℝ) := by exact_mod_cast (show 0 < i n by unfold i; omega)
  have hh := rpow_le_rpow_of_nonpos he' (hbd n.val) (by linarith : -(s/u) ≤ 0)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C^(s/u)))
  simp only [Function.comp_apply]
  rw [mul_rpow hC.le (by positivity),← mul_assoc,← rpow_add hC,add_neg_cancel,rpow_zero,
    one_mul,← rpow_mul (by positivity),mul_neg,mul_div_cancel₀ _ hp.ne']

end NumberTheory.Counting.PowerNeighbours
