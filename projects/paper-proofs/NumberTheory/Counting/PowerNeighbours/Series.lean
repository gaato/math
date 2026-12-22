module

public import NumberTheory.Counting.PowerNeighbours.Quarter
public import NumberTheory.Counting.RankSeries
import Mathlib.Tactic.Linarith

/-!
# The convergence exponent of the neighbouring sums
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

theorem summable {s : ℝ} (hs : 1/4 < s) :
    Summable (fun c : ℕ => if Candidate c then (c:ℝ)^(-s) else 0) := by
  obtain ⟨u,hu,h⟩ := exists_between hs
  have hp : 0 < u := by linarith
  obtain ⟨C,hC,hbd⟩ := quarter_count hu
  refine summable_of_count (P := Candidate) ?_ hp h hC hbd
  rintro n ⟨q,j,x,_,_,hx,_,_,he⟩
  omega

end NumberTheory.Counting.PowerNeighbours
