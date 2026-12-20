module

public import NumberTheory.Distribution.Counting

/-!
# Finite avoidance from intersection densities

The same inclusion-exclusion calculation applies to the two sampling
schemes in this library. We retain any prescribed positive tests.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution
open Finset Filter Topology

variable {ι : Type*} [DecidableEq ι] {S : Finset ι}
  {P : ι → ℕ → Prop} {w : ι → ℝ}

theorem mixed_density
    (h : ∀ T ⊆ S, Density (fun n => ∀ i ∈ T, P i n) (∏ i ∈ T, w i))
    (U V : Finset ι) (hu : U ⊆ S) (hv : V ⊆ S) (hd : Disjoint U V) :
    Density (fun n => (∀ i ∈ U, ¬P i n) ∧ (∀ i ∈ V, P i n))
      ((∏ i ∈ U, (1-w i)) * ∏ i ∈ V, w i) := by
  induction U using Finset.induction_on generalizing V with
  | empty => simpa using h V hv
  | @insert i U hi ih =>
    obtain ⟨hV,hUV⟩ := disjoint_insert_left.mp hd
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    have hs := ih V hus hv hUV
    have hs' := ih (insert i V) hus (insert_subset_iff.mpr ⟨his,hv⟩)
      (disjoint_insert_right.mpr ⟨hi,hUV⟩)
    rw [prod_insert hV] at hs'
    rw [prod_insert hi,sub_mul,one_mul,sub_mul,mul_assoc (w i),mul_left_comm (w i)]
    refine density_sub hs hs' fun n => ?_
    by_cases hp : P i n <;> simp [hp]

theorem avoidance_density
    (h : ∀ T ⊆ S, Density (fun n => ∀ i ∈ T, P i n) (∏ i ∈ T, w i)) :
    Density (fun n => ∀ i ∈ S, ¬P i n) (∏ i ∈ S, (1-w i)) := by
  simpa using mixed_density h S ∅ (Subset.refl _) (empty_subset _) (disjoint_empty_right _)

/-- Supersets of arbitrarily small density suffice, with finite exceptions. -/
theorem density_zero_of_upper {R : ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q a, Density Q a ∧ a < ε ∧ ∀ᶠ n in atTop, R n → Q n) :
    Density R 0 := by
  have he : Density (fun n => ¬R n) 1 := by
    apply tendsto_order.2
    refine ⟨fun b hb => ?_,fun b hb => Eventually.of_forall fun N => (freq_le _ N).trans_lt hb⟩
    obtain ⟨Q,a,hq,ha,hs⟩ := h _ (sub_pos.mpr hb)
    exact hq.complement.lower (hs.mono fun _ hi => mt hi) (by linarith)
  simpa only [not_not,sub_self] using he.complement

end NumberTheory.Distribution
