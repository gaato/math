module

public import NumberTheory.Distribution.DiscreteMass
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing a finite grid cutoff

A finite window can have countably many possible offsets. Its law is
determined in total variation by the laws on finite grids if the expected
number of omitted points is small. The same hypothesis gives uniform
integrability of the sizes and convergence of expected counts of links.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.GridCutoff

open Finset Filter Topology

/-- The law of a random finite set with finite expected size. -/
structure Law (α : Type*) where
  mass : Finset α → ℝ
  nonneg : ∀ A, 0 ≤ mass A
  total : HasSum mass 1
  integrable : Summable (fun A => mass A * A.card)

variable {α : Type*} [DecidableEq α]

/-- Distribution on a finite grid, extended by zero to all configurations. -/
def Law.project (p : Law α) (G B : Finset α) : ℝ :=
  ∑' A, if A ∩ G = B then p.mass A else 0

/-- Expected number of discarded points. -/
def Law.omitted (p : Law α) (G : Finset α) : ℝ :=
  ∑' A, p.mass A * (A \ G).card

/-- The part of the first moment contributed by counts above K. -/
def Law.tail (p : Law α) (K : ℕ) : ℝ :=
  ∑' A, if K < A.card then p.mass A * A.card else 0

private theorem Law.omitted_sum (p : Law α) (G : Finset α) :
    Summable (fun A => p.mass A * (A \ G).card) :=
  .of_nonneg_of_le (fun A => mul_nonneg (p.nonneg A) (Nat.cast_nonneg _))
    (fun A => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset))
      (p.nonneg A)) p.integrable

omit [DecidableEq α] in
private theorem Law.restrict_sum (p : Law α) (P : Finset α → Prop) [DecidablePred P] :
    Summable (fun A => if P A then p.mass A else 0) := by
  apply Summable.of_nonneg_of_le _ _ p.total.summable
  · intro A
    split
    · exact p.nonneg _
    · exact le_rfl
  intro A
  split
  · exact le_rfl
  · exact p.nonneg _

/-- Restriction can change a pattern only when the set loses a point. -/
theorem Law.projection_error (p : Law α) (G B : Finset α) :
    dist (p.mass B) (p.project G B) ≤ p.omitted G := by
  let u (A : Finset α) := if A = B then p.mass A else 0
  let v (A : Finset α) := if A ∩ G = B then p.mass A else 0
  have hu : Summable u := p.restrict_sum (· = B)
  have hv : Summable v := p.restrict_sum (fun A => A ∩ G = B)
  have ht : (∑' A, u A) = p.mass B := tsum_ite_eq B p.mass
  rw [Real.dist_eq, ← ht]
  change |(∑' A, u A) - ∑' A, v A| ≤ _
  rw [← hu.tsum_sub hv, ← Real.norm_eq_abs]
  have hsum : Summable (fun A => ‖u A - v A‖) := by
    simp only [Real.norm_eq_abs]
    exact (hu.sub hv).abs
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine hsum.tsum_le_tsum (fun A => ?_) (p.omitted_sum G)
  rw [Real.norm_eq_abs]
  by_cases h : A ⊆ G
  · simp [u, v, inter_eq_left.mpr h, sdiff_eq_empty_iff_subset.mpr h]
  have hc : (1 : ℝ) ≤ (A \ G).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr h)
  have hA := p.nonneg A
  apply le_trans _ (le_mul_of_one_le_right hA hc)
  unfold u v
  split <;> split <;> simp [abs_of_nonneg hA, hA]


/-- A limit law and a sequence of laws may be tested on finite grids.
Only the existence of one sufficiently accurate grid for each tolerance
is needed. The estimate for the approximating laws can hold eventually. -/
structure Approximation (G : ℕ → Finset α) (p : Law α) (q : ℕ → Law α) : Prop where
  finite : ∀ j B, B ⊆ G j →
    Tendsto (fun n => (q n).project (G j) B) atTop (𝓝 (p.project (G j) B))
  small : ∀ ε : ℝ, 0 < ε → ∃ j, p.omitted (G j) < ε ∧
    ∀ᶠ n in atTop, (q n).omitted (G j) < ε

variable {G : ℕ → Finset α} {p : Law α} {q : ℕ → Law α}

private theorem Law.project_zero (p : Law α) {S B : Finset α} (h : ¬ B ⊆ S) :
    p.project S B = 0 := by
  have hn : ∀ A : Finset α, A ∩ S ≠ B := by
    rintro A rfl
    exact h inter_subset_right
  simp [project, hn]

theorem Approximation.pointwise (h : Approximation G p q) (B : Finset α) :
    Tendsto (fun n => (q n).mass B) atTop (𝓝 (p.mass B)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨j,hp,hq⟩ := h.small _ hd
  have ht : Tendsto (fun n => (q n).project (G j) B) atTop (𝓝 (p.project (G j) B)) := by
    by_cases hB : B ⊆ G j
    · exact h.finite j B hB
    simp only [Law.project_zero _ hB]
    exact tendsto_const_nhds
  filter_upwards [hq, Metric.tendsto_nhds.mp ht _ hd] with n hn h'
  apply lt_of_le_of_lt
    (dist_triangle4 _ ((q n).project (G j) B) (p.project (G j) B) _)
  rw [dist_comm (p.project (G j) B)]
  linarith only [((q n).projection_error (G j) B).trans_lt hn, h',
    (p.projection_error (G j) B).trans_lt hp]

/-- Total variation, expressed as convergence of twice the distance. -/
theorem Approximation.variation (h : Approximation G p q) :
    Tendsto (fun n => ∑' A, |(q n).mass A - p.mass A|) atTop (𝓝 0) :=
  DiscreteMass.variation (tendsto_const_nhds (x := (1:ℝ))) p.nonneg p.total
    h.pointwise (.of_forall fun n => ⟨(q n).total, (q n).nonneg⟩)


omit [DecidableEq α] in
private theorem Law.tail_sum (p : Law α) (K : ℕ) :
    Summable (fun A => if K < A.card then p.mass A * A.card else 0) := by
  apply Summable.of_nonneg_of_le _ _ p.integrable
  · intro A
    split
    · exact mul_nonneg (p.nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  intro A
  split
  · exact le_rfl
  · exact mul_nonneg (p.nonneg _) (Nat.cast_nonneg _)

/-- A set with more than twice as many elements as the grid loses
at least half its elements under projection. -/
theorem Law.tail_le (p : Law α) {S : Finset α} {K : ℕ} (hK : 2 * S.card ≤ K) :
    p.tail K ≤ 2 * p.omitted S := by
  unfold omitted
  rw [← tsum_mul_left]
  refine (p.tail_sum K).tsum_le_tsum (fun A => ?_) ((p.omitted_sum S).mul_left 2)
  split
  · rename_i h
    have ha : A.card ≤ 2 * (A \ S).card := by
      have := card_le_card_sdiff_add_card (s := A) (t := S)
      omega
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (p.nonneg _)
  exact mul_nonneg (by norm_num) (mul_nonneg (p.nonneg _) (Nat.cast_nonneg _))

omit [DecidableEq α] in
theorem Law.tail_limit (p : Law α) : Tendsto p.tail atTop (𝓝 0) := by
  have h : (∑' _ : Finset α, (0 : ℝ)) = 0 := tsum_zero
  rw [← h]
  apply tendsto_tsum_of_dominated_convergence
    (f := fun K A => if K < A.card then p.mass A * A.card else 0) p.integrable
  · intro A
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop A.card] with K hK
    exact (ite_eq_right (not_lt.mpr hK)).symm
  exact .of_forall fun _ A => by
    have hn := mul_nonneg (p.nonneg A) (Nat.cast_nonneg (α := ℝ) A.card)
    split <;> simp [Real.norm_eq_abs, abs_of_nonneg hn, hn]

/-- Uniform integrability of the window counts, including the initial samples. -/
theorem Approximation.uniform_integrability (h : Approximation G p q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ n, (q n).tail K < ε := by
  intro ε hε
  obtain ⟨j,_,hq⟩ := h.small (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hq
  have hinit : ∀ᶠ K in atTop, ∀ n ∈ range N, (q n).tail K < ε :=
    (eventually_all_finset _).2 fun n _ => (q n).tail_limit.eventually (gt_mem_nhds hε)
  filter_upwards [hinit,eventually_ge_atTop (2 * (G j).card)] with K hk hk' n
  rcases lt_or_ge n N with hn | hn
  · exact hk n (mem_range.mpr hn)
  exact ((q n).tail_le hk').trans_lt (by linarith only [hN n hn])


omit [DecidableEq α] in
private theorem Law.weight_sum (p q : Law α) :
    Summable (fun A => |q.mass A - p.mass A| * A.card) := by
  have h := (q.integrable.sub p.integrable).abs
  simpa only [← sub_mul, abs_mul, Nat.abs_cast] using h

/-- The contribution of points on the grid is controlled by ordinary
total variation. The remaining points cost only the two omitted means. -/
theorem Law.weight_le (p q : Law α) (S : Finset α) :
    (∑' A, |q.mass A - p.mass A| * A.card) ≤ q.omitted S + p.omitted S +
      S.card * ∑' A, |q.mass A - p.mass A| := by
  have hv := (q.total.summable.sub p.total.summable).abs
  have hq := q.omitted_sum S
  have hp := p.omitted_sum S
  unfold omitted
  rw [← hq.tsum_add hp, ← tsum_mul_left, ← (hq.add hp).tsum_add (hv.mul_left (S.card : ℝ))]
  refine (p.weight_sum q).tsum_le_tsum (fun A => ?_) ((hq.add hp).add (hv.mul_left _))
  have h : |q.mass A - p.mass A| ≤ q.mass A + p.mass A := by
    simpa only [abs_of_nonneg (q.nonneg A), abs_of_nonneg (p.nonneg A)]
      using abs_sub (q.mass A) (p.mass A)
  have hc : (A.card : ℝ) ≤ (A \ S).card + (S.card : ℝ) := by
    exact_mod_cast card_le_card_sdiff_add_card (s := A) (t := S)
  refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans ?_
  rw [mul_add, mul_comm _ (S.card : ℝ), ← add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) _

/-- The laws converge even in total variation weighted by the size. -/
theorem Approximation.weighted_variation (h : Approximation G p q) :
    Tendsto (fun n => ∑' A, |(q n).mass A - p.mass A| * A.card) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n =>
    hb.trans_le (tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)), ?_⟩
  intro ε hε
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨j,hp,hq⟩ := h.small _ hd
  have hc := h.variation.const_mul ((G j).card : ℝ)
  rw [mul_zero] at hc
  filter_upwards [hq,hc.eventually (gt_mem_nhds hd)] with n hn ht
  exact (p.weight_le (q n) (G j)).trans_lt (by linarith only [hn, hp, ht])


omit [DecidableEq α] in
private theorem Law.test_sum (p : Law α) {f : Finset α → ℝ} (hf : ∀ A, |f A| ≤ A.card) :
    Summable (fun A => p.mass A * f A) := by
  apply Summable.of_norm_bounded p.integrable
  intro A
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg A)]
  exact mul_le_mul_of_nonneg_left (hf A) (p.nonneg A)

/-- Apply to the count of points in the first cell, or of links
of a prescribed length starting in that cell. -/
theorem Approximation.expectation (h : Approximation G p q) {f : Finset α → ℝ}
    (hf : ∀ A, |f A| ≤ A.card) :
    Tendsto (fun n => ∑' A, (q n).mass A * f A) atTop (𝓝 (∑' A, p.mass A * f A)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.weighted_variation.eventually (gt_mem_nhds hε)] with n hn
  refine lt_of_le_of_lt ?_ hn
  have hq := (q n).test_sum hf
  have hp := p.test_sum hf
  rw [dist_eq_norm, ← hq.tsum_sub hp]
  have hs : Summable (fun A => ‖(q n).mass A * f A - p.mass A * f A‖) := by
    simp only [Real.norm_eq_abs]
    exact (hq.sub hp).abs
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun A => ?_) (p.weight_sum (q n)))
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf A) (abs_nonneg _)

end NumberTheory.Distribution.GridCutoff
