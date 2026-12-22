module

public import ArithmeticDerivative.Concentration.Windows.WeightedPhases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A summable bound for all the phase weights
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


open NumberTheory.Distribution.Moving

variable {m K i X Y : ℕ} {a : ℝ}

private theorem same_gap (hx : i ∈ starts (block m K a X))
    (hy : i ∈ starts (block m K a Y)) : gap (block m K a X) i = gap (block m K a Y) i := by
  suffices ∀ x y : ℕ, i ∈ starts (block m K a x) → i ∈ starts (block m K a y) →
      following (block m K a x) i ≤ following (block m K a y) i from
    congrArg (· - i) (le_antisymm (this X Y hx hy) (this Y X hy hx))
  intro x y h₁ h₂
  obtain ⟨h₃,_,h₄⟩ := following_spec h₁
  obtain ⟨h₅,h₆,_⟩ := following_spec h₂
  have h₇ := (mem_block.mp (mem_filter.mp h₁).1).1
  by_cases hh : following (block m K a y) i ≤ 2*x
  · exact h₄ _ (mem_block.mpr ⟨⟨lt_trans h₇.1 h₆,hh⟩,(mem_block.mp h₅).2⟩) h₆
  exact (mem_block.mp h₃).1.2.trans (le_of_not_ge hh)

/-- Even if we choose the cutoff independently for each gap length,
any one starting point can contribute to at most one of the counts. -/
theorem diagonal_sum (m K k N : ℕ) (a : ℝ) (D : Finset ℚ) (X : ℚ → ℕ)
    {v : ℝ} (hv : 0 < v) (hx : ∀ d ∈ D, 2*X d ≤ N)
    (hs : ∀ d ∈ D, v ≤ (starts (block m K a (X d))).card) :
    (∑ d ∈ D, frequency (block m K a (X d)) k d) * v ≤ inverseCount m K a N := by
  let S (d : ℚ) := block m K a (X d)
  let A (d : ℚ) := (starts (S d)).filter fun i => (gap (S d) i:ℚ)/2^k = d
  have hdis : (D:Set ℚ).PairwiseDisjoint A := by
    intro d _ e _ hde
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hj
    rw [show gap (S d) i = gap (S e) i from same_gap h₁ h₃,h₄] at h₂
    exact hde h₂.symm
  have hsub : D.biUnion A ⊆ (Ioc 0 N).filter fun n : ℕ => Covers m K (a/n) n := by
    intro i hi
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp hi
    obtain ⟨⟨hl,hu⟩,hc⟩ := mem_block.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl,hu.trans (hx d hd)⟩,hc⟩
  rw [inverseCount_card,sum_mul]
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  rw [card_biUnion hdis,Nat.cast_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := hv.trans_le (hs d hd)
  rw [frequency,div_mul_eq_mul_div,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (hs d hd) (by positivity)

private theorem starts_lower (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, ∀ᶠ k : ℕ in atTop,
      c * scale m a k ≤ (starts (block m K a (sampleX a y k))).card := by
  have hu := unit_pos m
  have hb := base_pos a
  let t := (base a ^ (-1:ℝ)/unitScale m)/2
  let u := base a/unitScale m + 1
  obtain ⟨c,hc,h⟩ := patterns hm K ha (show 0 < t by unfold t; positivity)
    (show 0 < u by unfold u; positivity) 1
  refine ⟨c,hc,fun y hy => ?_⟩
  have hl : t < base a ^ y / unitScale m :=
    (half_lt_self (by positivity)).trans_le (div_le_div_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (base_gt ha).le hy.1) hu.le)
  have hh : base a ^ y / unitScale m < u := by
    have hi := rpow_le_rpow_of_exponent_le (base_gt ha).le hy.2
    rw [rpow_one] at hi
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hi hu.le) (lt_add_one _)
  have hr := floor_phase m ha (k := id) tendsto_id (rpow_pos_of_pos hb y)
  filter_upwards [h,hr.eventually (lt_mem_nhds hl),hr.eventually (gt_mem_nhds hh)]
    with k hk hk₁ hk₂
  exact (hk (sampleX a y k) hk₁.le hk₂.le (ends 1)).trans (Nat.cast_le.mpr
    ((gap_card m K a _ k 0 one_pos).trans (card_le_card (filter_subset ..))))


private theorem upper_cut (m K : ℕ) (ha : topRate < a) :
    ∃ C : ℝ, ∀ k, inverseCount m K a (2*sampleX a 1 k) ≤ C * scale m a k := by
  obtain ⟨C,hC,h⟩ := inverse_upper m K ha
  have hu := unit_pos m
  have hb := base_pos a
  let u := 2*base a/unitScale m
  have hpos : 0 < u := by unfold u; positivity
  refine ⟨C*u^beta a / (unitScale m ^ (topRate/a)),fun k => (h _).trans ?_⟩
  have hc : (↑(2*sampleX a 1 k:ℕ):ℝ) ≤ u*size m a k := by
    rw [Nat.cast_mul,Nat.cast_ofNat,sampleX,rpow_one,size_eq]
    unfold u
    rw [← mul_assoc,div_mul_cancel₀ _ hu.ne',mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have hr := rpow_le_rpow (by positivity) hc (beta_pos ha).le
  refine (mul_le_mul_of_nonneg_left hr hC.le).trans_eq ?_
  rw [mul_rpow hpos.le (size_pos ..).le,← size_beta m ha k]
  field_simp

variable {p : ℝ → ℚ → ℝ}

theorem PhaseWeights.envelope (hp : PhaseWeights m K a p) (hm : 0 < m) (ha : topRate < a) :
    ∃ v : ℚ → ℝ, Summable v ∧ ∀ y ∈ Set.Icc (-1:ℝ) 1, ∀ d, p y d ≤ v d := by
  choose y hy hmax using fun d => isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    (hp.continuous hm ha d).continuousOn
  refine ⟨fun d => p (y d) d,?_,fun x hx d => hmax d hx⟩
  obtain ⟨c,hc,h⟩ := starts_lower hm K ha
  obtain ⟨C,hC⟩ := upper_cut m K ha
  apply summable_of_sum_le (c := C/c) (fun d => (hp (y d)).1.nonneg d)
  intro D
  have hl := cesaro_sum D (F := fun d => phaseFreq m K a d (y d))
    (x := fun d => p (y d) d) fun d _ => (hp (y d)).1.pointwise d
  apply cesaro_le hl (cesaro_of_limit tendsto_const_nhds)
  filter_upwards [(eventually_all_finset D).mpr (fun d _ => h _ (hy d))] with k hk
  have hu (d : ℚ) (_ : d ∈ D) : 2*sampleX a (y d) k ≤ 2*sampleX a 1 k :=
    Nat.mul_le_mul_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (base_gt ha).le (hy d).2) (pow_pos (base_pos a) k).le))
  have hs := (diagonal_sum m K k _ a D (fun d => sampleX a (y d) k)
    (mul_pos hc (scale_pos ..)) hu hk).trans (hC k)
  rw [← mul_assoc,mul_le_mul_iff_left₀ (scale_pos ..)] at hs
  exact (le_div_iff₀ hc).mpr hs

end ArithmeticDerivative.Collision.Ordinary.Windows
