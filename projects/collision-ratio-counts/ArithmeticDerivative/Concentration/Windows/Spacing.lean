module

public import ArithmeticDerivative.Concentration.Windows.Isolation
public import NumberTheory.Distribution.DyadicGaps.Classification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nearest-neighbor scale among successful indices
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Real Filter Topology Phase

variable {a : ℝ} {m X : ℕ} {h : ℕ → ℕ}

private theorem split_power (hx : 0 < X) (a : ℝ) :
    (X:ℝ)^beta a * (X:ℝ)^(topRate/a) = X := by
  rw [← rpow_add (by positivity),beta,sub_add_cancel,rpow_one]

/-- Only a vanishing fraction of successful indices share a block
with another success at distance o(X^θ). -/
theorem below_spacing (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hh : Tendsto (fun X => (h X:ℝ)/(X:ℝ)^(topRate/a)) atTop (𝓝 0)) :
    Tendsto (fun X => ((near (block m K a X) (h X)).card:ℝ) /
      (block m K a X).card) atTop (𝓝 0) := by
  obtain ⟨c,hc,h₁⟩ := block_lower hm K ha
  obtain ⟨C,hC,h₂⟩ := near_bound
  have hu := hh.const_mul (C/c)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall (fun _ => by positivity)) ?_
  filter_upwards [h₁,eventually_gt_atTop 0] with X hl hx
  have hp := rpow_pos_of_pos (show 0 < (X:ℝ) by positivity) (topRate/a)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans
  have h' := h₂ m K a ha.le X (h X)
  field_simp
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [h',congrArg (fun z : ℝ => z * C * h X) (split_power hx a)]

/-- Almost every success has a second success in the block within
any distance growing faster than X^θ. -/
theorem above_spacing (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hh : Tendsto (fun X => (h X:ℝ)/(X:ℝ)^(topRate/a)) atTop atTop) :
    Tendsto (fun X => ((isolated (block m K a X) (h X)).card:ℝ) /
      (block m K a X).card) atTop (𝓝 0) := by
  obtain ⟨c,hc,h₁⟩ := block_lower hm K ha
  have h₂ := (tendsto_rpow_atTop (beta_pos ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := ((tendsto_const_nhds (x := 2/c)).div_atTop hh).add
    ((tendsto_const_nhds (x := 1/c)).div_atTop h₂)
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall (fun _ => by positivity)) ?_
  filter_upwards [h₁,hh.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with X hl hh' hx
  have hp := rpow_pos_of_pos (show 0 < (X:ℝ) by positivity) (topRate/a)
  have hn : 0 < h X := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hp).mp hh')
  have hd := isolated_bound (s := block m K a X) (fun i hi => (mem_block.mp hi).1.2) hn
  have hd' : (↑(2*X/h X:ℕ):ℝ) ≤ 2*X/(h X:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (2*X) (h X)
  have h₃ := (Nat.cast_le (α := ℝ)).mpr hd
  rw [Nat.cast_add,Nat.cast_one] at h₃
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans
  apply (div_le_div_of_nonneg_right (h₃.trans (add_le_add_left hd' 1))
    (by positivity : 0 ≤ c*(X:ℝ)^beta a)).trans_eq
  simp only [Function.comp_apply]
  field_simp
  linarith only [split_power hx a]

open NumberTheory.Distribution NumberTheory.Distribution.DyadicGaps

/-- The low-valuation moment, relative to the number of successes. -/
theorem concentrated (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    Concentrated (block m K a) (topRate/a) := by
  obtain ⟨c,hc,h⟩ := block_lower hm K ha
  obtain ⟨C,hC,h₁⟩ := off_grid
  refine ⟨(C+1)/c,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with X hs hx
  have hv := rpow_pos_of_pos (show 0 < (X:ℝ) by positivity) (topRate/a)
  have he : c * X ≤ (block m K a X).card * (X:ℝ)^(topRate/a) := by
    have hl := mul_le_mul_of_nonneg_right hs hv.le
    rwa [mul_assoc,split_power hx] at hl
  refine ⟨fun i hi => (mem_block.mp hi).1.2,?_,fun k => ?_⟩
  · field_simp
    linarith only [he,mul_nonneg hC.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (block m K a X).card) hv.le)]
  have hu := h₁ m K a ha.le X k
  field_simp
  apply (mul_le_mul_iff_left₀ hv).mp
  linarith only [mul_le_mul_of_nonneg_right hu hc.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ C * (2:ℝ)^k by positivity),
    show 0 ≤ (2:ℝ)^k*(block m K a X).card*(X:ℝ)^(topRate/a) by positivity]

/-- The normalized gaps between consecutive successes in (X,2X]
have no weak limiting law. One bounded continuous test suffices. -/
theorem no_gap_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ =>
        DyadicGaps.average (block m K a X) ((X:ℝ)^(topRate/a)) f) atTop (𝓝 c) :=
  (concentrated hm K ha).no_limit (div_pos topRate_pos (topRate_pos.trans ha))
    ((div_lt_one (topRate_pos.trans ha)).mpr ha)

theorem sliding (m K : ℕ) (a : ℝ) : Sliding (block m K a) :=
  ⟨fun i => Covers m K (a/i) i,fun _ _ => mem_block⟩

/-- Allow the normalization to be chosen separately for every sample. -/
theorem no_scaled_gap_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    {w : ℕ → ℝ} (hw : ComparableScale w (topRate/a)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ =>
        DyadicGaps.average (block m K a X) (w X) f) atTop (𝓝 c) :=
  (concentrated hm K ha).no_limit_scaled (sliding ..) (div_pos topRate_pos (topRate_pos.trans ha))
    ((div_lt_one (topRate_pos.trans ha)).mpr ha) hw

/-- In particular dividing by the actual mean of all consecutive
gaps in the sample still gives no weak limiting distribution. -/
theorem no_mean_gap_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ => DyadicGaps.average (block m K a X)
        (meanGap (block m K a X)) f) atTop (𝓝 c) :=
  (concentrated hm K ha).no_limit_mean (sliding ..) (div_pos topRate_pos (topRate_pos.trans ha))
    ((div_lt_one (topRate_pos.trans ha)).mpr ha)

/-- A complete classification of positive gap normalizations. The
empirical laws converge precisely when the scaling collapses them to zero. -/
theorem gap_converges_iff (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    {w : ℕ → ℝ} (hw : ∀ᶠ X : ℕ in atTop, 0 < w X) :
    Converges (block m K a) w ↔
      Tendsto (fun X : ℕ => (X:ℝ)^(topRate/a) / w X) atTop (𝓝 0) :=
  (concentrated hm K ha).converges_iff (sliding ..) (div_pos topRate_pos (topRate_pos.trans ha))
    ((div_lt_one (topRate_pos.trans ha)).mpr ha) hw

theorem gap_limit_zero (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    {w : ℕ → ℝ} (hw : ∀ᶠ X : ℕ in atTop, 0 < w X)
    (hl : Converges (block m K a) w)
    (f : ℝ → ℝ) (hf : Continuous f) (hu : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun X : ℕ => DyadicGaps.average (block m K a X) (w X) f) atTop (𝓝 (f 0)) :=
  (concentrated hm K ha).collapse (div_pos topRate_pos (topRate_pos.trans ha))
    ((div_lt_one (topRate_pos.trans ha)).mpr ha) hw ((gap_converges_iff hm K ha hw).mp hl) f hf hu

end ArithmeticDerivative.Collision.Ordinary.Windows
