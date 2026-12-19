module

public import ArithmeticDerivative.Concentration.Phase.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity and approximation at a moving cutoff
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K : ℕ} {a s t : ℝ}

theorem whole_mono (m K : ℕ) (a : ℝ) (k : ℕ) : Monotone (whole m K a k) := by
  intro s t h
  have he : limitX m a k s ≤ limitX m a k t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (size_pos ..).le)
  apply div_le_div_of_nonneg_right _ (scale_pos ..).le
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl he) (fun _ _ _ => bit_nonneg _)

theorem counting_mono (ha : topRate < a) (hs : 0 < s) (h : s ≤ t) :
    countingProfile a s ≤ countingProfile a t :=
  le_of_tendsto_of_tendsto (whole_limit one_pos 0 ha hs) (whole_limit one_pos 0 ha (hs.trans_le h))
    (Eventually.of_forall fun k => whole_mono 1 0 a k h)

private theorem profile_ratio (ha : topRate < a) (hs : 0 < s) (h : s ≤ t) :
    s * profile a t ≤ t * profile a s := by
  apply le_of_tendsto_of_tendsto ((model_limit ha (hs.trans_le h)).const_mul s)
    ((model_limit ha hs).const_mul t)
  filter_upwards with R
  dsimp only [model,average]
  rw [← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun r _ => ?_
  let v := exp (residueScore a R r)
  change s * min t v ≤ t * min s v
  rcases le_total s v with he|he
  · rw [min_eq_left he,mul_comm t]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) hs.le
  rw [min_eq_right he,min_eq_right (he.trans h)]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem counting_ratio (ha : topRate < a) (hs : 0 < s) (h : s ≤ t) :
    s * countingProfile a t ≤ t * countingProfile a s := by
  apply le_of_tendsto_of_tendsto ((window_limit ha (hs.trans_le h)).const_mul s)
    ((window_limit ha hs).const_mul t)
  filter_upwards with l
  dsimp only [window]
  rw [mul_add,mul_add,mul_sum,mul_sum]
  refine add_le_add (profile_ratio ha hs h) (sum_le_sum fun j _ => ?_)
  have hb := pow_pos (base_pos a) (j+1)
  have hd := pow_pos (step_pos a) (j+1)
  have hu := profile_ratio ha (mul_pos hs hb) (mul_le_mul_of_nonneg_right h hb.le)
  have hv := profile_ratio ha (div_pos hs hb) (div_le_div_of_nonneg_right h hb.le)
  rw [mul_right_comm,mul_right_comm t] at hu
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hb] at hv
  rw [mul_le_mul_iff_left₀ hb] at hu
  unfold pair
  rw [mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,mul_left_comm s (step a^_),
    mul_left_comm t (step a^_)]
  exact add_le_add (div_le_div_of_nonneg_right hu hd.le) (mul_le_mul_of_nonneg_left hv hd.le)

theorem counting_continuous (ha : topRate < a) (ht : 0 < t) :
    ContinuousAt (countingProfile a) t := by
  let f := fun x : ℝ => x * countingProfile a t / t
  have hu : Tendsto f (𝓝 t) (𝓝 (countingProfile a t)) := by
    have hi := (tendsto_id (α := ℝ) (x := 𝓝 t)).mul_const (countingProfile a t)
    simpa only [mul_div_cancel_left₀ _ ht.ne',id] using hi.div_const t
  have hv := tendsto_const_nhds (x := countingProfile a t) (f := 𝓝 t)
  have hl := hu.min hv
  have hr := hu.max hv
  rw [min_self] at hl
  rw [max_self] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    rcases le_total s t with h|h
    · apply le_trans (min_le_left _ _)
      rw [show f s = s*countingProfile a t/t from rfl,div_le_iff₀ ht,mul_comm (countingProfile ..)]
      exact counting_ratio ha hs h
    exact (min_le_right _ _).trans (counting_mono ha ht h)
  filter_upwards [lt_mem_nhds ht] with s hs
  rcases le_total s t with h|h
  · exact (counting_mono ha hs h).trans (le_max_right ..)
  apply le_trans _ (le_max_left _ _)
  rw [show f s = s*countingProfile a t/t from rfl,le_div_iff₀ ht,mul_comm (countingProfile ..)]
  exact counting_ratio ha ht h

theorem wave_continuous (ha : topRate < a) (ht : 0 < t) : ContinuousAt (wave a) t :=
  (counting_continuous ha ht).div (continuousAt_rpow_const t _ (Or.inl ht.ne'))
    (rpow_pos_of_pos ht _).ne'

/-- Monotonicity in the cutoff and continuity of the limit allow the
cutoff to vary with k. -/
theorem moving_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun x : ℕ × ℝ => whole m K a x.1 x.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (countingProfile a t)) := by
  have hi := (counting_continuous ha ht).tendsto
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h₁ : ∀ᶠ s in 𝓝[<] t, 0 < s ∧ b < countingProfile a s :=
      ((eventually_gt_nhds ht).and (hi.eventually (lt_mem_nhds hb))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s,⟨hs,hb'⟩,hlt⟩ := (h₁.and eventually_mem_nhdsWithin).exists
    have hu := ((whole_limit hm K ha hs).comp
      (tendsto_fst (g := 𝓝 t))).eventually (lt_mem_nhds hb')
    filter_upwards [hu,(tendsto_snd (f := (atTop : Filter ℕ))).eventually
      (lt_mem_nhds (show s < t from hlt))] with x hx hy
    exact hx.trans_le (whole_mono m K a x.1 hy.le)
  intro b hb
  have h₁ : ∀ᶠ s in 𝓝[>] t, countingProfile a s < b :=
    (hi.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hb',hlt⟩ := (h₁.and eventually_mem_nhdsWithin).exists
  have hu := ((whole_limit hm K ha (ht.trans hlt)).comp
    (tendsto_fst (g := 𝓝 t))).eventually (gt_mem_nhds hb')
  filter_upwards [hu,(tendsto_snd (f := (atTop : Filter ℕ))).eventually
    (gt_mem_nhds (show t < s from hlt))] with x hx hy
  exact (whole_mono m K a x.1 hy.le).trans_lt hx

theorem uniform_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Set.Icc 1 (base a),
      |whole m K a k t - countingProfile a t| < ε := by
  let S := Set.Icc 1 (base a)
  let U := {x : ℕ × ℝ | |whole m K a x.1 x.2 - countingProfile a x.2| < ε}
  have huv : U ∈ atTop ×ˢ 𝓝ˢ S := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht => ?_
    have hp := zero_lt_one.trans_le ht.1
    have hv := (counting_continuous ha hp).tendsto.comp
      (tendsto_snd (f := (atTop : Filter ℕ)))
    have h₀ := (moving_limit hm K ha hp).sub hv
    rw [sub_self] at h₀
    change ∀ᶠ x : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      |whole m K a x.1 x.2 - countingProfile a x.2| < ε
    simpa only [Real.dist_eq,sub_zero,Function.comp_apply] using Metric.tendsto_nhds.mp h₀ _ he
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp huv
  filter_upwards [hV] with k hk t ht
  have htW : t ∈ W := subset_of_mem_nhdsSet hW ht
  have hu : (k,t) ∈ U := h (Set.mk_mem_prod hk htW)
  exact hu

end ArithmeticDerivative.Collision.Ordinary.Phase
