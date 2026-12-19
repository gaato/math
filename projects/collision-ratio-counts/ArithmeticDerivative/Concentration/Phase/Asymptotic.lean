module

public import ArithmeticDerivative.Concentration.Phase.Continuity
public import ArithmeticDerivative.Concentration.Phase.Oscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The periodic asymptotic for inverse-index collision counts
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K : ℕ} {a t ε : ℝ}

theorem wave_pow (ha : topRate < a) (ht : 0 < t) (k : ℕ) :
    wave a (base a ^ k * t) = wave a t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,wave_period ha (mul_pos (pow_pos (base_pos a) k) ht),ih]

theorem decompose (m : ℕ) (ha : topRate < a) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ k ≥ N, ∃ t ∈ Set.Icc 1 (base a), (X:ℝ) = t * size m a k := by
  have hp := unit_pos m
  have hb := base_gt ha
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hp
  filter_upwards [hi.eventually (eventually_ge_atTop (base a ^ N))] with X hX
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near ((one_le_pow₀ hb.le).trans hX) hb
  have hn : N ≤ k := by
    by_contra! he
    exact (hu.trans_le (pow_le_pow_right₀ hb.le he)).not_ge hX
  have hs := size_pos m a k
  refine ⟨k,hn,(X:ℝ)/size m a k,⟨?_,?_⟩,(div_mul_cancel₀ _ hs.ne').symm⟩
  · rw [one_le_div hs,size_eq,mul_comm]
    exact (le_div_iff₀ hp).mp hl
  rw [div_le_iff₀ hs,size_eq]
  rw [pow_succ,div_lt_iff₀ hp] at hu
  linarith only [hu]

theorem exact_ratio (m K : ℕ) (ha : topRate < a) {k X : ℕ} (ht : 0 < t)
    (he : (X:ℝ) = t * size m a k) :
    ratio m K a X - unitScale m ^ (topRate/a) * wave a (X / unitScale m) =
      unitScale m ^ (topRate/a) * (whole m K a k t - countingProfile a t) / t^beta a := by
  have hd := unit_pos m
  have hp := size_pos m a k
  have hx : limitX m a k t = X := by rw [limitX,← he,Nat.floor_natCast]
  have hw : (X:ℝ) / unitScale m = base a ^ k * t := by
    rw [he,size_eq]
    field_simp
  rw [hw,wave_pow ha ht k,whole,hx,ratio,he,mul_rpow ht.le hp.le,wave,← size_beta m ha k]
  field_simp

/-- The error in the leading periodic approximation tends to zero
over all positive integer cutoffs, with no restriction on their phase. -/
theorem inverse_asymptotic (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    Tendsto (fun X : ℕ => ratio m K a X -
      unitScale m ^ (topRate/a) * wave a (X / unitScale m)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd := rpow_pos_of_pos (unit_pos m) (topRate/a)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_limit hm K ha (div_pos he hd))
  filter_upwards [decompose m ha N] with X hX
  obtain ⟨k,hk,t,ht,hX⟩ := hX
  have hp := zero_lt_one.trans_le ht.1
  have hu := hN k hk t ht
  rw [Real.dist_eq,sub_zero,exact_ratio m K ha hp hX,abs_div,abs_mul,
    abs_of_pos hd,abs_of_pos (rpow_pos_of_pos hp _)]
  apply lt_of_le_of_lt (div_le_self (by positivity) (one_le_rpow ht.1 (beta_pos ha).le))
  exact (lt_div_iff₀' hd).mp hu

theorem cluster_iff (hm : 0 < m) (K : ℕ) (ha : topRate < a) (c : ℝ) :
    MapClusterPt c atTop (ratio m K a) ↔
      ∃ t ∈ Set.Icc 1 (base a), unitScale m ^ (topRate/a) * wave a t = c := by
  constructor
  · let f := fun t => unitScale m ^ (topRate/a) * wave a t
    have hf : ContinuousOn f (Set.Icc 1 (base a)) := fun _ ht =>
      ((wave_continuous ha (zero_lt_one.trans_le ht.1)).const_mul _).continuousWithinAt
    have hc := (isCompact_Icc.image_of_continuousOn hf).isClosed
    intro h
    obtain ⟨u,hu,h₁⟩ := h.tendsto_subseq
    have h₂ := h₁.sub ((inverse_asymptotic hm K ha).comp hu.tendsto_atTop)
    simp only [Function.comp_apply,sub_sub_cancel,sub_zero] at h₂
    apply hc.mem_of_tendsto h₂
    filter_upwards [hu.tendsto_atTop.eventually (decompose m ha 0)] with i hi
    obtain ⟨k,_,t,ht,he⟩ := hi
    have hd := unit_pos m
    have hw : (u i:ℝ) / unitScale m = base a ^ k * t := by
      rw [he,size_eq]
      field_simp
    refine ⟨t,ht,?_⟩
    rw [hw,wave_pow ha (zero_lt_one.trans_le ht.1) k]
  rintro ⟨t,ht,rfl⟩
  have hp := zero_lt_one.trans_le ht.1
  exact MapClusterPt.of_comp (limitX_top m ha hp) (ratio_limit hm K ha hp).mapClusterPt

/-- All subsequential limits form a nondegenerate compact interval.
Its endpoints depend only on a, up to the common modulus factor. -/
theorem cluster_interval (ha : topRate < a) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ m : ℕ, 0 < m → ∀ (K : ℕ) (c : ℝ),
      MapClusterPt c atTop (ratio m K a) ↔
        c ∈ Set.Icc (unitScale m ^ (topRate/a)*l) (unitScale m ^ (topRate/a)*u) := by
  have hf : ContinuousOn (wave a) (Set.Icc 1 (base a)) :=
    fun _ ht => (wave_continuous ha (zero_lt_one.trans_le ht.1)).continuousWithinAt
  have hs : (Set.Icc 1 (base a)).Nonempty := ⟨1,le_rfl,(base_gt ha).le⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hs hf
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn hs hf
  have he (m : ℕ) (hm : 0 < m) (K : ℕ) (c : ℝ) :
      MapClusterPt c atTop (ratio m K a) ↔
        c ∈ Set.Icc (unitScale m ^ (topRate/a)*wave a x) (unitScale m ^ (topRate/a)*wave a y) := by
    have hd := rpow_pos_of_pos (unit_pos m) (topRate/a)
    rw [cluster_iff hm K ha]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨mul_le_mul_of_nonneg_left (hmin ht) hd.le,mul_le_mul_of_nonneg_left (hmax ht) hd.le⟩
    intro hc
    exact isPreconnected_Icc.intermediate_value hx hy (hf.const_mul _) hc
  refine ⟨_,_,wave_pos ha (zero_lt_one.trans_le hx.1),?_,he⟩
  apply lt_of_le_of_ne (hmin hy)
  intro h
  obtain ⟨t,ht,_,hne⟩ := wave_varies ha one_pos
  have hh (u : ℝ) (hu : 0 < u) : wave a u = wave a x := by
    have hh := (he 1 one_pos 0 _).mp
      (MapClusterPt.of_comp (limitX_top 1 ha hu) (ratio_limit one_pos 0 ha hu).mapClusterPt)
    rw [← h,Set.Icc_self,Set.mem_singleton_iff] at hh
    exact mul_left_cancel₀ (rpow_pos_of_pos (unit_pos 1) _).ne' hh
  exact hne ((hh t ht).trans (hh 1 one_pos).symm)

end ArithmeticDerivative.Collision.Ordinary.Phase
