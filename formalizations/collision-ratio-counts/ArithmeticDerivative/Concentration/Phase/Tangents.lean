module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting lines for limits of clipped lengths

The finite approximations are piecewise linear. At their corners we
may choose a supporting slope. If its oscillation on a small interval
is eventually small, the limiting slopes are continuous and therefore
give the derivative of the limiting function.
-/

public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Filter Topology Finset

/-- A nonnegative supergradient on the positive ray, with nonnegative
intercept. Both conditions are preserved under addition and dilation. -/
structure Supports (f d : ℝ → ℝ) : Prop where
  nonneg : ∀ {x}, 0 < x → 0 ≤ d x
  bound : ∀ {x}, 0 < x → d x * x ≤ f x
  line : ∀ {x y}, 0 < x → 0 < y → f y - f x ≤ d x * (y-x)

namespace Supports

variable {f g d e : ℝ → ℝ} {x y : ℝ}

theorem add (h : Supports f d) (k : Supports g e) :
    Supports (fun t => f t + g t) (fun t => d t + e t) where
  nonneg hx := add_nonneg (h.nonneg hx) (k.nonneg hx)
  bound hx := by simpa only [add_mul] using add_le_add (h.bound hx) (k.bound hx)
  line hx hy := by
    simpa only [add_mul,add_sub_add_comm] using add_le_add (h.line hx hy) (k.line hx hy)

theorem scale (h : Supports f d) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Supports (fun t => v*f (t*u)) (fun t => v*d (t*u)*u) where
  nonneg hx := mul_nonneg (mul_nonneg hv.le (h.nonneg (mul_pos hx hu))) hu.le
  bound {x} hx := by
    calc
      _ = v*(d (x*u)*(x*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.bound (mul_pos hx hu)) hv.le
  line {x y} hx hy := by
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (h.line (mul_pos hx hu) (mul_pos hy hu)) hv.le).trans
    exact le_of_eq (by ring)

theorem sum {u v : ℕ → ℝ → ℝ} (s : Finset ℕ) (h : ∀ i, Supports (u i) (v i)) :
    Supports (fun t => ∑ i ∈ s, u i t) (fun t => ∑ i ∈ s, v i t) where
  nonneg hx := sum_nonneg fun i _ => (h i).nonneg hx
  bound hx := by rw [sum_mul]; exact sum_le_sum fun i _ => (h i).bound hx
  line hx hy := by
    rw [← sum_sub_distrib,sum_mul]
    exact sum_le_sum fun i _ => (h i).line hx hy

theorem mono (h : Supports f d) (hx : 0 < x) (hy : x ≤ y) : f x ≤ f y := by
  have hh := mul_nonpos_of_nonneg_of_nonpos (h.nonneg (hx.trans_le hy)) (sub_nonpos.mpr hy)
  exact sub_nonpos.mp ((h.line (hx.trans_le hy) hx).trans hh)

theorem hasDerivAt (h : Supports f d) (hx : 0 < x) (hd : ContinuousAt d x) :
    HasDerivAt f (d x) x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hd.continuousWithinAt ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx),self_mem_nhdsWithin]
        with y hy hlt
      rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr hlt)]
      exact h.line hx hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx),self_mem_nhdsWithin]
      with y hy hlt
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hlt)]
    linarith only [h.line hy hx]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd.continuousWithinAt
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hp : x < y := hy
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hp)]
    linarith only [h.line (hx.trans hp) hx]
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hp : x < y := hy
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hp)]
  exact h.line hx (hx.trans hp)

end Supports

/-- The index at which the estimate holds may depend on both points. -/
@[expose] def smallVariation (d : ℕ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
    ∀ᶠ n : ℕ in atTop, |d n y - d n x| ≤ ε

/-- Take one common ultrafilter so that inequalities between slopes at
different points pass to the limit. Continuity identifies the limit
uniquely as the derivative. -/
theorem supports_limit {f d : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : ∀ i, Supports (f i) (d i))
    (hg : ∀ x : ℝ, 0 < x → Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hv : smallVariation d) :
    Supports g (deriv g) ∧ ∀ x : ℝ, 0 < x → ContinuousAt (deriv g) x := by
  obtain ⟨U,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hd (x : ℝ) (hx : 0 < x) : ∃ z, Tendsto (fun i => d i x) (U : Filter ℕ) (𝓝 z) := by
    have hb : ∀ᶠ i : ℕ in atTop, d i x ∈ Set.Icc 0 ((g x+1)/x) := by
      filter_upwards [(hg x hx).eventually (gt_mem_nhds (lt_add_one (g x)))] with i hi
      exact ⟨(h i).nonneg hx,(le_div_iff₀ hx).mpr (((h i).bound hx).trans hi.le)⟩
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => d i x)
      (le_principal_iff.mpr (hb.filter_mono hu))
    exact ⟨z,hz⟩
  choose! e he using hd
  have hf (x : ℝ) (hx : 0 < x) := (hg x hx).mono_left hu
  have hs : Supports g e := {
    nonneg := fun {x} hx => ge_of_tendsto (he x hx) (Eventually.of_forall fun i => (h i).nonneg hx)
    bound := fun {x} hx => le_of_tendsto_of_tendsto ((he x hx).mul_const x) (hf x hx)
      (Eventually.of_forall fun i => (h i).bound hx)
    line := fun {x y} hx hy => le_of_tendsto_of_tendsto ((hf y hy).sub (hf x hx))
      ((he x hx).mul_const (y-x)) (Eventually.of_forall fun i => (h i).line hx hy) }
  have hc (x : ℝ) (hx : 0 < x) : ContinuousAt e x := by
    apply Metric.continuousAt_iff'.mpr
    intro ε heps
    filter_upwards [hv x hx _ (half_pos heps),lt_mem_nhds hx] with y hy hp
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (le_of_tendsto ((he y hp).sub (he x hx)).abs
      (hy.filter_mono hu)) (half_lt_self heps)
  have hd' (x : ℝ) (hx : 0 < x) := (hs.hasDerivAt hx (hc x hx)).deriv
  constructor
  · exact ⟨fun {x} hx => by rw [hd' x hx]; exact hs.nonneg hx,
        fun {x} hx => by rw [hd' x hx]; exact hs.bound hx,
        fun {x y} hx hy => by rw [hd' x hx]; exact hs.line hx hy⟩
  intro x hx
  apply (hc x hx).congr
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (hd' y hy).symm

end ArithmeticDerivative.Collision.Ordinary.Phase
