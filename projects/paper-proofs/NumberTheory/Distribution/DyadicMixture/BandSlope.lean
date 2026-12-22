module

public import NumberTheory.Distribution.DyadicMixture.Band
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The compact partition has a continuous first derivative
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicMixture

open Real Filter Topology MeasureTheory
open scoped Classical


private theorem join_at {f g h : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hg : HasDerivAt g d x)
    (hl : ∀ u ≤ x, h u = f u) (hr : ∀ u ≥ x, h u = g u) : HasDerivAt h d x := by
  have ha : HasDerivWithinAt h d (Set.Iic x) x :=
    hf.hasDerivWithinAt.congr hl (hl x le_rfl)
  have hb : HasDerivWithinAt h d (Set.Ici x) x :=
    hg.hasDerivWithinAt.congr hr (hr x le_rfl)
  simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using ha.union hb

private def ramp (s : ℝ) := (max 0 (1-s))^2 * (1+2*s)

private theorem ramp_deriv (s : ℝ) : HasDerivAt ramp (-6*s*max 0 (1-s)) s := by
  have h := (hasDerivAt_id' s).const_sub 1
  have h₁ : HasDerivAt (fun y : ℝ => (1-y)^2 * (1+2*y)) (-6*s*(1-s)) s := by
    simp only [sq]
    have h₂ := (h.fun_mul h).fun_mul (((hasDerivAt_id' s).const_mul 2).const_add 1)
    convert h₂ using 1
    ring
  have hl (y : ℝ) (hy : y ≤ 1) : ramp y = (1-y)^2 * (1+2*y) := by
    rw [ramp,max_eq_right (sub_nonneg.mpr hy)]
  have hr (y : ℝ) (hy : 1 ≤ y) : ramp y = 0 := by
    simp [ramp,max_eq_left (sub_nonpos.mpr hy)]
  rcases lt_trichotomy s 1 with hs|rfl|hs
  · rw [max_eq_right (sub_nonneg.mpr hs.le)]
    exact h₁.congr_of_eventuallyEq ((ge_mem_nhds hs).mono fun _ hy => hl _ hy)
  · norm_num at h₁ ⊢
    exact join_at h₁ (hasDerivAt_const _ 0) hl hr
  rw [max_eq_left (sub_nonpos.mpr hs.le),mul_zero]
  exact (hasDerivAt_const s 0).congr_of_eventuallyEq ((le_mem_nhds hs).mono fun _ hy => hr _ hy)

def bandSlope (s : ℝ) := -6*s*max 0 (1-|s|)

theorem bandSlope_continuous : Continuous bandSlope := by unfold bandSlope; fun_prop

theorem bandSlope_zero {s : ℝ} (hs : 1 ≤ |s|) : bandSlope s = 0 := by
  rw [bandSlope,max_eq_left (sub_nonpos.mpr hs),mul_zero]

theorem band_deriv (s : ℝ) : HasDerivAt band (bandSlope s) s := by
  have hl (y : ℝ) (hy : y ≤ 0) : band y = ramp (-y) := by
    rw [band,abs_of_nonpos hy,ramp]
  have hr (y : ℝ) (hy : 0 ≤ y) : band y = ramp y := by rw [band,abs_of_nonneg hy,ramp]
  have hd : HasDerivAt (fun y => ramp (-y)) (-6*s*max 0 (1-(-s))) s := by
    have h := (ramp_deriv (-s)).comp s (hasDerivAt_id' s).neg
    convert h using 1
    · rfl
    ring
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · rw [bandSlope,abs_of_neg hs]
    exact hd.congr_of_eventuallyEq ((ge_mem_nhds hs).mono fun _ hy => hl _ hy)
  · have h := ramp_deriv 0
    norm_num [bandSlope] at hd h ⊢
    exact join_at hd h hl hr
  rw [bandSlope,abs_of_pos hs]
  exact (ramp_deriv s).congr_of_eventuallyEq ((le_mem_nhds hs).mono fun _ hy => hr _ hy)

end NumberTheory.Distribution.DyadicMixture
