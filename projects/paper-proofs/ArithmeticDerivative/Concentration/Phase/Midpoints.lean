module

public import ArithmeticDerivative.Concentration.Phase.Tangents
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting lines for nonnegative midpoint-concave functions
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase
open Real Filter Topology Finset
open scoped Classical


variable {f : ℝ → ℝ} {x y z : ℝ}

/-- On the open positive half-line the endpoint at zero need not be
defined by continuity. -/
structure MidConcave (f : ℝ → ℝ) : Prop where
  continuous : ∀ {x}, 0 < x → ContinuousAt f x
  nonneg : ∀ {x}, 0 < x → 0 ≤ f x
  mid : ∀ {x y z}, 0 < x → x < y → y-x = z-y → f x + f z ≤ 2*f y

namespace MidConcave

theorem slopes (h : MidConcave f) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (f z - f y)/(z-y) ≤ (f y - f x)/(y-x) := by
  let g (u : ℝ) := (z-x)*f u - (z-u)*f x - (u-x)*f z
  have hcont : ContinuousOn g (Set.Icc x z) := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    exact (((h.continuous (hx.trans_le hu.1)).const_mul _).sub
      ((continuousAt_const.sub continuousAt_id).mul_const _)).sub
        ((continuousAt_id.sub_const _).mul_const _)
  have hxz := hxy.trans hyz
  obtain ⟨u,⟨h₁,h₂⟩,hu⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hxz.le) hcont
  have h' (p q : ℝ) (hp : x ≤ p) (hp' : p < u) (he : u-p = q-u) :
      g p + g q ≤ 2*g u := by
    have h₃ := mul_le_mul_of_nonneg_left (h.mid (hx.trans_le hp) hp' he) (sub_pos.mpr hxz).le
    unfold g
    linarith only [h₃,congrArg (· * f x) he,congrArg (· * f z) he]
  have hx' : g x = 0 := by unfold g; ring
  have hz' : g z = 0 := by unfold g; ring
  have hn : 0 ≤ g u := by
    rcases h₁.eq_or_lt with h₁|h₁
    · exact hx'.ge.trans_eq (congrArg g h₁)
    rcases h₂.eq_or_lt with h₂|h₂
    · exact hz'.ge.trans_eq (congrArg g h₂.symm)
    by_cases hl : u-x ≤ z-u
    · have H := h' x (2*u-x) le_rfl h₁ (by ring)
      have hh : g u ≤ g (2*u-x) := hu (show 2*u-x ∈ Set.Icc x z from ⟨by linarith,by linarith⟩)
      linarith
    have H := h' (2*u-z) z (by linarith) (by linarith) (by ring)
    have hh : g u ≤ g (2*u-z) := hu (show 2*u-z ∈ Set.Icc x z from ⟨by linarith,by linarith⟩)
    linarith
  have hy := hn.trans (hu ⟨hxy.le,hyz.le⟩)
  unfold g at hy
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  linarith only [hy]

private def slopesAt (f : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {s | ∃ y > x, s = (f y - f x)/(y-x)}

private theorem slope_bound (h : MidConcave f) (hx : 0 < x) (hxy : x < y) :
    ∀ d ∈ slopesAt f y, d ≤ (f y - f x)/(y-x) := by
  rintro _ ⟨z,hyz,rfl⟩
  exact h.slopes hx hxy hyz

private theorem line (h : MidConcave f) (hx : 0 < x) (hy : 0 < y) :
    f y - f x ≤ sSup (slopesAt f x) * (y-x) := by
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · rw [← div_le_iff₀ (sub_pos.mpr hxy)]
    exact le_csSup ⟨_,h.slope_bound (half_pos hx) (half_lt_self hx)⟩ ⟨y,hxy,rfl⟩
  · simp
  rw [← le_div_iff_of_neg (sub_neg.mpr hyx),← neg_div_neg_eq,neg_sub,neg_sub]
  exact csSup_le ⟨_,x+1,by linarith,rfl⟩ (h.slope_bound hy hyx)

theorem supports (h : MidConcave f) : ∃ d, Supports f d := by
  let d (x : ℝ) := sSup (slopesAt f x)
  have H {x y} (hx : 0 < x) (hy : 0 < y) : 0 ≤ f x + d x * (y-x) :=
    (h.nonneg hy).trans (by linarith only [show f y - f x ≤ d x * (y-x) from h.line hx hy])
  have hp {x} (hx : 0 < x) : 0 ≤ d x := by
    by_contra! hd
    have hf := h.nonneg hx
    have hh := H hx (add_pos hx (div_pos (add_pos_of_nonneg_of_pos hf zero_lt_one) (neg_pos.mpr hd)))
    rw [add_sub_cancel_left,div_neg,mul_neg,mul_div_cancel₀ _ hd.ne] at hh
    linarith
  refine ⟨d,hp,?_,fun hx hy => h.line hx hy⟩
  intro x hx
  by_contra! hf
  have hd := lt_of_le_of_ne (hp hx) (fun he => by
    rw [← he,zero_mul] at hf
    exact (h.nonneg hx).not_gt hf)
  have hh := H hx (div_pos (half_pos (sub_pos.mpr hf)) hd)
  rw [mul_sub,mul_div_cancel₀ _ hd.ne'] at hh
  linarith

end MidConcave

end ArithmeticDerivative.Collision.Ordinary.Phase
