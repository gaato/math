module

public import ArithmeticDerivative.Concentration.Phase.Midpoints
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling a summand of a smooth concave function
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase
open Real Filter Topology Finset
open scoped Classical


variable {g f d u v : ℝ → ℝ} {x y : ℝ}

theorem Supports.antitone (h : Supports f d) (hx : 0 < x) (hxy : x ≤ y) : d y ≤ d x := by
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hlt)).mp
  linarith only [h.line hx (hx.trans hlt),h.line (hx.trans hlt) hx]

theorem Supports.unique (h : Supports g u) (hx : 0 < x) (hd : HasDerivAt g (d x) x) :
    u x = d x := by
  have hm : IsLocalMax (fun y => g y - u x * y) x := by
    filter_upwards [lt_mem_nhds hx] with y hy
    change g y - u x * y ≤ g x - u x * x
    linarith only [h.line hx hy]
  have H := hm.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id' x).const_mul (u x)))
  linarith

private theorem dominated_continuous (h : ∀ {x y}, 0 < x → x ≤ y →
    |u x - u y| ≤ d x - d y) (hx : 0 < x) (hd : ContinuousAt d x) :
    ContinuousAt u x := by
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (tendsto_iff_dist_tendsto_zero.mp hd)
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total y x with hxy|hxy
  · exact (h hy hxy).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (d y)]
  exact (h hx hxy).trans (le_abs_self _)

/-- When g+f and g-f are nonnegative and midpoint-concave and g is
C¹, their supporting slopes add up to twice the derivative of g.
Each slope is antitone, so neither can have a jump. -/
theorem curvature (hp : MidConcave (fun t => g t + f t))
    (hn : MidConcave (fun t => g t - f t))
    (hd : ∀ {x}, 0 < x → HasDerivAt g (d x) x) (hc : ∀ {x}, 0 < x → ContinuousAt d x) :
    ∀ {x}, 0 < x → HasDerivAt f (deriv f x) x ∧ ContinuousAt (deriv f) x ∧
      |deriv f x| ≤ d x ∧ ∀ y ≥ x, |deriv f x - deriv f y| ≤ d x - d y := by
  obtain ⟨u,hu⟩ := hp.supports
  obtain ⟨v,hv⟩ := hn.supports
  have hsum {x} (hx : 0 < x) : u x + v x = 2*d x := by
    have hh := (hd hx).const_mul 2
    have h := hh.congr_of_eventuallyEq
      (show (fun t => (g t + f t) + (g t - f t)) =ᶠ[𝓝 x] (fun t => 2*g t)
        from .of_forall fun _ => by ring)
    exact (hu.add hv).unique (d := fun t => 2*d t) hx h
  let h (x : ℝ) := u x - d x
  have hvary {x y} (hx : 0 < x) (hxy : x ≤ y) : |h x - h y| ≤ d x - d y := by
    rw [abs_le]
    unfold h
    constructor <;> linarith only [hu.antitone hx hxy,hv.antitone hx hxy,hsum hx,
      hsum (hx.trans_le hxy)]
  have hcont {x} (hx : 0 < x) : ContinuousAt h x := dominated_continuous hvary hx (hc hx)
  have hdr {x} (hx : 0 < x) : HasDerivAt f (h x) x := by
    have hh : ContinuousAt u x := by
      have he : u = fun t => h t + d t := by ext; simp [h]
      rw [he]
      exact (hcont hx).add (hc hx)
    have he := (hu.hasDerivAt hx hh).sub (hd hx)
    apply he.congr_of_eventuallyEq
    exact .of_forall fun _ => (add_sub_cancel_left ..).symm
  intro x hx
  have he : deriv f =ᶠ[𝓝 x] h := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (hdr hy).deriv
  rw [(hdr hx).deriv]
  refine ⟨hdr hx,(hcont hx).congr he.symm,?_,?_⟩
  · rw [abs_le]
    unfold h
    constructor <;> linarith only [hu.nonneg hx,hv.nonneg hx,hsum hx]
  intro y hy
  rw [(hdr (hx.trans_le hy)).deriv]
  exact hvary hx hy

end ArithmeticDerivative.Collision.Ordinary.Phase
