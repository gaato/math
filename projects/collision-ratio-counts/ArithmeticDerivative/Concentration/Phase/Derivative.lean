module

public import ArithmeticDerivative.Concentration.Phase.LayerDerivative
public import ArithmeticDerivative.Concentration.Phase.Asymptotic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous differentiability of the periodic main term

A tail of layers is nondecreasing with supporting slope at most its
value divided by the argument. Pointwise convergence of their sum
therefore controls the tails of the derivatives on compact intervals.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology

variable {a x y ε : ℝ} {k l : ℕ}

def pairSlope (a : ℝ) (j : ℕ) (t : ℝ) :=
  (step a^(j+1))⁻¹ * deriv (profile a) (t*base a^(j+1)) * base a^(j+1) +
    step a^(j+1) * deriv (profile a) (t*(base a^(j+1))⁻¹) * (base a^(j+1))⁻¹

def windowSlope (a : ℝ) (l : ℕ) (t : ℝ) :=
  deriv (profile a) t + ∑ j ∈ range l, pairSlope a j t

theorem pair_supports (ha : topRate < a) (j : ℕ) :
    Supports (fun t => pair a t j) (pairSlope a j) := by
  have hb := pow_pos (base_pos a) (j+1)
  have hd := pow_pos (step_pos a) (j+1)
  have h := (profile_supports ha).1
  have hi := (h.scale hb (inv_pos.mpr hd)).add (h.scale (inv_pos.mpr hb) hd)
  unfold pair pairSlope
  simpa only [div_eq_mul_inv,mul_comm (step a ^ (j+1))⁻¹] using hi

theorem pairSlope_continuous (ha : topRate < a) (hx : 0 < x) (j : ℕ) :
    ContinuousAt (pairSlope a j) x := by
  have hb := pow_pos (base_pos a) (j+1)
  have h (u : ℝ) (hu : 0 < u) :
      ContinuousAt (fun t => deriv (profile a) (t*u)) x :=
    ((profile_supports ha).2 (x*u) (mul_pos hx hu)).comp
      (f := fun t : ℝ => t*u) (continuousAt_id.mul_const u)
  exact (((h _ hb).const_mul _).mul_const _).add
    (((h _ (inv_pos.mpr hb)).const_mul _).mul_const _)

theorem window_supports (ha : topRate < a) (l : ℕ) :
    Supports (fun t => window a t l) (windowSlope a l) :=
  (profile_supports ha).1.add (Supports.sum _ (pair_supports ha))

theorem windowSlope_continuous (ha : topRate < a) (hx : 0 < x) (l : ℕ) :
    ContinuousAt (windowSlope a l) x := by
  have h : ContinuousAt (fun t => ∑ j ∈ range l, pairSlope a j t) x :=
    tendsto_finsetSum _ (fun j _ => (pairSlope_continuous ha hx j).tendsto)
  exact ((profile_supports ha).2 _ hx).add h

private theorem tail_supports (ha : topRate < a) (h : k ≤ l) :
    Supports (fun t => window a t l - window a t k)
      (fun t => windowSlope a l t - windowSlope a k t) := by
  have hi := Supports.sum (range l \ range k) (pair_supports ha)
  unfold window windowSlope
  simpa only [sum_sdiff_eq_sub (range_mono h),add_sub_add_left_eq_sub] using hi

private theorem tail_small (ha : topRate < a) (hx : 0 < x) (he : 0 < ε) :
    ∃ k : ℕ, ∀ l ≥ k, ∀ y : ℝ, x/2 < y → y < 2*x →
      0 ≤ windowSlope a l y - windowSlope a k y ∧
      windowSlope a l y - windowSlope a k y ≤ ε := by
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp (window_limit ha (by positivity : 0 < 2*x)).cauchySeq
    (ε*(x/2)) (by positivity)
  refine ⟨k,fun l hl y hy hy' => ?_⟩
  have hp := (half_pos hx).trans hy
  have h := tail_supports ha hl
  have ht := hk l hl k le_rfl
  rw [Real.dist_eq,abs_lt] at ht
  refine ⟨h.nonneg hp,le_of_mul_le_mul_right ?_ hp⟩
  exact (h.bound hp).trans ((h.mono hp hy'.le).trans
    (ht.2.le.trans (mul_le_mul_of_nonneg_left hy.le he.le)))

theorem window_variation (ha : topRate < a) : smallVariation (windowSlope a) := by
  intro x hx ε he
  obtain ⟨k,hk⟩ := tail_small ha hx (half_pos he)
  have h₁ : x / 2 < x := half_lt_self hx
  have h₂ : x < 2*x := by linarith
  filter_upwards [lt_mem_nhds h₁,gt_mem_nhds h₂,
    Metric.continuousAt_iff'.mp (windowSlope_continuous ha hx k) _ (half_pos he)]
      with y hy hy' hd
  filter_upwards [eventually_ge_atTop k] with l hl
  rw [Real.dist_eq,abs_lt] at hd
  have hs := hk l hl y hy hy'
  have ht := hk l hl x h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [hd,hs,ht]

theorem counting_supports (ha : topRate < a) :
    Supports (countingProfile a) (deriv (countingProfile a)) ∧
      ∀ x : ℝ, 0 < x → ContinuousAt (deriv (countingProfile a)) x :=
  supports_limit (fun l => window_supports ha l) (fun _ hx => window_limit ha hx) (window_variation ha)

theorem counting_derivative (ha : topRate < a) (hx : 0 < x) :
    HasDerivAt (countingProfile a) (deriv (countingProfile a) x) x :=
  (counting_supports ha).1.hasDerivAt hx ((counting_supports ha).2 _ hx)

theorem counting_contDiff (ha : topRate < a) :
    ContDiffOn ℝ 1 (countingProfile a) (Set.Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ hx => (counting_derivative ha hx).differentiableAt.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr fun x hx => ((counting_supports ha).2 x hx).continuousWithinAt⟩

/-- The periodic multiplier is continuously differentiable on the
positive half-line, even at the central phase. -/
theorem wave_contDiff (ha : topRate < a) : ContDiffOn ℝ 1 (wave a) (Set.Ioi 0) :=
  (counting_contDiff ha).div
    (contDiffOn_id.rpow_const_of_ne (p := beta a) (fun _ hx => ne_of_gt hx))
    (fun _ hx => (rpow_pos_of_pos hx _).ne')

end ArithmeticDerivative.Collision.Ordinary.Phase
