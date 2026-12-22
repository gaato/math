module

public import ArithmeticDerivative.Concentration.Windows.Profiles
public import ArithmeticDerivative.Concentration.Phase.Curvature
public import NumberTheory.Distribution.SummableVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable derivative bounds for mean gap counts
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


variable {m K : ℕ} {a x y : ℝ} {p : ℝ → ℚ → ℝ}

private def major (a : ℝ) := envelope (countingProfile a)

private def slopeBound (a x : ℝ) :=
  2 * (deriv (countingProfile a) x + deriv (countingProfile a) (2*x)*2)

private theorem major_deriv (ha : topRate < a) (hx : 0 < x) :
    HasDerivAt (major a) (slopeBound a x) x := by
  have h : HasDerivAt (fun u : ℝ => 2*u) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  have h₁ := (counting_derivative ha (show 0 < 2*x by positivity)).comp x h
  exact ((counting_derivative ha hx).add h₁).const_mul 2

private theorem slope_continuous (ha : topRate < a) (hx : 0 < x) :
    ContinuousAt (slopeBound a) x := by
  have h := (counting_supports ha).2
  exact ((h x hx).add (((h (2*x) (by positivity)).comp
    (continuousAt_id.const_mul _)).mul_const 2)).const_mul 2

private theorem group_bound (hp : PhaseWeights m K a p) (ha : topRate < a)
    (D : Finset ℚ) (hx : 0 < x) :
    |groupProfile m a p D x| ≤ major a x := by
  have ht := (hp (phaseAt m a x)).1.total
  have hn := (hp (phaseAt m a x)).1.nonneg
  have hs := (ht.summable.sum_le_tsum D (fun d _ => hn d)).trans_eq ht.tsum_eq
  have hh : 0 < gain a x := profile_gain ha hx
  have hu : 0 ≤ countingProfile a x :=
    (mul_nonneg ((counting_supports ha).1.nonneg hx) hx.le).trans ((counting_supports ha).1.bound hx)
  simp only [groupProfile,gapProfile,← sum_mul]
  rw [abs_of_nonneg (mul_nonneg (sum_nonneg fun d _ => hn d) hh.le)]
  apply (mul_le_of_le_one_left hh.le hs).trans
  unfold gain major envelope at *
  linarith

private theorem group_deriv (hp : PhaseWeights m K a p) (hm : 0 < m) (ha : topRate < a)
    (D : Finset ℚ) (hx : 0 < x) :
    let f := groupProfile m a p D
    HasDerivAt f (deriv f x) x ∧ ContinuousAt (deriv f) x ∧
      |deriv f x| ≤ slopeBound a x ∧
      ∀ y ≥ x, |deriv f x - deriv f y| ≤ slopeBound a x - slopeBound a y := by
  refine curvature (g := major a) ?_ ?_ (fun h => major_deriv ha h)
    (fun h => slope_continuous ha h) hx
  · refine ⟨fun h => (major_deriv ha h).continuousAt.add (hp.group_continuous hm ha h D),
      fun h => ?_,?_⟩
    · linarith only [(abs_le.mp (group_bound hp ha D h)).1]
    intro r s t hr hrs he
    have H := (abs_le.mp (hp.group_bend hm ha hr hrs he D)).1
    unfold major
    unfold bend at H
    linarith only [H]
  refine ⟨fun h => (major_deriv ha h).continuousAt.sub (hp.group_continuous hm ha h D),
    fun h => sub_nonneg.mpr (abs_le.mp (group_bound hp ha D h)).2,?_⟩
  intro r s t hr hrs he
  have H := (abs_le.mp (hp.group_bend hm ha hr hrs he D)).2
  unfold major
  unfold bend at H
  linarith only [H]

theorem PhaseWeights.gap_derivative (hp : PhaseWeights m K a p)
    (hm : 0 < m) (ha : topRate < a) (d : ℚ) (hx : 0 < x) :
    HasDerivAt (gapProfile m a p d) (deriv (gapProfile m a p d) x) x ∧
      ContinuousAt (deriv (gapProfile m a p d)) x := by
  have h := group_deriv hp hm ha {d} hx
  have he : groupProfile m a p {d} = gapProfile m a p d := by
    ext t
    simp [groupProfile]
  rw [he] at h
  exact ⟨h.1,h.2.1⟩

theorem PhaseWeights.gap_envelope (hp : PhaseWeights m K a p)
    (hm : 0 < m) (ha : topRate < a) (hx : 0 < x) (hxy : x ≤ y) :
    ∃ v : ℚ → ℝ, Summable v ∧ ∀ u ∈ Set.Icc x y, ∀ d, |deriv (gapProfile m a p d) u| ≤ v d := by
  have he (D : Finset ℚ) (u : ℝ) (hu : 0 < u) :
      deriv (groupProfile m a p D) u = ∑ d ∈ D, deriv (gapProfile m a p d) u :=
    (HasDerivAt.fun_sum (u := D) (A := gapProfile m a p)
      (A' := fun d => deriv (gapProfile m a p d) u) fun d _ =>
        (hp.gap_derivative hm ha d hu).1).deriv
  apply summable_envelope_of_variation (g := slopeBound a)
    (fun d _ h => (hp.gap_derivative hm ha d h).2) _ _ hx hxy
  · intro D u hu
    rw [← he D u hu]
    exact (group_deriv hp hm ha D hu).2.2.1
  intro D u w hu huw
  rw [sum_sub_distrib,← he D u hu,← he D w (hu.trans_le huw)]
  exact (group_deriv hp hm ha D hu).2.2.2 w huw

end ArithmeticDerivative.Collision.Ordinary.Windows
