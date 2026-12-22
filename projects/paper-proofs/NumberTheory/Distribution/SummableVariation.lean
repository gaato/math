module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-!
# Summable envelopes from a common bound on variation

A bound for all coordinate sums controls the variation in ℓ¹.
In particular the sum of the coordinate maxima is finite, even if
each maximum is attained at a different point of the interval.
-/

public section
namespace NumberTheory.Distribution

open Finset
open scoped Classical

variable {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}

private theorem abs_sum_bound {F : ι → ℝ} {c : ℝ}
    (h : ∀ D : Finset ι, |∑ i ∈ D, F i| ≤ c) (D : Finset ι) :
    ∑ i ∈ D, |F i| ≤ 2*c := by
  let p := fun i => 0 ≤ F i
  rw [← sum_filter_add_sum_filter_not D p]
  have h₁ : ∑ i ∈ D with p i, |F i| = ∑ i ∈ D with p i, F i :=
    sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
  have h₂ : ∑ i ∈ D with ¬p i, |F i| = -∑ i ∈ D with ¬p i, F i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
  rw [h₁,h₂,two_mul]
  exact add_le_add (abs_le.mp (h _)).2 (neg_le.mpr (abs_le.mp (h _)).1)

private theorem varying_endpoints
    (h : ∀ D : Finset ι, ∀ x y, 0 < x → x ≤ y →
      |∑ i ∈ D, (f i x - f i y)| ≤ g x - g y)
    (D : Finset ι) (y : ι → ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hy : ∀ i ∈ D, y i ∈ Set.Icc a b) :
    ∑ i ∈ D, |f i a - f i (y i)| ≤ 2*(g a - g b) := by
  induction D using Finset.strongInductionOn generalizing a with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hne
    · simpa using abs_sum_bound (fun D => h D a b ha hab) ∅
    obtain ⟨i,hi,hmin⟩ := D.exists_min_image y hne
    have h₁ := abs_sum_bound (fun E => h E a (y i) ha (hy i hi).1) D
    have h₂ := ih (D.erase i) (erase_ssubset hi) (ha.trans_le (hy i hi).1) (hy i hi).2
      fun j hj => ⟨hmin j (mem_erase.mp hj).2,(hy j (mem_erase.mp hj).2).2⟩
    rw [sum_erase_eq_sub hi,sub_self,abs_zero,sub_zero] at h₂
    apply (sum_le_sum (s := D) (fun j _ => abs_sub_le (f j a) (f j (y i)) (f j (y j)))).trans
    rw [sum_add_distrib]
    exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem summable_envelope_of_variation
    (hc : ∀ i, ∀ x, 0 < x → ContinuousAt (f i) x)
    (h₁ : ∀ D : Finset ι, ∀ x, 0 < x → |∑ i ∈ D, f i x| ≤ g x)
    (h₂ : ∀ D : Finset ι, ∀ x y, 0 < x → x ≤ y →
      |∑ i ∈ D, (f i x - f i y)| ≤ g x - g y)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ v : ι → ℝ, Summable v ∧ ∀ x ∈ Set.Icc a b, ∀ i, |f i x| ≤ v i := by
  choose y hy hmax using fun i => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (show ContinuousOn (fun x => |f i x|) (Set.Icc a b) from fun x hx =>
      (hc i x (ha.trans_le hx.1)).abs.continuousWithinAt)
  refine ⟨fun i => |f i (y i)|,?_,fun x hx i => hmax i hx⟩
  apply summable_of_sum_le (c := 2*g a + 2*(g a - g b)) (fun _ => abs_nonneg _)
  intro D
  have hh (i : ι) : |f i (y i)| ≤ |f i a| + |f i a - f i (y i)| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le 0 (f i a) (f i (y i))
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_add_distrib]
  exact add_le_add (abs_sum_bound (fun E => h₁ E a ha) D)
    (varying_endpoints h₂ D y ha hab (fun i _ => hy i))

end NumberTheory.Distribution
