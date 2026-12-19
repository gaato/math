module

public import ArithmeticDerivative.Concentration.Reflection
public import ArithmeticDerivative.Concentration.Equations

/-!
# Distribution of the ordinary derivative differences
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns
open NumberTheory.Distribution
open Filter
open scoped Topology

variable {a b h : ℕ} {u : ℤ}

theorem inequality (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) (v : ℤ) (w y : ℝ) :
    Density (fun n : ℕ => (u:ℝ)*D n + (v:ℝ)*D (a*n+b) ≤ w*n + y)
      (cdf (form a b u v) w) := by
  have hf : HasLaw (form a b u v) := linear_law ha hb u ((a:ℤ)*v) hu
  have hd : Diffuse (form a b u v) := linear ha hb u ((a:ℤ)*v) hu
  refine hf.threshold hd (adjustment ha b u v y) w ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [adjusted,div_le_iff₀ (by positivity : (0:ℝ) < n),sub_le_iff_le_add]

/-- The density does not depend on the constant offset y. -/
theorem difference_le (hh : 0 < h) (x y : ℝ) :
    Density (fun n : ℕ => (D (n+h):ℝ) - D n ≤ x*n + y) (cdf (gapSlope h) x) := by
  have he : form 1 h (-1) 1 = gapSlope h := by
    funext n
    simp [form,gapSlope,sub_eq_neg_add]
  rw [← he]
  exact (inequality one_pos hh (u := -1) (by decide) 1 x y).congr fun n => by
    simp [sub_eq_neg_add]

theorem median (hh : 0 < h) : cdf (gapSlope h) 0 = 1/2 := by
  have ht := gap_symmetry hh 0
  rw [neg_zero] at ht
  linarith

theorem rises (hh : 0 < h) : Density (fun n => D n < D (n+h)) (1/2) := by
  have ht := (difference_le hh 0 0).complement
  rw [median hh,show (1:ℝ) - 1/2 = 1/2 by norm_num] at ht
  exact ht.congr fun n => by simp

theorem falls (hh : 0 < h) : Density (fun n => D (n+h) < D n) (1/2) := by
  have ht := (rises hh).complement
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at ht
  apply ht.change
  exact (neighbours hh).subzero (.of_forall fun _ _ => by omega)

end ArithmeticDerivative.Concentration
