module

public import ArithmeticDerivative.Concentration.Diffuse
public import ArithmeticDerivative.Questions.Addition
import ArithmeticDerivative.Growth

/-!
# Sparse relations between two arithmetic derivatives
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.Distribution
open Filter Real
open scoped Topology

/-- Casting the logarithmic derivative to the reals. -/
theorem D_real (n : ℕ) : (D n:ℝ) = n * (L n:ℝ) := by
  exact_mod_cast (show (↑(D n):ℚ) = (n:ℚ)*L n from cast_D n)

theorem slope_div : Tendsto (fun n : ℕ => (L n:ℝ)/n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by positivity
    exact div_nonneg (nonneg_of_mul_nonneg_right (by rw [← D_real]; positivity) hp) hp.le
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  refine div_le_div_of_nonneg_right ((mul_le_mul_iff_right₀ hp).mp ?_) hp.le
  rw [← D_real]
  exact derivative_upper hn

variable {a b : ℕ} {u v : ℤ}

noncomputable def form (a b : ℕ) (u v : ℤ) (n : ℕ) :=
  (u:ℝ)*(L n:ℝ) + ((a:ℤ)*v:ℤ)*(L (a*n+b):ℝ)

noncomputable def adjusted (a b : ℕ) (u v : ℤ) (y : ℝ) (n : ℕ) :=
  ((u:ℝ)*D n + (v:ℝ)*D (a*n+b) - y) / n

/-- The two normalized expressions differ by a vanishing term. -/
theorem adjustment (ha : 0 < a) (b : ℕ) (u v : ℤ) (y : ℝ) :
    Tendsto (fun n => adjusted a b u v y n - form a b u v n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => a*n+b) atTop atTop :=
    tendsto_atTop_mono (f := id)
      (fun n => (Nat.le_mul_of_pos_left n ha).trans (Nat.le_add_right ..)) tendsto_id
  have hh : Tendsto (fun n : ℕ => (a:ℝ) + (b:ℝ)/n) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := (b:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_add (a:ℝ)
  have hl := (((slope_div.comp ht).mul hh).const_mul ((v:ℝ)*b)).sub
    ((tendsto_const_nhds (x := y)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_mul,mul_zero,sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < a*n+b := by positivity
  simp only [Function.comp_apply,adjusted,form,D_real,Nat.cast_add,Nat.cast_mul,Int.cast_mul,
    Int.cast_natCast]
  field_simp
  ring

/-- A single reduction handles affine relations between derivatives
at distinct linear arguments, including all fixed adjacent differences. -/
theorem relation (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) (v : ℤ) (w y : ℝ) :
    Density (fun n : ℕ => (u:ℝ) * D n + (v:ℝ) * D (a*n+b) = w*n + y) 0 := by
  have ht := (adjustment ha b u v y).abs
  rw [abs_zero] at ht
  refine (linear ha hb u ((a:ℤ)*v) hu).shrinking ht (x := w) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn he
  rw [adjusted,he,add_sub_cancel_right,mul_div_cancel_right₀ w (by positivity),abs_sub_comm]
  exact le_rfl

theorem relation_int (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) (v w y : ℤ) :
    Density (fun n : ℕ => u * D n + v * D (a*n+b) = w*n + y) 0 := by
  refine (relation ha hb hu v w y).congr fun n => ?_
  exact_mod_cast (Iff.rfl (a := u * D n + v * D (a*n+b) = w*n + y))

theorem gap (hb : 0 < b) (k : ℤ) :
    Density (fun n : ℕ => (D (n+b):ℤ) - D n = k) 0 := by
  refine (relation_int one_pos hb (u := -1) (by decide) 1 0 k).congr fun n => ?_
  simp only [one_mul,zero_mul,zero_add,neg_mul]
  omega

theorem neighbours (hb : 0 < b) : Density (fun n => D n = D (n+b)) 0 :=
  (gap hb 0).congr fun _ => by omega

theorem addition (hb : 0 < b) : Density (fun n => PreservesSum n b) 0 :=
  (gap hb (D b)).congr fun n => by unfold PreservesSum; omega

end ArithmeticDerivative.Concentration
