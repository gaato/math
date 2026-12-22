module

public import ArithmeticDerivative.Summatory.Slopes
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.LinearCombination

/-!
# Partial summation and the ordinary error term
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.Distribution
open Finset Filter Topology Real Generalized

def loss (d : ℕ → ℝ) (N : ℕ) := N * K d - total (fun n => d n/n) N
def error (d : ℕ → ℝ) (N : ℕ) := total d N - (K d/2) * (N:ℝ)^2

variable {d : ℕ → ℝ}

theorem total_succ (f : ℕ → ℝ) (N : ℕ) :
    total f (N+1) = total f N + f (N+1) :=
  sum_Ioc_succ_top (Nat.zero_le N) f

theorem partial_summation (d : ℕ → ℝ) (N : ℕ) :
    error d N = (∑ i ∈ range N, loss d i) - N * loss d N + K d*N/2 := by
  induction N with
  | zero => simp [error,total]
  | succ N ih =>
    unfold error loss at ih ⊢
    rw [sum_range_succ,total_succ,total_succ]
    push_cast
    have hpos : (0:ℝ) < (N:ℝ)+1 := by positivity
    field_simp
    simp only [mul_comm _ (K d)] at ih
    linear_combination 2 * ih

theorem log_nat_mono {m n : ℕ} (h : m ≤ n) : log m ≤ log n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using log_nat_nonneg n
  exact log_le_log (by positivity) (by exact_mod_cast h)

theorem error_bound (hd : Generalized.Leibniz d) (h : Regular d) (N : ℕ) :
    |error d N| ≤ (4 * budget d + |K d|/2) * (N * (1+log N)) := by
  have hn := log_nat_nonneg N
  have hc := budget_nonneg d
  have hb (i : ℕ) (hi : i < N) : |loss d i| ≤ 2 * (1 + log N) * budget d :=
    (slope_error hd h i).trans (by have := log_nat_mono hi.le; gcongr)
  rw [partial_summation]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),abs_div,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs := abs_total hb
  have ht := mul_le_mul_of_nonneg_left (slope_error hd h N) (Nat.cast_nonneg (α:=ℝ) N)
  change (N:ℝ) * |loss d N| ≤ _ at ht
  nlinarith only [hs,ht,mul_nonneg (mul_nonneg (abs_nonneg (K d))
    (Nat.cast_nonneg (α:=ℝ) N)) hn]

open Asymptotics

def scale (N : ℕ) := N * log (N:ℝ)

theorem scale_nonneg (N : ℕ) : 0 ≤ scale N :=
  mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg N)

theorem scale_mono : Monotone scale := fun _ _ h =>
  mul_le_mul (Nat.cast_le.mpr h) (log_nat_mono h) (log_nat_nonneg _) (Nat.cast_nonneg _)

theorem error_bigO (hd : Generalized.Leibniz d) (h : Regular d) :
    error d =O[atTop] scale := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine isBigO_iff.mpr ⟨(4*budget d + |K d|/2)*2,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with N hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (scale_nonneg N),mul_assoc]
  apply (error_bound hd h N).trans
  apply mul_le_mul_of_nonneg_left _ (by have := budget_nonneg d; positivity)
  unfold scale
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem average_limit (hd : Generalized.Leibniz d) (h : Regular d) :
    Tendsto (fun N : ℕ => total d N / (N:ℝ)^2) atTop (𝓝 (K d / 2)) := by
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl : scale =o[atTop] fun N : ℕ => (N:ℝ)^2 := by
    apply (isLittleO_iff_tendsto (fun n hn => by simp_all [scale])).mpr
    apply Tendsto.congr' _ (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [eventually_gt_atTop 0] with N hn
    simp only [Function.comp_apply,scale]
    field_simp
  have he := ((error_bigO hd h).trans_isLittleO hl).tendsto_div_nhds_zero
  have ht' := he.add_const (K d/2)
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [error]
  field_simp
  ring

end ArithmeticDerivative.Summatory
