module

public import ArithmeticDerivative.Summatory.Expansion
public import NumberTheory.Correlations.Identification
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto

/-!
# Correlation asymptotic, uniform in the shift

Every polynomially bounded shift may vary with the sample size.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.Distribution
open NumberTheory.Correlations
open Finset Filter Topology Real Generalized

open Asymptotics

def correlation (h N : ℕ) := total (fun n => (L n:ℝ) * (L (n+h):ℝ)) N

theorem finite_error (h : ℕ) {N M : ℕ} (hn : 0 < N) (hle : N+h ≤ M) :
    |correlation h N - N * pairSum h M| ≤ (log M * logCost)^2 := by
  let test := fun (z : Index × Index) (n : ℕ) =>
    bit (modulus z.1 ∣ n) * bit (modulus z.2 ∣ n+h)
  have he : correlation h N = ∑ z ∈ box M, pairMass z * total (test z) N := by
    simp only [correlation,total,mul_sum]
    rw [sum_comm (s := box M)]
    apply sum_congr rfl
    intro n hmem
    obtain ⟨hn₀,hn₁⟩ := mem_Ioc.mp hmem
    rw [expansion hn₀ (show n ≤ M by omega),expansion (by omega : 0 < n+h)
      (show n+h ≤ M by omega),sum_mul,box,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp only [test,pairMass]; ring
  rw [he,pairSum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (box_bound (by omega)))
  intro z _
  rw [← mul_assoc,mul_comm (N:ℝ),mul_assoc,← mul_sub,abs_mul,abs_of_pos (pairMass_pos z)]
  exact mul_le_of_le_one_right (pairMass_pos z).le
    (overlap_count (modulus_pos z.1) (modulus_pos z.2) h N)

theorem correlation_bound (h : ℕ) {N : ℕ} (hn : 0 < N) :
    |correlation h N - N * coefficient h| ≤ 9 * logCost^2 * (4 + log (N+h:ℕ))^2 := by
  let M := N+h
  have hm : 0 < M := by dsimp [M]; omega
  have hl : (N:ℝ) ≤ M := by exact_mod_cast Nat.le_add_right N h
  have h₁ : |N * pairSum h M - N * coefficient h| ≤ 8 * logCost^2 * (4 + log M)^2 := by
    rw [abs_sub_comm,← mul_sub,abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pairSum_le _ _)))]
    refine le_trans (mul_le_mul hl
      (sub_le_iff_le_add'.mpr (coefficient_le h hm))
      (sub_nonneg.mpr (pairSum_le _ _)) (by positivity)) ?_
    rw [tailBound,mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
  refine le_trans (abs_sub_le _ (N*pairSum h M) _)
    ((add_le_add (finite_error h hn (le_refl M)) h₁).trans ?_)
  have hv := log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
  change _ ≤ 9 * logCost^2 * (4 + log M)^2
  nlinarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv (by linarith : log M ≤ 4+log M) 2) (sq_nonneg logCost)]

theorem correlation_bigO {h : ℕ → ℕ} {a : ℕ}
    (hh : ∀ᶠ N in atTop, N+h N ≤ N^a) :
    (fun N => correlation (h N) N - N * coefficient (h N))
      =O[atTop] (fun N : ℕ => (log N)^2) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine isBigO_iff.mpr ⟨9 * logCost^2 * (4+(a:ℝ))^2,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,hh] with N hv hn hle
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log N)),mul_assoc _ ((4+(a:ℝ))^2),
    ← mul_pow]
  refine (correlation_bound _ hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hl := log_le_log (by positivity : 0 < ((N+h N:ℕ):ℝ))
    (by exact_mod_cast hle : ((N+h N:ℕ):ℝ) ≤ (N:ℝ)^a)
  rw [log_pow] at hl
  have h₁ : (1:ℝ) ≤ ((N+h N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N+h N by omega)
  exact pow_le_pow_left₀ (add_nonneg (by norm_num) (log_nonneg h₁)) (by linarith) _

theorem correlation_uniform {h : ℕ → ℕ} {a : ℕ}
    (hh : ∀ᶠ N in atTop, N+h N ≤ N^a) :
    Tendsto (fun N => correlation (h N) N / N - coefficient (h N)) atTop (𝓝 0) := by
  have hl : (fun N : ℕ => (log N)^2) =o[atTop] fun N : ℕ => (N:ℝ) := by
    apply (isLittleO_iff_tendsto (fun n hn => by simp_all)).mpr
    simpa only [one_mul,add_zero,Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ((correlation_bigO hh).trans_isLittleO hl).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  field_simp

theorem correlation_limit (h : ℕ) :
    Tendsto (fun N : ℕ => correlation h N / N) atTop (𝓝 (coefficient h)) := by
  have hh : ∀ᶠ N : ℕ in atTop, N+h ≤ N^2 := by
    filter_upwards [eventually_ge_atTop h,eventually_ge_atTop 2] with N hl hn
    nlinarith
  simpa using (correlation_uniform (h := fun _ => h) hh).add_const (coefficient h)

theorem correlation_identifies (a b : ℕ) :
    Tendsto (fun N : ℕ => (correlation a N - correlation b N) / N) atTop (𝓝 0) ↔ a = b := by
  constructor
  · intro ht
    simp_rw [sub_div] at ht
    exact coefficient_injective (sub_eq_zero.mp (tendsto_nhds_unique
      ((correlation_limit a).sub (correlation_limit b)) ht))
  rintro rfl
  simp

end ArithmeticDerivative.Summatory
