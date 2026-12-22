module

public import ArithmeticDerivative.Summatory.Expansion
public import NumberTheory.Correlations.PowerSpacing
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

/-- Convert separation at scale 2/R to recovery from a finite sample. -/
theorem nearest_of_separation {a b M N : ℕ} (ha : a ≤ M) {R : ℝ} (hR : 0 < R)
    (hsep : 2/R ≤ |coefficient a - coefficient b|)
    (hN : 9 * R * logCost^2 * (4 + log (N+M:ℕ))^2 < N) :
    |correlation a N / N - coefficient a| < |correlation a N / N - coefficient b| := by
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hn' : 0 < N := by exact_mod_cast hn
  have hu : |correlation a N - N * coefficient a| ≤
      9 * logCost^2 * (4 + log (N+M:ℕ))^2 := by
    apply (correlation_bound a hn').trans
    have hl := log_nonneg (show (1:ℝ) ≤ (N+a:ℕ) by exact_mod_cast (show 1 ≤ N+a by omega))
    have hs : log (N+a:ℕ) ≤ log (N+M:ℕ) := log_le_log (by positivity) (by gcongr)
    gcongr
  have he : |correlation a N / N - coefficient a| < 1/R := by
    rw [div_sub' hn.ne',abs_div,abs_of_pos hn,div_lt_div_iff₀ hn hR]
    refine (mul_le_mul_of_nonneg_right hu hR.le).trans_lt ?_
    linarith only [hN]
  have hl := hsep.trans (abs_sub_le (coefficient a) (correlation a N / N) (coefficient b))
  rw [abs_sub_comm (coefficient a),show 2/R = 2*(1/R) by ring] at hl
  linarith only [he,hl]

/-- A sufficient sample size when any nonnegative shift is possible. -/
theorem correlation_nearest {a b M N : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b)
    (hN : 48 * (M:ℝ)^8 * logCost^2 * (4 + log (N+M:ℕ))^2 < N) :
    |correlation a N / N - coefficient a| < |correlation a N / N - coefficient b| := by
  have hm : 0 < M := by omega
  apply nearest_of_separation ha (show 0 < 16*(M:ℝ)^8/3 by positivity)
  · rw [show 2/(16*(M:ℝ)^8/3) = 3/(8*(M:ℝ)^8) by ring]
    exact coefficient_separation ha hb hab
  linarith only [hN]

/-- Restricting the search to prime powers replaces M⁸ by M⁴. -/
theorem correlation_nearest_power {a b M N : ℕ} (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hab : a ≠ b)
    (hN : 9 * (M:ℝ)^4 * logCost^2 * (4 + log (N+M:ℕ))^2 < N) :
    |correlation a N / N - coefficient a| < |correlation a N / N - coefficient b| := by
  have hm : 0 < M := by omega
  exact nearest_of_separation haM (by positivity) (power_separation ha hb haM hbM hab) hN

/-- The finite sums themselves are injective on the entire search range. -/
theorem correlation_injOn {M N : ℕ}
    (hN : 48 * (M:ℝ)^8 * logCost^2 * (4 + log (N+M:ℕ))^2 < N) :
    Set.InjOn (fun h => correlation h N) (Set.Iic M) := by
  intro a ha b hb he
  by_contra hab
  have h := correlation_nearest ha hb hab hN
  change correlation a N = correlation b N at he
  rw [he] at h
  exact (correlation_nearest hb ha (Ne.symm hab) hN).not_ge h.le

end ArithmeticDerivative.Summatory
