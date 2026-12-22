module

public import ArithmeticDerivative.Summatory.Correlation
public import NumberTheory.Correlations.CompositePowers

/-!
# Explicit correlation errors and recovery

Discrete partial summation keeps the contribution of the existing box in
the remainder. A quadratic lower bound for exp supplies the one-step
estimate for the logarithmic majorant.
-/

@[expose] public section
noncomputable section

namespace NumberTheory.Correlations
open Finset Real Distribution

private def weightSum (M : ℕ) := ∑ z ∈ box M, pairMass z

private def majorant (x : ℝ) := logCost^2 * ((log x)^2 + 2 * log x + 2)

private theorem majorant_step {x : ℝ} (hx : 1 ≤ x) :
    x * (majorant (x+1) - majorant x) ≤ logCost^2 * (2 * log x + 2) := by
  have hx' : 0 < x := by linarith
  have hd := quadratic_le_exp_of_nonneg (sub_nonneg.mpr
    (log_le_log hx' (show x ≤ x+1 by linarith)))
  rw [exp_sub,exp_log (by positivity),exp_log hx',le_div_iff₀ hx'] at hd
  have hl := add_one_le_exp (log (x+1) - log x)
  rw [exp_sub,exp_log (by positivity),exp_log hx',le_div_iff₀ hx'] at hl
  unfold majorant
  rw [← mul_sub, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hd, mul_le_mul_of_nonneg_left hl (log_nonneg hx)]

private def remainderBound (M : ℕ) := (majorant M - weightSum M) / M

private theorem remainder_nonneg {M : ℕ} (hm : 0 < M) : 0 ≤ remainderBound M := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  apply (box_bound hm).trans
  unfold majorant
  rw [mul_comm, mul_pow]
  have hl := log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

private theorem remainder_step {M : ℕ} (hm : 0 < M) :
    (weightSum (M+1) - weightSum M) / (M+1:ℕ) + remainderBound (M+1) ≤ remainderBound M := by
  unfold remainderBound
  push_cast
  have h := majorant_step (show (1:ℝ) ≤ M by exact_mod_cast hm)
  have hw : weightSum M ≤ (log M * logCost)^2 := box_bound hm
  field_simp
  unfold majorant at *
  linarith only [h,hw]

private theorem pairSum_layer (h M : ℕ) :
    pairSum h (M+1) - pairSum h M ≤ (weightSum (M+1) - weightSum M) / (M+1:ℕ) := by
  have hs := box_mono (Nat.le_succ M)
  unfold pairSum weightSum
  rw [← sum_sdiff_eq_sub hs, ← sum_sdiff_eq_sub hs, sum_div]
  refine sum_le_sum fun z hz => ?_
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (pairMass_pos z).le
  apply overlap_le (modulus_pos _) (modulus_pos _) _ (Nat.succ_pos _)
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  simp only [box,mem_product,mem_powers] at hz hn
  omega

/-- Uniform explicit tail, obtained by discrete partial summation. -/
theorem coefficient_log_bound (h : ℕ) {M : ℕ} (hm : 0 < M) :
    coefficient h ≤ pairSum h M +
      logCost^2 * ((log M)^2 + 2 * log M + 2) / M := by
  suffices coefficient h ≤ pairSum h M + remainderBound M by
    exact this.trans (add_le_add_right (div_le_div_of_nonneg_right
      (sub_le_self _ (sum_nonneg fun z _ => (pairMass_pos z).le)) (Nat.cast_nonneg _)) _)
  have step {T : ℕ} (ht : M ≤ T) :
      pairSum h T + remainderBound T ≤ pairSum h M + remainderBound M := by
    induction T, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ T ht ih => linarith only [ih,pairSum_layer h T,remainder_step (hm.trans_le ht)]
  apply ciSup_le
  intro T
  exact (pairSum_mono h (le_max_right M T)).trans
    ((le_add_of_nonneg_right (remainder_nonneg (hm.trans_le (le_max_left M T)))).trans
      (step (le_max_left M T)))

end NumberTheory.Correlations

namespace ArithmeticDerivative.Summatory
open NumberTheory.Correlations Real

/-- The uniform error in Proposition 2.1, including the constant. -/
theorem correlation_explicit_bound (h : ℕ) {N : ℕ} (hn : 0 < N) :
    |correlation h N - N * coefficient h| ≤ 2 * logCost^2 * (1 + log (N+h:ℕ))^2 := by
  let M := N+h
  have hm : 0 < M := by dsimp [M]; omega
  have hl : (N:ℝ) ≤ M := by exact_mod_cast Nat.le_add_right N h
  have h₁ : |N * pairSum h M - N * coefficient h| ≤
      logCost^2 * ((log M)^2 + 2 * log M + 2) := by
    rw [abs_sub_comm,← mul_sub,abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pairSum_le _ _)))]
    refine le_trans (mul_le_mul hl
      (sub_le_iff_le_add'.mpr (coefficient_log_bound h hm))
      (sub_nonneg.mpr (pairSum_le _ _)) (by positivity)) ?_
    rw [mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
  refine le_trans (abs_sub_le _ (N*pairSum h M) _)
    ((add_le_add (finite_error h hn (le_refl M)) h₁).trans ?_)
  change _ ≤ 2 * logCost^2 * (1 + log M)^2
  linarith only [mul_nonneg (sq_nonneg logCost)
    (log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm))]

/-- For M ≥ 2 even the zero shift satisfies the positive-shift bound. -/
theorem separation_explicit {a b M : ℕ} (hm : 2 ≤ M) (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b) :
    1 / (M:ℝ)^8 ≤ |coefficient a - coefficient b| := by
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity),mul_comm]
  have hzero {h : ℕ} (hh : h ≠ 0) (hle : h ≤ M) :
      1 ≤ (M:ℝ)^8 * |coefficient 0 - coefficient h| := by
    have hpow : 8 * (h:ℝ) ≤ (M:ℝ)^8 := by
      have h7 : 8 ≤ (M:ℝ)^7 := by
        exact le_trans (by norm_num : (8:ℝ) ≤ 2^7) (by gcongr)
      rw [show 8 = 7+1 by rfl, pow_succ]
      exact mul_le_mul h7 (by exact_mod_cast hle) (by positivity) (by positivity)
    refine (by norm_num : (1:ℝ) ≤ 3).trans ((zero_separation hh).trans ?_)
    exact mul_le_mul hpow (le_abs_self _) (sub_nonneg.mpr (coefficient_mono (dvd_zero _)))
      (by positivity)
  by_cases h : a = 0
  · subst a
    exact hzero (Ne.symm hab) hb
  by_cases k : b = 0
  · subst b
    rw [abs_sub_comm]
    exact hzero h ha
  have hd : (denominator a : ℝ) * denominator b ≤ (M:ℝ)^8 := by
    rw [show 8 = 4+4 by rfl,pow_add]
    exact_mod_cast Nat.mul_le_mul
      ((denominator_le h).trans (Nat.pow_le_pow_left ha 4))
      ((denominator_le k).trans (Nat.pow_le_pow_left hb 4))
  exact (positive_separation h k hab).trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

/-- Convert separation at scale 2/R to recovery from a finite sample. -/
theorem explicit_nearest_of_separation {a b M N : ℕ} (ha : a ≤ M) {R : ℝ} (hR : 0 < R)
    (hsep : 2/R ≤ |coefficient a - coefficient b|)
    (hN : 2 * R * logCost^2 * (1 + log (N+M:ℕ))^2 < N) :
    |correlation a N / N - coefficient a| < |correlation a N / N - coefficient b| := by
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hn' : 0 < N := by exact_mod_cast hn
  have hu : |correlation a N - N * coefficient a| ≤
      2 * logCost^2 * (1 + log (N+M:ℕ))^2 := by
    apply (correlation_explicit_bound a hn').trans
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
theorem correlation_explicit_nearest {a b M N : ℕ} (hM : 2 ≤ M)
    (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b)
    (hN : 4 * (M:ℝ)^8 * logCost^2 * (1 + log (N+M:ℕ))^2 < N) :
    |correlation a N / N - coefficient a| < |correlation a N / N - coefficient b| := by
  have hm : 0 < M := by omega
  apply explicit_nearest_of_separation ha (show 0 < 2*(M:ℝ)^8 by positivity)
  · rw [show 2/(2*(M:ℝ)^8) = 1/(M:ℝ)^8 by ring]
    exact separation_explicit hM ha hb hab
  linarith only [hN]

/-- Restricting the search to prime powers replaces M⁸ by M⁴. -/
theorem correlation_explicit_nearest_power {a b M N : ℕ} (ha : IsPrimePow a) (hb : IsPrimePow b)
    (haM : a ≤ M) (hbM : b ≤ M) (hab : a ≠ b)
    (hN : 2/3 * (M:ℝ)^4 * logCost^2 * (1 + log (N+M:ℕ))^2 < N) :
    |correlation a N / N - coefficient a| < |correlation a N / N - coefficient b| := by
  have hm : 0 < M := by omega
  apply explicit_nearest_of_separation haM (show 0 < (M:ℝ)^4 / 3 by positivity)
  · rw [show (2:ℝ)/((M:ℝ)^4/3) = 6/(M:ℝ)^4 by ring]
    exact power_separation_six ha hb haM hbM hab
  linarith only [hN]

/-- The finite sums themselves are injective on the entire search range. -/
theorem correlation_explicit_injOn {M N : ℕ} (hM : 2 ≤ M)
    (hN : 4 * (M:ℝ)^8 * logCost^2 * (1 + log (N+M:ℕ))^2 < N) :
    Set.InjOn (fun h => correlation h N) (Set.Iic M) := by
  intro a ha b hb he
  by_contra hab
  have h := correlation_explicit_nearest hM ha hb hab hN
  change correlation a N = correlation b N at he
  rw [he] at h
  exact (correlation_explicit_nearest hM hb ha (Ne.symm hab) hN).not_ge h.le

/-- On prime powers, the smaller sample also distinguishes all finite sums. -/
theorem correlation_explicit_injOn_power {M N : ℕ}
    (hN : 2/3 * (M:ℝ)^4 * logCost^2 * (1 + log (N+M:ℕ))^2 < N) :
    Set.InjOn (fun h => correlation h N) {h | IsPrimePow h ∧ h ≤ M} := by
  intro a ha b hb he
  by_contra hab
  have h := correlation_explicit_nearest_power ha.1 hb.1 ha.2 hb.2 hab hN
  change correlation a N = correlation b N at he
  rw [he] at h
  exact (correlation_explicit_nearest_power hb.1 ha.1 hb.2 ha.2 (Ne.symm hab) hN).not_ge h.le

end ArithmeticDerivative.Summatory
