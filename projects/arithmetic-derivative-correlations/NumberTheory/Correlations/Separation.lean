module

public import NumberTheory.Correlations.Identification

/-!
# Quantitative recovery of a bounded shift

The irrational part, if any, is common to all positive shifts. At a prime
power p^e one factor of p - 1 cancels in the increment from exponent zero.
The resulting denominator is at most (p^e)^4. Zero is treated separately
using the first missing power of two.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset

def localDen (p e : ℕ) := (p-1) * p^(e+2)

private theorem local_integral {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ n : ℕ, (localDen p e : ℝ) * (remaining p 0 - remaining p e) = n := by
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨n,hn⟩ := ih
    have he : localDen p (e+1) = p * localDen p e := by
      unfold localDen
      rw [show e+1+2 = e+2+1 by omega,pow_succ]
      ring
    have hg : (localDen p (e+1) : ℝ) * gain p (e+1) = (p:ℝ)+1 := by
      have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      have := sub_pos.mpr h
      unfold localDen gain
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
      field_simp
    refine ⟨p*n+(p+1),?_⟩
    rw [show remaining p 0 - remaining p (e+1) =
      remaining p 0 - remaining p e + gain p (e+1) by rw [← remaining_step hp]; ring,
      mul_add,hg,he,Nat.cast_mul,mul_assoc,hn]
    push_cast
    rfl

/-- An explicit denominator for the difference from shift one. -/
def denominator (h : ℕ) := ∏ p ∈ h.primeFactors, localDen p (h.factorization p)

theorem denominator_pos (h : ℕ) : 0 < denominator h := by
  apply Finset.prod_pos
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  exact Nat.mul_pos (Nat.sub_pos_of_lt hp'.one_lt) (pow_pos hp'.pos _)

theorem denominator_le {h : ℕ} (hh : h ≠ 0) : denominator h ≤ h^4 := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hh,← prod_pow]
  apply prod_le_prod
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have he : 0 < h.factorization p := by
    rw [Nat.pos_iff_ne_zero,← Finsupp.mem_support_iff,Nat.support_factorization]
    exact hp
  unfold localDen
  refine (Nat.mul_le_mul_right _ (Nat.sub_le p 1)).trans ?_
  rw [← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right hp'.pos (by omega)

theorem denominator_integral {h : ℕ} (hh : h ≠ 0) :
    ∃ n : ℕ, (denominator h : ℝ) * (coefficient h - coefficient 1) = n := by
  rw [coefficient_formula hh (Finset.Subset.refl _),mul_sum]
  have aux (p) (hp : p ∈ h.primeFactors) :
      ∃ n : ℕ, (denominator h : ℝ) * (remaining p 0 - remaining p (h.factorization p)) = n := by
    obtain ⟨n,hn⟩ := local_integral (Nat.mem_primeFactors.mp hp).1 (h.factorization p)
    obtain ⟨k,hk⟩ : localDen p (h.factorization p) ∣ denominator h :=
      dvd_prod_of_mem (fun q => localDen q (h.factorization q)) hp
    exact ⟨k*n,by rw [hk,mul_comm _ k,Nat.cast_mul,mul_assoc,hn,Nat.cast_mul]⟩
  choose! n hn using aux
  exact ⟨∑ p ∈ h.primeFactors, n p,by rw [Nat.cast_sum]; exact sum_congr rfl hn⟩

/-- The product bound can be much sharper than a bound in terms of the
largest shift, especially for powers of a fixed prime. -/
theorem positive_separation {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    1 ≤ (denominator a : ℝ) * denominator b * |coefficient a - coefficient b| := by
  obtain ⟨m,hm⟩ := denominator_integral ha
  obtain ⟨n,hn⟩ := denominator_integral hb
  have he : (denominator a : ℝ) * denominator b * (coefficient a - coefficient b) =
      ((denominator b * (m:ℤ) - denominator a * (n:ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [← hm,← hn]
    ring
  have hpos : 0 < (denominator a : ℝ) * denominator b :=
    mul_pos (by exact_mod_cast denominator_pos a) (by exact_mod_cast denominator_pos b)
  have hz : (denominator b : ℤ) * m - denominator a * n ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact (mul_ne_zero hpos.ne' (sub_ne_zero.mpr (coefficient_injective.ne hab))) he
  rw [← abs_of_pos hpos,← abs_mul,he]
  exact_mod_cast Int.one_le_abs hz

theorem zero_separation {h : ℕ} (hh : h ≠ 0) :
    3 ≤ 8 * (h:ℝ) * (coefficient 0 - coefficient h) := by
  have hu := sub_le_sub_right (coefficient_mono (dvd_zero (2*h))) (coefficient h)
  rw [prime_increment Nat.prime_two hh] at hu
  have hd : 0 < (h:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  have hdv : (2:ℝ)^h.factorization 2 ≤ h := by exact_mod_cast Nat.ordProj_le 2 hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdv
    (by norm_num : (0:ℝ) ≤ 8)) (gain_pos Nat.prime_two _).le)
  unfold gain
  rw [pow_add _ (h.factorization 2 + 1),pow_succ]
  norm_num
  field_simp
  linarith

/-- Distinct shifts up to M, including zero, have an explicit separation. -/
theorem coefficient_separation {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b) :
    3 / (8 * (M:ℝ)^8) ≤ |coefficient a - coefficient b| := by
  have hm : 0 < M := by omega
  rw [div_le_iff₀ (by positivity),mul_comm]
  have hzero {h : ℕ} (hh : h ≠ 0) (hle : h ≤ M) :
      3 ≤ 8 * (M:ℝ)^8 * |coefficient 0 - coefficient h| := by
    apply (zero_separation hh).trans
    exact mul_le_mul (by gcongr; exact_mod_cast (hle.trans (Nat.le_pow (by decide : 0 < 8))))
      (le_abs_self _) (sub_nonneg.mpr (coefficient_mono (dvd_zero _))) (by positivity)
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
  have h₁ := (positive_separation h k hab).trans (mul_le_mul_of_nonneg_right hd
    (abs_nonneg _))
  linarith

/-- A measurement within half the guaranteed separation picks out the
true shift as the unique closest coefficient in the search range. -/
theorem coefficient_nearest {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b)
    {x : ℝ} (hx : |x - coefficient a| < 3 / (16 * (M:ℝ)^8)) :
    |x - coefficient a| < |x - coefficient b| := by
  have hl := (coefficient_separation ha hb hab).trans
    (abs_sub_le (coefficient a) x (coefficient b))
  rw [abs_sub_comm _ x] at hl
  have he : 3 / (8 * (M:ℝ)^8) = 2 * (3 / (16 * (M:ℝ)^8)) := by ring
  rw [he] at hl
  linarith

end NumberTheory.Correlations
