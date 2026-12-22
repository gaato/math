module

public import ArithmeticDerivative.Pasten.Basic
public import ArithmeticDerivative.Questions.Addition.Radical

/-!
# Lower bounds for integer prime weights

Pasten, *Arithmetic derivatives through geometry of numbers*, Theorem 3.3,
uses the radical of N = ab(a+b). For any integer weights we can use the
denominator of D(N)/N instead. The ordinary derivative D also bounds
the size of the weighted Wronskian without logarithms.
-/

@[expose] public section
namespace ArithmeticDerivative.Pasten
open Finset Generalized Real UniqueFactorizationMonoid

variable {a b n B : ℕ} {f : ℕ → ℤ}

/-- The common factor for the ordinary derivative divides every weighted
derivative. At p it retains the full prime power if p divides its exponent. -/
theorem gcd_dvd_deriv (n : ℕ) (f : ℕ → ℤ) :
    (↑(n.gcd (D n)) : ℤ) ∣ deriv f n := by
  unfold deriv
  apply Finset.dvd_sum
  intro p hp
  apply dvd_mul_of_dvd_left
  rw [coeff,Int.natCast_dvd_natCast]
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : p ∣ n.factorization p
  · apply (Nat.gcd_dvd_left n (D n)).trans
    simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_right h (n / p)
  apply dvd_mul_of_dvd_right
  apply Nat.dvd_div_of_mul_dvd
  exact (Nat.mul_dvd_mul_right ((prime_dvd_den_L_iff (Nat.pos_of_ne_zero hn) hp).mpr h) _).trans
    (dvd_of_eq (den_L_mul_gcd (Nat.pos_of_ne_zero hn)))

private theorem gcd_dvd_W (a b : ℕ) (f : ℕ → ℤ) : a.gcd (D a) ∣ (W a b f).natAbs := by
  rw [← Int.natCast_dvd,W]
  exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_right (gcd_dvd_deriv a f) _)

/-- Coprimality lets us multiply the three local factors of the Wronskian. -/
theorem AdditiveAt.gcd_dvd_W (h : AdditiveAt a b f) (hab : a.Coprime b) :
    (a*b*(a+b)).gcd (D (a*b*(a+b))) ∣ (W a b f).natAbs := by
  have hac : a.Coprime (a+b) := by simpa using hab
  have hbc : b.Coprime (a+b) := by simpa using hab.symm
  have hc := hac.mul_left hbc
  rw [gcd_D_mul hc]
  refine (hc.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).mul_dvd_of_dvd_of_dvd ?_ ?_
  · rw [gcd_D_mul hab]
    refine (hab.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).mul_dvd_of_dvd_of_dvd
      (Pasten.gcd_dvd_W a b f) ?_
    rw [show W a b f = -W b a f by unfold W; ring,Int.natAbs_neg]
    exact Pasten.gcd_dvd_W b a f
  · have he : W a b f = W (a+b) b f := by
      unfold AdditiveAt at h
      rw [W,W,← h,Nat.cast_add]
      ring
    rw [he]
    exact Pasten.gcd_dvd_W (a+b) b f

theorem deriv_le (hf : ∀ p, (f p).natAbs ≤ B) (n : ℕ) :
    (deriv f n).natAbs ≤ D n * B := by
  rw [deriv,D,Finset.sum_mul]
  apply (Int.natAbs_sum_le ..).trans
  apply sum_le_sum
  intro p _
  rw [Int.natAbs_mul,coeff,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (hf p)

theorem W_le (hf : ∀ p, (f p).natAbs ≤ B) (a b : ℕ) :
    (W a b f).natAbs ≤ D (a*b) * B := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (deriv_le hf b))
    (Nat.mul_le_mul_left _ (deriv_le hf a))).trans ?_
  rw [D_mul]
  exact le_of_eq (by ring)

/-- An integral lower bound on the norm. The derivative and the
denominator in this formula are both ordinary, independent of f. -/
theorem Small.den_bound (h : Small a b B) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    a*b*(a+b) ≤ (L (a*b*(a+b))).den * (D (a*b) * B) := by
  obtain ⟨f,hf,had,hw⟩ := h
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hw) (had.gcd_dvd_W hab)
  exact (den_L_mul_gcd (by positivity : 0 < a*b*(a+b))).symm.le.trans
    (Nat.mul_le_mul_left _ (hle.trans (W_le hf a b)))

/-- Keep log(ab) and the exact denominator before passing to the radical. -/
theorem Small.den_log_bound (h : Small a b B) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    2 * log 2 * ↑(a+b : ℕ) ≤ ((L (a*b*(a+b))).den:ℝ) * B * log ↑(a*b : ℕ) := by
  have hpos : (0:ℝ) < ↑(a*b : ℕ) := by positivity
  have hu := (Nat.cast_le (α := ℝ)).mpr (h.den_bound ha hb hab)
  rw [Nat.cast_mul (a*b),Nat.cast_mul (L _).den,Nat.cast_mul (D _)] at hu
  apply le_of_mul_le_mul_left _ hpos
  have hlog := derivative_log_two (a*b)
  have hk := zero_le_one.trans one_le_two_log_two
  linarith only [mul_le_mul_of_nonneg_left hu hk, mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ ((L (a*b*(a+b))).den:ℝ) * B by positivity)]

/-- Pasten's Theorem 3.3 in a form without division. -/
theorem Small.radical_bound (h : Small a b B) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    log 2 * ↑(a+b : ℕ) ≤ (↑(radical (a*b*(a+b)) : ℕ):ℝ) * B * log ↑(a+b : ℕ) := by
  have hden := Nat.le_of_dvd (Nat.radical_pos _) (den_L_dvd_radical
    (by positivity : 0 < a*b*(a+b)))
  have hl : log ↑(a*b : ℕ) ≤ 2 * log ↑(a+b : ℕ) := by
    have hle : a*b ≤ (a+b)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hu := log_le_log (by positivity : (0:ℝ) < ↑(a*b : ℕ)) (Nat.cast_le.mpr hle)
    rwa [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hu
  have hle := mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hden)
    (Nat.cast_nonneg (α := ℝ) B)) hl (log_natCast_nonneg _) (by positivity)
  linarith only [h.den_log_bound ha hb hab,hle]

end ArithmeticDerivative.Pasten
