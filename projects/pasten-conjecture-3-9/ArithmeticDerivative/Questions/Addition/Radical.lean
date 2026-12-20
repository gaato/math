module

public import ArithmeticDerivative.Dynamics.Divisibility
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Radical.NatInt

/-!
# The radical and the ordinary arithmetic Wronskian

On a primitive sum preserved by the derivative, the Wronskian carries
the factors shared by each of the three terms with its own derivative.
Keeping the gcd records one extra copy of p when p divides its exponent.
-/

@[expose] public section
namespace ArithmeticDerivative

open UniqueFactorizationMonoid

def PreservesSum (a b : ℕ) : Prop := D (a+b) = D a + D b

variable {a b n p : ℕ}

/-- Each summand of the derivative loses at most one copy of a prime. -/
theorem div_radical_dvd_D (n : ℕ) : n / radical n ∣ D n := by
  rw [Nat.div_dvd_iff_dvd_mul radical_dvd_self (Nat.radical_pos n),
    Nat.radical_eq_prod_primeFactors, D, Finset.mul_sum]
  refine Finset.dvd_sum fun p hp => ?_
  rw [mul_left_comm]
  apply dvd_mul_of_dvd_right
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] using
    Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun q => q) hp) (n / p)

/-- The full prime power survives precisely at a multiple of the prime.
For an exponent e > 0 the power with exponent e - 1 always survives. -/
theorem full_power_dvd_D_iff (hn : 0 < n) (hp : p.Prime) :
    p ^ n.factorization p ∣ D n ↔ p ∣ n.factorization p := by
  have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  refine ⟨fun he => ?_, fun he => pow_dvd_derivative he hd⟩
  by_contra hnd
  exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hn.ne').mp
    (prime_power_lift_of_not_dvd hp hnd hd he))

/-- The denominator of the logarithmic derivative is a sharpened
radical. Its complementary factor records the entire shared gcd. -/
theorem den_L_mul_gcd (hn : 0 < n) : (L n).den * n.gcd (D n) = n := by
  have he : L n = mkRat (D n) n := by
    rw [Rat.mkRat_eq_div,Int.cast_natCast,cast_D,mul_comm,mul_div_cancel_right₀ _
      (by positivity : (n:ℚ) ≠ 0)]
  rw [he,Rat.den_mkRat,Int.natAbs_natCast]
  split
  · omega
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem den_L_dvd_radical (hn : 0 < n) : (L n).den ∣ radical n := by
  have hd := Nat.dvd_gcd (Nat.div_dvd_of_dvd radical_dvd_self) (div_radical_dvd_D n)
  rw [Nat.div_dvd_iff_dvd_mul radical_dvd_self (Nat.radical_pos _)] at hd
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left (D n) hn)
  rw [den_L_mul_gcd hn]
  simpa only [mul_comm] using hd

theorem prime_dvd_den_L_iff (hn : 0 < n) (hp : p.Prime) :
    p ∣ (L n).den ↔ ¬p ∣ n.factorization p := by
  have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  constructor
  · intro h he
    have hg := Nat.dvd_gcd hd ((full_power_dvd_D_iff hn hp).mpr he)
    have hx : p^(n.factorization p+1) ∣ n := by
      rw [pow_succ']
      apply dvd_trans _ (dvd_of_eq (den_L_mul_gcd hn))
      exact Nat.mul_dvd_mul h hg
    exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hn.ne').mp hx)
  intro he
  by_contra h
  have hl := Nat.Coprime.pow_left (n.factorization p) (hp.coprime_iff_not_dvd.mpr h)
  have hg := hl.dvd_of_dvd_mul_left (n := n.gcd (D n)) (by rw [den_L_mul_gcd hn]; exact hd)
  exact he ((full_power_dvd_D_iff hn hp).mp (hg.trans (Nat.gcd_dvd_right ..)))

theorem den_L_eq_prod (hn : 0 < n) :
    (L n).den = ∏ p ∈ n.primeFactors with ¬p ∣ n.factorization p, p := by
  have hsf := squarefree_radical.squarefree_of_dvd (den_L_dvd_radical hn)
  refine (Nat.prod_primeFactors_of_squarefree hsf).symm.trans ?_
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Finset.mem_filter,Nat.mem_primeFactors,Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    exact ⟨⟨hp,hd.trans ((den_L_dvd_radical hn).trans radical_dvd_self),hn.ne'⟩,
      (prime_dvd_den_L_iff hn hp).mp hd⟩
  rintro ⟨⟨hp,_,_⟩,he⟩
  exact ⟨hp,(prime_dvd_den_L_iff hn hp).mpr he,(L n).den_ne_zero⟩

theorem gcd_D_mul (h : a.Coprime b) :
    (a*b).gcd (D (a*b)) = a.gcd (D a) * b.gcd (D b) := by
  rw [Nat.gcd_comm, h.gcd_mul, Nat.gcd_comm _ a, Nat.gcd_comm _ b, D_mul,
    Nat.gcd_add_mul_left_right, Nat.gcd_mul_right_add_right,
    h.symm.gcd_mul_right_cancel_right, h.gcd_mul_left_cancel_right]

/-- Pasten's arithmetic Wronskian for the ordinary prime values. -/
def wronskian (a b : ℕ) : ℤ := (a : ℤ) * D b - b * D a

theorem gcd_dvd_wronskian (a b : ℕ) : a.gcd (D a) ∣ (wronskian a b).natAbs := by
  rw [← Int.natCast_dvd, wronskian]
  exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)) _)

theorem gcd_mul_dvd_wronskian (hab : a.Coprime b) :
    (a*b).gcd (D (a*b)) ∣ (wronskian a b).natAbs := by
  rw [gcd_D_mul hab]
  refine (hab.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).mul_dvd_of_dvd_of_dvd
    (gcd_dvd_wronskian a b) ?_
  rw [show wronskian a b = -wronskian b a by unfold wronskian; ring, Int.natAbs_neg]
  exact gcd_dvd_wronskian b a

theorem PreservesSum.gcd_dvd_wronskian (h : PreservesSum a b) (hab : a.Coprime b) :
    (a*b*(a+b)).gcd (D (a*b*(a+b))) ∣ (wronskian a b).natAbs := by
  have hac : a.Coprime (a+b) := by simpa using hab
  have hbc : b.Coprime (a+b) := by simpa using hab.symm
  have hc := hac.mul_left hbc
  rw [gcd_D_mul hc]
  refine (hc.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).mul_dvd_of_dvd_of_dvd
    (gcd_mul_dvd_wronskian hab) ?_
  have he : wronskian a b = wronskian (a+b) b := by
    unfold wronskian
    rw [show D (a+b) = D a + D b from h]
    push_cast
    ring
  rw [he]
  exact ArithmeticDerivative.gcd_dvd_wronskian (a+b) b

/-- The zero Wronskian case has a common integral logarithmic derivative. -/
theorem PreservesSum.wronskian_eq_zero_iff (h : PreservesSum a b) (ha : 0 < a)
    (hab : a.Coprime b) :
    wronskian a b = 0 ↔ ∃ k : ℕ, D a = a*k ∧ D b = b*k ∧ D (a+b) = (a+b)*k := by
  rw [wronskian, sub_eq_zero]
  constructor
  · intro he
    have eq : a * D b = b * D a := by exact_mod_cast he
    obtain ⟨k,hk⟩ := hab.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right a (D b) : a ∣ b * D a)
    rw [hk, mul_left_comm b] at eq
    have hb := Nat.eq_of_mul_eq_mul_left ha eq
    exact ⟨k, hk, hb, by rw [show D (a+b) = D a + D b from h, hk, hb, add_mul]⟩
  · rintro ⟨k, hk, hl, _⟩
    rw [hk, hl]
    push_cast
    ring

/-- The coefficient is attained on powers of two. -/
theorem derivative_log_two (n : ℕ) :
    2 * Real.log 2 * D n ≤ (n:ℝ) * Real.log n := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    have hl : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [D_prime hp,Nat.cast_one,mul_one]
    exact mul_le_mul hl (Real.log_le_log (by norm_num) hl)
      (Real.log_nonneg (by norm_num)) (by positivity)
  | mul a b ha hb =>
    by_cases ha' : a = 0
    · simp [ha']
    by_cases hb' : b = 0
    · simp [hb']
    rw [D_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) a)]

theorem one_le_two_log_two : 1 ≤ 2 * Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The abc estimate on the locus where the ordinary derivative works.
The nonvanishing hypothesis is needed to bound a divisor by its multiple. -/
theorem PreservesSum.den_abc (h : PreservesSum a b) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hw : wronskian a b ≠ 0) :
    2 * Real.log 2 * (a+b : ℝ) ≤ (↑(L (a*b*(a+b))).den : ℝ) * Real.log (a+b : ℝ) := by
  let K := 2 * Real.log 2
  have hk : 0 < K := zero_lt_one.trans_le one_le_two_log_two
  have bound (x : ℕ) (hx : 0 < x) (hle : x ≤ a+b) :
      K * D x ≤ x * Real.log (a+b : ℝ) := by
    have hp : (0 : ℝ) < x := by positivity
    have hlog := Real.log_le_log hp (show (x : ℝ) ≤ a+b by exact_mod_cast hle)
    exact (derivative_log_two x).trans (mul_le_mul_of_nonneg_left hlog hp.le)
  have hu : K * (wronskian a b).natAbs ≤ (a:ℝ)*b * Real.log (a+b : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, wronskian]
    push_cast
    rw [← abs_of_pos hk,← abs_mul]
    apply abs_le.mpr
    constructor
    · have hi := mul_le_mul_of_nonneg_left (bound a ha (by omega)) (Nat.cast_nonneg (α := ℝ) b)
      linarith only [hi, show (0:ℝ) ≤ K*a*D b by positivity]
    · have hi := mul_le_mul_of_nonneg_left (bound b hb (by omega)) (Nat.cast_nonneg (α := ℝ) a)
      linarith only [hi, show (0:ℝ) ≤ K*b*D a by positivity]
  let N := a*b*(a+b)
  have hn : 0 < N := by unfold N; positivity
  have hd : N ∣ (L N).den * (wronskian a b).natAbs :=
    dvd_trans (dvd_of_eq (den_L_mul_gcd hn).symm)
      (Nat.mul_dvd_mul_left _ (h.gcd_dvd_wronskian hab))
  have hl := Nat.le_of_dvd (Nat.mul_pos (L N).den_pos (Int.natAbs_pos.mpr hw)) hd
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (a:ℝ)*b)
  have hl' : (a:ℝ)*b*(a+b) ≤ (L N).den * ((wronskian a b).natAbs : ℝ) :=
    by exact_mod_cast hl
  change (a:ℝ)*b*(K*(a+b)) ≤ (a:ℝ)*b*((L N).den * Real.log (a+b : ℝ))
  linarith only [mul_le_mul_of_nonneg_left hl' hk.le,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (L N).den)]

theorem PreservesSum.abc (h : PreservesSum a b) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hw : wronskian a b ≠ 0) :
    (a+b : ℝ) ≤ (↑(radical (a*b*(a+b))) : ℝ) * Real.log (a+b : ℝ) := by
  have hle := Nat.le_of_dvd (Nat.radical_pos _) (den_L_dvd_radical
    (by positivity : 0 < a*b*(a+b)))
  refine le_trans (le_mul_of_one_le_left (by positivity) one_le_two_log_two) ?_
  exact (h.den_abc ha hb hab hw).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hle) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+b by omega))))

end ArithmeticDerivative
