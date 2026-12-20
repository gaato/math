module

public import ArithmeticDerivative.Rational
public import ArithmeticDerivative.Dynamics.Divisibility
public import ArithmeticDerivative.IntegralSlope

/-!
# Denominators of rational inputs with the same derivative

An injective code uses only the prime powers whose exponents are
divisible by their own primes. The target need not be integral.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open Finset

variable {p j k u v d e n m : ℕ}

/-- An exponent survives differentiation precisely when the prime divides it. -/
theorem survives (hp : p.Prime) (hu : ¬p ∣ u) :
    p^j ∣ D (p^j*u) ↔ p ∣ j := by
  constructor
  · intro h
    by_contra hn
    have hh := prime_power_lift_of_not_dvd hp hn (dvd_mul_right _ u) h
    rw [pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at hh
    exact hu hh
  exact fun h => pow_dvd_derivative h (dvd_mul_right _ _)

/-- Clear the two quotient rules without natural subtraction. -/
theorem cross (hd : 0 < d) (he : 0 < e) (h : Dq ((n:ℚ)/d) = Dq ((m:ℚ)/e)) :
    D n*d*e^2 + m*D e*d^2 = D m*e*d^2 + n*D d*e^2 := by
  rw [Dq_div _ _ (by positivity),Dq_div _ _ (by positivity),
    Dq_natCast,Dq_natCast,Dq_natCast,Dq_natCast,div_eq_div_iff (by positivity) (by positivity),
    sub_mul,sub_mul,sub_eq_sub_iff_add_eq_add] at h
  exact_mod_cast h

theorem derivative_multiple (h : p^k ∣ e) : p^(k-1) ∣ D e := by
  cases k with
  | zero => simp
  | succ k => exact derivative_dvd h

/-- A larger denominator exponent in a common fiber is a multiple
of the prime. Only the first input needs to be reduced. -/
theorem larger_exponent (hp : p.Prime) (hd : 0 < d) (he : 0 < e)
    (hc : n.Coprime d) (h : Dq ((n:ℚ)/d) = Dq ((m:ℚ)/e))
    (hlt : e.factorization p < d.factorization p) : p ∣ d.factorization p := by
  let j := d.factorization p
  let k := e.factorization p
  change k < j at hlt
  have hd' : p^j ∣ d := Nat.ordProj_dvd d p
  have he' : p^k ∣ e := Nat.ordProj_dvd e p
  have hv₁ : p^(j+k*2) ∣ D n*d*e^2 := by
    rw [pow_add,pow_mul]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right hd' _) (pow_dvd_pow_of_dvd he' _)
  have hv₂ : p^(j+k*2) ∣ m*D e*d^2 := by
    refine dvd_trans (pow_dvd_pow p (by omega : j+k*2 ≤ (k-1)+j*2)) ?_
    rw [pow_add,pow_mul]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (derivative_multiple he') _) (pow_dvd_pow_of_dvd hd' _)
  have hv₃ : p^(j+k*2) ∣ D m*e*d^2 := by
    refine dvd_trans (pow_dvd_pow p (by omega : j+k*2 ≤ k+j*2)) ?_
    rw [pow_add,pow_mul]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right he' _) (pow_dvd_pow_of_dvd hd' _)
  have hv := (Nat.dvd_add_iff_right hv₃).mpr ((cross hd he h) ▸ dvd_add hv₁ hv₂)
  have hr : e = p^k * (e / p^k) := (Nat.mul_div_cancel' he').symm
  rw [pow_add,pow_mul,mul_comm (p^j)] at hv
  conv_rhs at hv => rw [hr,mul_pow,mul_left_comm]
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos (pow_pos hp.pos k) 2) hv
  have hcop := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp he.ne')).pow_left j).pow_right 2
  have hdv := (hc.symm.of_dvd_left hd').dvd_of_dvd_mul_left (hcop.dvd_of_dvd_mul_right hh)
  apply (survives (j := j) hp (Nat.not_dvd_ordCompl hp hd.ne')).mp
  rwa [Nat.mul_div_cancel' hd']

/-- Keep a whole prime power exactly when its exponent is a multiple
of the prime. This always gives a divisor with integral logarithmic derivative. -/
def core (d : ℕ) := ∏ p ∈ d.primeFactors.filter (fun p => p ∣ d.factorization p), p^d.factorization p

theorem core_dvd (hd : 0 < d) : core d ∣ d := by
  have h := Nat.prod_factorization_pow_eq_self hd.ne'
  rw [Finsupp.prod,Nat.support_factorization] at h
  exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p^d.factorization p) (filter_subset _ _)) (dvd_of_eq h)

theorem core_integral (d : ℕ) : core d ∣ D (core d) := by
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ d.factorization p) →
      (∏ p ∈ s, p^d.factorization p) ∣ D (∏ p ∈ s, p^d.factorization p) from
    this _ (fun _ hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hq,hj⟩ := hs p (mem_insert_self ..)
    have hh : p^d.factorization p ∣ D (p^d.factorization p) := by
      simpa using (survives hq hq.not_dvd_one).mpr hj
    rw [prod_insert hp,D_mul]
    exact dvd_add (Nat.mul_dvd_mul hh (dvd_refl _))
      (Nat.mul_dvd_mul_left _ (ih (fun q hq => hs q (mem_insert_of_mem hq))))

theorem core_le (hd : 0 < d) (he : 0 < e) (hc : n.Coprime d)
    (h : Dq ((n:ℚ)/d) = Dq ((m:ℚ)/e)) (hcore : core d ∣ core e) : d ∣ e := by
  rw [← Nat.factorization_prime_le_iff_dvd hd.ne' he.ne']
  intro p hp
  by_contra! hlt
  have hh := larger_exponent hp hd he hc h hlt
  have hd' : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,Nat.dvd_of_factorization_pos (by omega),hd.ne'⟩
  have hv : p^d.factorization p ∣ core d :=
    dvd_prod_of_mem (fun q => q^d.factorization q) (mem_filter.mpr ⟨hd',hh⟩)
  exact hlt.not_ge ((hp.pow_dvd_iff_le_factorization he.ne').mp
    (hv.trans (hcore.trans (core_dvd he))))

theorem core_injective (hd : 0 < d) (he : 0 < e) (hc : n.Coprime d) (hc' : m.Coprime e)
    (h : Dq ((n:ℚ)/d) = Dq ((m:ℚ)/e)) (hcore : core d = core e) : d = e :=
  Nat.dvd_antisymm (core_le hd he hc h (dvd_of_eq hcore))
    (core_le he hd hc' h.symm (dvd_of_eq hcore.symm))

end ArithmeticDerivative.RationalFibers
