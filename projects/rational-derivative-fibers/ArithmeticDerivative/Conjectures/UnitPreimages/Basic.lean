module

public import ArithmeticDerivative.Rational
public import ArithmeticDerivative.Dynamics.Size
import ArithmeticDerivative.IntegralSlope

/-!
# Positive nonintegral rationals with derivative one

For a reduced fraction n/d the quotient rule forces d to divide D(d).
The resulting integer k is the number of prime self-powers in d.
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory

/-- The infinitude question that remains after the refutation of Conjecture 12. -/
def InfinitelyManyNonIntegralUnitPreimages : Prop :=
  Set.Infinite {x : ℚ | 0 < x ∧ Dq x = 1 ∧ ¬ ∃ n : ℕ, x = (n : ℚ)}

namespace UnitPreimages

variable {x : ℚ} {n d k : ℕ}

/-- Inversion carries the equation at one to the negative square equation. -/
theorem unitPreimage_iff (hx : x ≠ 0) :
    Dq x = 1 ↔ Dq (1 / x) = -(1 / x)^2 := by
  rw [Dq_div _ _ hx, Dq_one, zero_mul, one_mul, zero_sub, div_pow, one_pow,
    neg_div, neg_inj, div_left_inj₀ (pow_ne_zero _ hx)]

theorem repr (hx : 0 < x) : (x.num.natAbs : ℚ) / x.den = x := by
  have h := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx.le)
  rw [← Int.cast_natCast, h, x.num_div_den]

theorem not_integral_iff (hx : 0 < x) :
    (¬ ∃ n : ℕ, x = (n : ℚ)) ↔ 1 < x.den := by
  constructor
  · intro h
    have := x.den_nz
    by_contra! he
    refine h ⟨x.num.natAbs, ?_⟩
    simpa [show x.den = 1 by omega] using (repr hx).symm
  · rintro h ⟨n, rfl⟩
    simp at h

/-- Clearing denominators is valid even before reduction. -/
theorem clear_iff (hd : 0 < d) (t : ℕ) :
    Dq ((n : ℚ) / d) = t ↔ D n * d = t * d^2 + n * D d := by
  have h : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Dq_div _ _ h, Dq_natCast, Dq_natCast, div_eq_iff (pow_ne_zero _ h), sub_eq_iff_eq_add]
  norm_cast

/-- The product rule separates an integral shift from the common slope.
This also applies to a fractional target whenever its denominator divides d. -/
theorem slope_iff (hd : 0 < d) (hc : n.Coprime d) (z : ℕ) :
    D n * d = z * d + n * D d ↔ ∃ k : ℕ, D d = d*k ∧ D n = z + n*k := by
  constructor
  · intro he
    have hs : d ∣ z * d + n * D d := by rw [← he]; exact dvd_mul_left _ _
    have hb : d ∣ n * D d := (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr hs
    obtain ⟨k, hk⟩ := hc.symm.dvd_of_dvd_mul_left hb
    refine ⟨k, hk, Nat.eq_of_mul_eq_mul_right hd ?_⟩
    rw [he, hk]; ring
  · rintro ⟨k, hk, he⟩
    rw [he, hk]; ring

/-- The same reduction works for every natural target t, including zero. -/
theorem reduced_iff (hd : 0 < d) (hc : n.Coprime d) (t : ℕ) :
    Dq ((n : ℚ) / d) = t ↔ ∃ k : ℕ, D d = d*k ∧ D n = t*d + n*k := by
  rw [clear_iff hd, sq, ← mul_assoc, slope_iff hd hc]

/-- The integer equations for a reduced positive noninteger. -/
structure Solution (n d k : ℕ) : Prop where
  hn : 0 < n
  hd : 1 < d
  coprime : n.Coprime d
  den : D d = d*k
  num : D n = d + n*k

theorem solution_iff (hn : 0 < n) (hd : 1 < d) (hc : n.Coprime d) :
    Dq ((n : ℚ) / d) = 1 ↔ ∃ k, Solution n d k := by
  have h := reduced_iff (show 0 < d by omega) hc 1
  rw [Nat.cast_one, one_mul] at h
  rw [h]
  exact ⟨fun ⟨k, h₁, h₂⟩ => ⟨k, hn, hd, hc, h₁, h₂⟩, fun ⟨k, w⟩ => ⟨k, w.den, w.num⟩⟩

theorem rational_iff (hx : 0 < x) :
    Dq x = 1 ∧ (¬ ∃ n : ℕ, x = (n : ℚ)) ↔ ∃ k, Solution x.num.natAbs x.den k := by
  have hn : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'
  rw [not_integral_iff hx]
  constructor
  · rintro ⟨he, hd⟩
    exact (solution_iff hn hd x.reduced).mp (by rw [repr hx, he])
  · rintro ⟨k, w⟩
    have he := (solution_iff hn w.hd x.reduced).mpr ⟨k, w⟩
    exact ⟨by rwa [repr hx] at he, w.hd⟩

/-- Products are taken with repetitions. -/
def SelfPowers (d k : ℕ) : Prop :=
  ∃ ps : List ℕ, ps.length = k ∧ (∀ p ∈ ps, p.Prime) ∧ d = (ps.map fun p => p^p).prod

theorem selfPowers_iff : SelfPowers d k ↔ 0 < d ∧ D d = d*k :=
  IntegralSlope.product_iff.symm

theorem SelfPowers.exponent (h : SelfPowers d k) {p : ℕ} (hp : p.Prime) :
    p ∣ d.factorization p := by
  obtain ⟨ps, rfl, hps, rfl⟩ := h
  induction ps with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hq, hqs⟩ := List.forall_mem_cons.mp hps
    have hn : 0 < (qs.map fun p => p^p).prod :=
      ((selfPowers_iff (k := qs.length)).mp ⟨qs, rfl, hqs, rfl⟩).1
    rw [List.map_cons, List.prod_cons, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hn.ne',
      add_apply]
    apply dvd_add _ (ih hqs)
    by_cases he : q = p
    · subst q
      rw [Nat.factorization_pow_self hp]
    · rw [Nat.factorization_eq_zero_of_not_dvd (by
        intro h
        exact he (((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one).symm)]
      exact dvd_zero _

/-- A squarefree affine input translates to a sum of distinct prime reciprocals. -/
theorem affine_sum {z : ℕ} (hn : 0 < n) (hs : Squarefree n) (he : D n = z + n*k) :
    S n.primeFactors = (k : ℚ) + (z : ℚ) / n := by
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← L_squarefree hs]
  apply mul_left_cancel₀ h
  rw [← cast_D, he, Nat.cast_add, Nat.cast_mul, mul_add, mul_div_cancel₀ _ h, add_comm]

namespace Solution

variable (w : Solution n d k)
include w

theorem positive : 0 < k := by
  have h := D_pos w.hd
  rw [w.den] at h
  exact Nat.pos_of_mul_pos_left h

theorem denominator_structure : SelfPowers d k :=
  selfPowers_iff.mpr ⟨Nat.zero_lt_of_lt w.hd, w.den⟩

theorem numerator_squarefree : Squarefree n := by
  rw [← coprime_D_iff_squarefree, w.num, Nat.coprime_add_mul_left_right]
  exact w.coprime

theorem reciprocal_sum :
    S n.primeFactors = (k : ℚ) + (d : ℚ) / n :=
  affine_sum w.hn w.numerator_squarefree w.num

theorem slope_lt : (k : ℚ) < S n.primeFactors := by
  rw [w.reciprocal_sum]
  have := w.hn
  have := w.hd
  exact lt_add_of_pos_right _ (by positivity)

theorem self_iff : k = 1 ↔ ∃ p : ℕ, p.Prime ∧ d = p^p := by
  rw [← fixed_iff (show d ≠ 0 by have := w.hd; omega), w.den]
  exact ⟨fun h => by rw [h, mul_one], fun h =>
    (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt w.hd) (h.trans (mul_one d).symm))⟩

end Solution
end UnitPreimages
end ArithmeticDerivative
