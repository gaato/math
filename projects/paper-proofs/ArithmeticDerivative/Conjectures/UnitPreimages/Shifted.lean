module

public import ArithmeticDerivative.Conjectures.UnitPreimages.Basic
import ArithmeticDerivative.PrimeFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing prime factors from a numerator

The coefficient h records a deficit. Natural subtraction in the recursive
step requires h*q ≥ A. For the last two primes we instead work over ℤ so
that both signs of the divisor pair are retained.
-/

@[expose] public section
namespace ArithmeticDerivative.UnitPreimages

variable {A h B m n q r : ℕ}

/-- The equation after removing a prefix A with D(A) + h = k*A. -/
def ShiftedDerivativeEquation (A h B m : ℕ) : Prop :=
  A * D m = h * m + B

theorem shifted_iff {k : ℕ} (ha : D A + h = k * A) :
    D (A*m) = B + (A*m)*k ↔ ShiftedDerivativeEquation A h B m := by
  rw [D_mul, ShiftedDerivativeEquation]
  constructor <;> intro he <;> nlinarith only [he, congrArg (· * m) ha]

namespace ShiftedDerivativeEquation

theorem step (hq : q.Prime) (hle : A ≤ h * q) :
    ShiftedDerivativeEquation A h B (q * n) ↔
      ShiftedDerivativeEquation (A*q) (h*q-A) B n := by
  rw [ShiftedDerivativeEquation, D_prime_mul hq, ShiftedDerivativeEquation]
  have he := congrArg (· * n) (Nat.sub_add_cancel hle)
  constructor <;> intro hh <;> nlinarith only [he, hh]

theorem last (hq : q.Prime) :
    ShiftedDerivativeEquation A h B q ↔ A = h*q + B := by
  rw [ShiftedDerivativeEquation, (D_eq_one_iff q).mpr hq, mul_one]

/-- The exact divisor test. The reverse direction requires h ≠ 0. -/
theorem pair_iff (hh : h ≠ 0) (hq : q.Prime) (hr : r.Prime) :
    ShiftedDerivativeEquation A h B (q*r) ↔
      ((h : ℤ)*q-A)*(h*r-A) = (A:ℤ)^2 - h*B := by
  rw [ShiftedDerivativeEquation, D_prime_mul hq, (D_eq_one_iff r).mpr hr, mul_one]
  have hn : (h : ℤ) ≠ 0 := by exact_mod_cast hh
  rw [← Nat.cast_inj (R := ℤ)]
  push_cast
  rw [← mul_right_inj' hn]
  constructor <;> intro he <;> linarith only [he]

variable (e : ShiftedDerivativeEquation A h B m)
include e

theorem gt_one (hb : 0 < B) : 1 < m := by
  have h0 : D m ≠ 0 := by
    intro he
    rw [ShiftedDerivativeEquation, he, mul_zero] at e
    omega
  rw [Ne, D_eq_zero_iff] at h0
  omega

/-- A strict upper bound for the smallest remaining prime, with multiplicity. -/
theorem upper (hb : 0 < B) :
    h * m.minFac < m.primeFactorsList.length * A := by
  have hm := e.gt_one hb
  have hp := Nat.minFac_prime hm.ne'
  have hle := min_prime_bound (n := m) (a := m.minFac) (by omega)
    (fun p hpp hd => Nat.minFac_le_of_dvd hpp.two_le hd)
  have hlt : h*m < A * D m := by rw [e]; omega
  apply Nat.lt_of_mul_lt_mul_right (a := m)
  nlinarith only [Nat.mul_lt_mul_of_pos_left hlt hp.pos, Nat.mul_le_mul_left A hle]

omit e in
/-- Strict lower bound at any nonterminal step. It suffices that A*q > B. -/
theorem lower (hq : q.Prime) (hn : 1 < n) (hb : B < A*q)
    (he : ShiftedDerivativeEquation A h B (q*n)) : A < h*q := by
  rw [ShiftedDerivativeEquation, D_prime_mul hq] at he
  by_contra! hle
  nlinarith only [Nat.mul_le_mul_right n hle, he, hb,
    Nat.mul_le_mul_left (A*q) (show 1 ≤ D n from D_pos hn)]

end ShiftedDerivativeEquation
end ArithmeticDerivative.UnitPreimages
