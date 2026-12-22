module

public import ArithmeticDerivative.Rational
import Mathlib.Tactic.NormNum.Prime

/-!
# Two refuted conjectures

The witness is from <https://math.stackexchange.com/q/5151793>.
These proofs use the product and quotient laws from this library.
-/

@[expose] public section
namespace ArithmeticDerivative

/-- Ufnarovski and Åhlander, Conjecture 12. -/
def RationalPrimeClaim : Prop :=
  ∀ x : ℚ, 0 < x → Dq x = 1 → ∃ p : ℕ, p.Prime ∧ x = p

/-- Ufnarovski and Åhlander, Conjecture 13. -/
def PrimePowerClaim : Prop :=
  ∀ p n : ℕ, p.Prime → 0 < n → D n = n + p ^ p →
    ∃ q : ℕ, q.Prime ∧ n = q * p ^ p

theorem witness_numerator : D 1945086 = 1948211 := by
  rw [show 1945086 = 2 * (3 * (11 * (13 * 2267))) by norm_num,
    D_prime_mul Nat.prime_two, D_prime_mul Nat.prime_three,
    D_prime_mul (by norm_num : Nat.Prime 11), D_prime_mul (by norm_num : Nat.Prime 13),
    D_prime (by norm_num : Nat.Prime 2267)]

theorem witness_denominator : D 3125 = 3125 := by
  rw [show 3125 = 5 ^ 5 by norm_num, D_pow, D_prime (by norm_num : Nat.Prime 5)]
  norm_num

theorem rational_witness : Dq (1945086 / 3125) = 1 := by
  have h := Dq_div (↑(1945086 : ℕ)) (↑(3125 : ℕ)) (by norm_num)
  rw [Dq_natCast, Dq_natCast, witness_numerator, witness_denominator] at h
  norm_num at h
  exact h

theorem not_rationalPrimeClaim : ¬ RationalPrimeClaim := by
  intro h
  obtain ⟨p, _, hp⟩ := h _ (by norm_num : (0 : ℚ) < 1945086 / 3125) rational_witness
  have lo : 622 < p := by
    have : (622 : ℚ) < p := by rw [← hp]; norm_num
    exact_mod_cast this
  have hi : p < 623 := by
    have : (p : ℚ) < 623 := by rw [← hp]; norm_num
    exact_mod_cast this
  omega

theorem not_primePowerClaim : ¬ PrimePowerClaim := by
  intro h
  obtain ⟨q, _, hq⟩ := h 5 1945086 (by decide) (by norm_num)
    (by rw [witness_numerator]; norm_num)
  norm_num at hq
  omega

end ArithmeticDerivative
