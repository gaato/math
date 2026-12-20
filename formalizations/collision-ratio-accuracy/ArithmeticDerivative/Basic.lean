module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Rat.Cast.Order

/-!
# The arithmetic derivative on the natural numbers

The executable expression counts a factor once for each occurrence of a prime.
Its rational logarithmic derivative is a convenient bridge to the product rule.
At zero we set both functions to zero. The logarithmic law requires nonzero inputs.
-/

@[expose] public section

namespace ArithmeticDerivative

/-- A prime contributes `n / p` for each of its occurrences in `n`. -/
def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Logarithmic derivative on naturals, with a zero convention at zero. -/
def L (n : ℕ) : ℚ := n.factorization.sum fun p e => (e : ℚ) / p

@[simp] theorem D_zero : D 0 = 0 := by simp [D]
@[simp] theorem D_one : D 1 = 0 := by simp [D]
@[simp] theorem L_zero : L 0 = 0 := by simp [L]
@[simp] theorem L_one : L 1 = 0 := by simp [L]

theorem L_prime {p : ℕ} (hp : p.Prime) : L p = 1 / (p : ℚ) := by
  simp [L, hp.factorization]

theorem L_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    L (a * b) = L a + L b := by
  unfold L
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun p => by simp)
    (fun p i j => by simp [add_div])

theorem cast_D (n : ℕ) : (D n : ℚ) = n * L n := by
  unfold D L Finsupp.sum
  rw [Nat.support_factorization, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have eq : (↑(n / p) : ℚ) * p = n := by exact_mod_cast Nat.div_mul_cancel hd
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
  rw [Nat.cast_mul]
  field_simp
  rw [mul_assoc, eq]

theorem D_prime {p : ℕ} (hp : p.Prime) : D p = 1 := by
  simp [D, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

theorem D_mul (a b : ℕ) : D (a * b) = D a * b + a * D b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [cast_D, cast_D, cast_D, L_mul ha hb, Nat.cast_mul]
  ring

/-- Normalization at the primes and the product rule uniquely specify `D`,
including at 0 and 1. -/
theorem unique (f : ℕ → ℕ) (prime : ∀ p : ℕ, p.Prime → f p = 1)
    (mul : ∀ a b, f (a * b) = f a * b + a * f b) : f = D := by
  funext n
  induction n using Nat.recOnMul with
  | zero => simpa using mul 0 0
  | one =>
    have h := mul 1 1
    simp only [one_mul, mul_one] at h
    rw [D_one]
    omega
  | prime p hp => rw [prime p hp, D_prime hp]
  | mul a b ha hb => rw [mul, ha, hb, D_mul]

/-- Interface for importing results proved from the two axioms alone. -/
structure IsArithmeticDerivative (f : ℕ → ℕ) : Prop where
  prime : ∀ p : ℕ, p.Prime → f p = 1
  product : ∀ a b : ℕ, f (a * b) = f a * b + a * f b

theorem isArithmeticDerivative_iff (f : ℕ → ℕ) : IsArithmeticDerivative f ↔ f = D := by
  refine ⟨fun h => unique f h.prime h.product, ?_⟩
  rintro rfl
  exact ⟨fun _ => D_prime, D_mul⟩

theorem D_pow_succ (a k : ℕ) :
    D (a ^ (k + 1)) = (k + 1) * a ^ k * D a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a (k + 1), D_mul, ih, pow_succ a k]
    ring

theorem D_pow (a k : ℕ) : D (a ^ k) = k * a ^ (k - 1) * D a := by
  cases k with
  | zero => simp
  | succ k => exact D_pow_succ a k

theorem D_prime_mul {p : ℕ} (hp : p.Prime) (a : ℕ) :
    D (p * a) = a + p * D a := by rw [D_mul, D_prime hp, one_mul]

theorem D_pos {n : ℕ} (h : 1 < n) : 0 < D n := by
  obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd h.ne'
  rw [D_prime_mul hp]
  have ha : a ≠ 0 := by intro e; simp [e] at h
  omega

theorem D_eq_zero_iff (n : ℕ) : D n = 0 ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    by_contra! e
    exact (D_pos (by omega : 1 < n)).ne' h
  · rintro (rfl | rfl) <;> simp

theorem D_eq_one_iff (n : ℕ) : D n = 1 ↔ n.Prime := by
  refine ⟨fun h => ?_, D_prime⟩
  obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd (n := n)
    (by intro e; simp [e] at h)
  rw [D_prime_mul hp] at h
  have ha : a ≠ 0 := by intro e; simp [e] at h
  have eq : a = 1 := by omega
  simpa [eq] using hp

theorem not_additive : ¬ ∀ a b, D (a + b) = D a + D b := by
  intro h
  have h2 := D_prime Nat.prime_two
  have h1 := h 1 1
  rw [D_one] at h1
  change D 2 = 0 at h1
  exact Nat.zero_ne_one (h1.symm.trans h2)

end ArithmeticDerivative
