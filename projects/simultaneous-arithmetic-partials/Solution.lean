module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import ArithmeticDerivative.Partial.Rational.FiniteSpectrum

/-!
# Multiplicities of simultaneous arithmetic partial derivatives

Fix a finite set of primes and a nonzero rational direction on it.
Scale all targets by the same nonzero rational. If the direction has
both signs, the possible fiber sizes are exactly 0, 1 and 2. Otherwise
every finite size occurs. Each allowed size occurs densely in the scale,
even when some coordinates vanish.
-/

@[expose] public section
namespace PartialMultiplicities

/-- The p-partial derivative x v_p(x) / p, including the value zero at zero. -/
def D (p : ℕ) (x : ℚ) : ℚ :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

/-- Only values of a on s enter the equations. -/
def fiber (s : Finset ℕ) (a : ℕ → ℚ) (c : ℚ) : Set ℚ :=
  {x | ∀ p ∈ s, D p x = c * a p}

/-- The integer equations with independently specified right sides. -/
def indices (s : Finset ℕ) (A T : ℕ → ℤ) : Set ℤ :=
  {t | t ≠ 0 ∧ ∀ p ∈ s, A p * t + (padicValInt p t : ℤ) = T p}

open ArithmeticDerivative.PartialQ NumberTheory.ValuationEquations

/-- Off the origin every fiber is finite. Any two opposite signs suffice
for the uniform upper bound, regardless of the remaining coordinates. -/
theorem finiteFibers (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (a : ℕ → ℚ) (ha : ∃ p ∈ s, a p ≠ 0) (c : ℚ) (hc : c ≠ 0) :
    (fiber s a c).Finite ∧
      ((∃ p ∈ s, ∃ q ∈ s, a p * a q < 0) → (fiber s a c).ncard ≤ 2) := by
  refine ⟨joint_finite hs ha hc, ?_⟩
  rintro ⟨p, hp, q, hq, h⟩
  exact joint_two hs hp hq h hc

/-- A count occurs if and only if it occurs densely, with a criterion
depending only on signs. Zero denotes an omitted target. -/
theorem lineSpectrum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (a : ℕ → ℚ) (ha : ∃ p ∈ s, a p ≠ 0) (k : ℕ) :
    ((∃ c : ℚ, c ≠ 0 ∧ (fiber s a c).ncard = k) ↔
      (∀ p ∈ s, ∀ q ∈ s, 0 ≤ a p * a q) ∨ k ≤ 2) ∧
    (Dense {c : ℚ | c ≠ 0 ∧ (fiber s a c).ncard = k} ↔
      (∀ p ∈ s, ∀ q ∈ s, 0 ≤ a p * a q) ∨ k ≤ 2) := by
  exact ⟨joint_spectrum hs ha k, joint_spectrum_dense hs ha k⟩

/-- Orient the integer weights to have a positive entry. They need
not be coprime. The right sides can be chosen independently. -/
theorem signLaw (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (A : ℕ → ℤ) (hA : ∃ p ∈ s, 0 < A p) (k : ℕ) :
    (∀ T : ℕ → ℤ, (indices s A T).Finite) ∧
    ((∃ T : ℕ → ℤ, (indices s A T).ncard = k) ↔ (∀ p ∈ s, 0 ≤ A p) ∨ k ≤ 2) := by
  obtain ⟨p, hp, h⟩ := hA
  constructor
  · intro T
    exact (nodes_finite (hs p hp) h (q := p) (B := A p) (T p) (T p)).subset
      fun _ ht => ⟨ht.1, ht.2 p hp, ht.2 p hp⟩
  by_cases hn : ∀ p ∈ s, 0 ≤ A p
  · obtain ⟨T, _, he⟩ := nonnegative_spectrum hs ⟨p, hp, h⟩ hn k 0
    exact iff_of_true ⟨_, he⟩ (.inl hn)
  rw [or_iff_right hn]
  push Not at hn
  obtain ⟨q, hq, hq'⟩ := hn
  exact mixed_spectrum hs hp hq h hq' k

/-- With nonnegative weights, one arbitrarily large common multiplier
of all weights suffices, even for coordinates whose weight is zero. -/
theorem commonTarget (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (A : ℕ → ℤ) (hA : ∃ p ∈ s, 0 < A p) (hn : ∀ p ∈ s, 0 ≤ A p) (k L : ℕ) :
    ∃ b : ℕ, L < b ∧ (indices s A (fun p => A p * b)).ncard = k := by
  exact nonnegative_spectrum hs hA hn k L

end PartialMultiplicities
