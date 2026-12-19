module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Small nondegenerate arithmetic derivatives on one primitive sum

For a+b=c, the derivative must respect this one sum and have nonzero
Wronskian. The norm is the largest absolute prime weight.
The radical estimate in the first theorem is a hypothesis on the single
triple. The second theorem supplies a uniform asymptotic bound without it.
The last theorem is a finite minimum and asserts no infinitude of prime pairs.
-/

@[expose] public section
noncomputable section
namespace PastenBounds

open Real UniqueFactorizationMonoid

def D (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, (↑(n.factorization p * (n / p)) : ℤ) * f p

def Good (a b : ℕ) (f : ℕ → ℤ) : Prop :=
  D f a + D f b = D f (a+b) ∧ (a:ℤ)*D f b - b*D f a ≠ 0

/-- Exclude permutations of (1,N,q) for a prime q. -/
def Allowed (a b : ℕ) : Prop :=
  a = 1 ∨ b = 1 → ¬a.Prime ∧ ¬b.Prime ∧ ¬(a+b).Prime

def Witness (a b : ℕ) (s : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, Good a b f ∧ (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
    ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ s

/-- The threshold depends only on ε. Even δ can vary from one triple to the next.
For c ≤ rad(abc)^M with 1 < M < 2 take δ = 1 - 1/M.
The proof uses counting and the stated inequality for this triple.
Only the proof of smallWeights uses the shared abc estimate. -/
theorem transfer (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Allowed a b →
      C ≤ log ↑(a+b : ℕ) → ∀ δ : ℝ, 0 ≤ δ →
      (1-δ)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ) →
      Witness a b (1/2+δ+ε) := by
  sorry

/-- Pasten's small derivatives with any exponent above one half. -/
theorem smallWeights (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Allowed a b →
      C ≤ log ↑(a+b : ℕ) → Witness a b (1/2+ε) := by
  sorry

/-- Exact optimal norm on 1+p²=2q with both p and q prime. -/
theorem pairMinimum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (he : 1+p^2 = 2*q) (B : ℕ) :
    (∃ f : ℕ → ℤ, (∀ r, (f r).natAbs ≤ B) ∧ Good 1 (p^2) f) ↔ (p+1)/2 ≤ B := by
  sorry

end PastenBounds
