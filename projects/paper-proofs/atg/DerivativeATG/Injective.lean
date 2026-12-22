module

public import ArithmeticDerivative.Conjectures.Collisions.Injective
public import DerivativeATG.Radical
import ArithmeticDerivative.Questions.Addition.FixedPrimes

/-!
# An optional specialization for rational-valued derivatives

The core accepts the fixed-prime estimate as an argument. Here the port
of the radical inequality supplies it independently of the paper's
application of the p-adic Subspace Theorem.
-/

public section
namespace ArithmeticDerivative.ATG

open Real Collision.Rational

theorem fixed_primes : NumberTheory.FixedPrimes.Bound :=
  Height.fixedPrimes_of_radical radical_bound

theorem injective_rational {δ : ℕ → ℝ} (hδ : ∀ p : ℕ, p.Prime → 0 < δ p) :
    ∃ D : ℕ → ℚ, ProductRule D ∧ Set.InjOn D (Set.Ioi 0) ∧
      ∀ p : ℕ, p.Prime → log p < (D p:ℝ) / p ∧ (D p:ℝ) / p < log p + δ p :=
  exists_injective fixed_primes hδ

end ArithmeticDerivative.ATG
