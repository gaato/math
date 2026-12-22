module

public import ArithmeticDerivative.Basic
public import NumberTheory.PrimeSets

/-!
# Bounds from extreme prime factors

Used for the maximum fiber bound and for counting affine equations.
The cofactor may still be divisible by the removed prime.
-/

public section
namespace ArithmeticDerivative
open Finset

/-- Bound the derivative by counting factors with multiplicity. -/
theorem min_prime_bound {n a : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → a ≤ p) :
    a * D n ≤ n.primeFactorsList.length * n := by
  have bound (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ a ≤ p) :
      a * D ps.prod ≤ ps.length * ps.prod := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨⟨hpp, hpa⟩, hr⟩ := List.forall_mem_cons.mp hp
      rw [List.prod_cons, D_prime_mul hpp, List.length_cons]
      nlinarith only [Nat.mul_le_mul_left p (ih hr), Nat.mul_le_mul_right ps.prod hpa]
  have he := Nat.prod_primeFactorsList hn
  simpa only [he] using bound n.primeFactorsList (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactorsList hp,
     h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)⟩)

end ArithmeticDerivative
