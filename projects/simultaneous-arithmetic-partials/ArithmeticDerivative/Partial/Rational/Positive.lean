module

public import ArithmeticDerivative.Partial.Rational.Rays

/-!
# Exact multiplicity on positive rays

The same construction works simultaneously at every prime of N.
For primitive weights the solutions are parametrized by common indices.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory.ValuationEquations
open Finset

variable {N : ℕ} {c : ℚ}

/-- A list of weights with greatest common divisor one, given by a
Bézout certificate. Only primes of N enter the system. -/
def Primitive (N : ℕ) : Prop :=
  ∃ u : ℕ → ℤ, ∑ p ∈ N.primeFactors, u p * (N.factorization p : ℤ) = 1

def family (N : ℕ) (c : ℚ) : Set ℚ :=
  {x : ℚ | ∀ p ∈ N.primeFactors, dp p x = N.factorization p * c / p}

theorem Primitive.bij (h : Primitive N) (hc : c ≠ 0) {T : ℤ}
    (hv : ∀ p ∈ N.primeFactors, padicValRat p c = N.factorization p * T) :
    Set.BijOn (fun t : ℤ => c/t) (common N T) (family N c) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht p hp
    have h₁ := (Nat.mem_primeFactors.mp hp).1
    rw [← Int.cast_natCast (R := ℚ),component h₁ hc ht.1,hv _ hp,ht.2 _ hp,mul_sub]
    ring
  · intro t _ u _ he
    simpa only [div_eq_mul_inv,mul_right_inj' hc,inv_inj,Int.cast_inj] using he
  intro x hx
  obtain ⟨u,hu⟩ := h
  let t := ∑ p ∈ N.primeFactors, u p * padicValRat p x
  have he : x*t = c := by
    have h₁ : (∑ p ∈ N.primeFactors, (u p:ℚ) * N.factorization p) = 1 := by
      exact_mod_cast hu
    unfold t
    rw [Int.cast_sum,mul_sum]
    calc
      _ = ∑ p ∈ N.primeFactors, (u p:ℚ) * N.factorization p * c := by
        apply sum_congr rfl
        intro p hp
        have h₀ := (Nat.mem_primeFactors.mp hp).1
        have h₂ := hx p hp
        rw [dp_eq h₀,div_left_inj₀ (by exact_mod_cast h₀.ne_zero : (p:ℚ) ≠ 0)] at h₂
        rw [Int.cast_mul,mul_left_comm,h₂,mul_assoc]
      _ = c := by rw [← sum_mul,h₁,one_mul]
  have ht : t ≠ 0 := fun hz => hc (by simp [← he,hz])
  have hx' : c/t = x := (div_eq_iff (by exact_mod_cast ht : (t:ℚ) ≠ 0)).mpr he.symm
  refine ⟨t,⟨ht,fun p hp => ?_⟩,hx'⟩
  have h₁ := hx p hp
  rw [← hx',← Int.cast_natCast (R := ℚ) (N.factorization p),
    component (Nat.mem_primeFactors.mp hp).1 hc ht,hv _ hp] at h₁
  rw [mul_sub]
  omega

theorem Primitive.exact (h : Primitive N) (hN : 1 < N) (k : ℕ) :
    (family N ((N:ℚ)^record N k)).ncard = k := by
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hN).ne'
  refine (h.bij (pow_ne_zero (record N k) hn) (T := record N k) ?_).ncard_eq.symm.trans
    (common_card hN k)
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have : Fact p.Prime := ⟨hp'⟩
  rw [padicValRat.pow,padicValRat.of_nat,Nat.factorization_def _ hp',mul_comm]

end ArithmeticDerivative.PartialQ
