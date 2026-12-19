module

public import ArithmeticDerivative.RationalFibers.Denominators
public import ArithmeticDerivative.Conjectures.UnitPreimages.Constants
public import NumberTheory.RationalHeight.Basic

/-!
# Heights and fibers on all signed rationals
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open Finset NumberTheory.RationalHeight

def fiber (t : ℚ) (N : ℕ) := (ball N).filter fun x => Dq x = t

/-- The possible main term in a fiber. -/
def Ray (t x : ℚ) : Prop := t ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ x = t*p

/-- Remove only prime multiples with no denominator cancellation. -/
def Extra (t x : ℚ) : Prop := Dq x = t ∧ ¬(Ray t x ∧ x.den = t.den)

variable {x t : ℚ} {N p : ℕ}

@[simp] theorem mem_fiber : x ∈ fiber t N ↔ height x ≤ N ∧ Dq x = t := by
  simp [fiber]

theorem mul_prime (t : ℚ) (hp : p.Prime) : Dq (t*p) = Dq t*p+t := by
  rw [Dq_mul,Dq_natCast,D_prime hp,Nat.cast_one,mul_one]

theorem mul_prime_iff (t : ℚ) (hp : p.Prime) : Dq (t*p) = t ↔ Dq t = 0 := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [mul_prime t hp,h]

theorem Ray.value (h : Ray t x) : Dq x = t ↔ Dq t = 0 := by
  obtain ⟨_,p,hp,rfl⟩ := h
  exact mul_prime_iff _ hp

theorem Extra.neg (h : Extra t x) : Extra (-t) (-x) := by
  refine ⟨by rw [Dq_neg,h.1],?_⟩
  rintro ⟨⟨ht,p,hp,he⟩,hd⟩
  rw [neg_mul,neg_inj] at he
  exact h.2 ⟨⟨neg_ne_zero.mp ht,p,hp,he⟩,by simpa using hd⟩

end ArithmeticDerivative.RationalFibers
