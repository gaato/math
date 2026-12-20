module

public import ArithmeticDerivative.Conjectures.TripleCollisions.Basic
public import NumberTheory.Congruences
public import NumberTheory.Reciprocals.PrimeBounds
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Affine derivative values along arithmetic progressions

An index landing on a multiple of p and the index p steps later give a
congruence obstruction. It persists after scaling the inputs. For the
ordinary derivative this bounds the length in terms of the reduced step.
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory
open Collision Finset

/-- The first difference is allowed to be negative. -/
def AffineOn (d : ℕ → ℤ) (a b k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → d (a + b*i) = d a + i * (d (a+b) - d a)

variable {d : ℕ → ℤ} {a b k p c n : ℕ}

/-- A common scale adds a linear function and multiplies the old one by c. -/
theorem affine_scale (hd : LeibnizZ d) (hc : 0 < c) :
    AffineOn d (c*a) (c*b) k ↔ AffineOn d a b k := by
  have aux (i : ℕ) :
      d (c*a + c*b*i) - (d (c*a) + i * (d (c*a+c*b) - d (c*a))) =
        c * (d (a+b*i) - (d a + i * (d (a+b)-d a))) := by
    rw [mul_assoc c b i, ← mul_add, ← mul_add c a b, hd, hd c a, hd c (a+b)]
    push_cast
    ring
  have hc' : (c:ℤ) ≠ 0 := by positivity
  unfold AffineOn
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← sub_eq_zero, aux, mul_eq_zero, or_iff_right hc', sub_eq_zero]

/-- For an integer-valued rule, every small prime divides the step or
the prime value of the derivative. -/
theorem AffineOn.prime_obstruction (h : AffineOn d a b k) (hd : LeibnizZ d)
    (hp : p.Prime) (hk : 2*p ≤ k) : (p : ℤ) ∣ d p * b := by
  by_cases hb : p ∣ b
  · exact dvd_mul_of_dvd_right (by exact_mod_cast hb) _
  obtain ⟨i,hi,hr⟩ := NumberTheory.linear_residue hp.pos (hp.coprime_iff_not_dvd.mpr hb) a
  obtain ⟨m,hm⟩ := (hr i).mpr (Nat.mod_eq_of_lt hi)
  have hm' : a+b*(i+p) = p*(m+b) := by rw [mul_add b, ← add_assoc, hm]; ring
  have hl := h i (by omega)
  have hr' := h (i+p) (by omega)
  rw [hm, hd] at hl
  rw [hm', hd] at hr'
  push_cast at hr'
  refine ⟨d (a+b) - d a - d (m+b) + d m, ?_⟩
  linarith

def Progression (a b k : ℕ) : Prop := AffineOn (fun n => (D n : ℤ)) a b k

theorem Progression.step (h : Progression a b k) (hp : p.Prime) (hk : 2*p ≤ k) : p ∣ b := by
  have he := AffineOn.prime_obstruction h ordinary_rule hp hk
  simp only [D_prime hp, Nat.cast_one, one_mul] at he
  exact_mod_cast he

theorem Progression.cancel (h : Progression (c*a) (c*b) k) (hc : 0 < c) :
    Progression a b k := (affine_scale ordinary_rule hc).mp h

theorem Progression.primorial (h : Progression a b k) :
    (∏ q ∈ primesBelow (k/2+1), q) ∣ b := by
  suffices ∀ s ⊆ primesBelow (k/2+1), (∏ q ∈ s, q) ∣ b from this _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    intro hsub
    obtain ⟨hmem,hs⟩ := insert_subset_iff.mp hsub
    obtain ⟨hqk,hpq⟩ := mem_primesBelow.mp hmem
    rw [prod_insert hq]
    have hco : q.Coprime (∏ r ∈ s, r) := by
      rw [Nat.coprime_prod_right_iff]
      exact fun r hr => (Nat.coprime_primes hpq (mem_primesBelow.mp (hs hr)).2).mpr
        (ne_of_mem_of_not_mem hr hq).symm
    exact hco.mul_dvd_of_dvd_of_dvd (h.step hpq (by omega)) (ih hs)

theorem Progression.length (h : Progression n 1 k) : k ≤ 3 := by
  by_contra! hk
  exact Nat.prime_two.not_dvd_one (h.step Nat.prime_two (by omega))

/-- In particular the product divides the step even after cancelling the gcd. -/
theorem Progression.reduced_step (h : Progression a b k) (hb : 0 < b) :
    (∏ q ∈ primesBelow (k/2+1), q) ∣ (b / a.gcd b) := by
  have hg := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a b) hb
  apply Progression.primorial (a := a / a.gcd b)
  apply Progression.cancel (c := a.gcd b) _ hg
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

theorem Progression.scaled_length (h : Progression (c*n) c k) (hc : 0 < c) : k ≤ 3 :=
  Progression.length (Progression.cancel (b := 1) (by simpa) hc)

theorem Run.length {t : ℕ} (h : Run n k t) : k ≤ 3 := by
  by_cases hk : 1 < k
  · apply Progression.length (n := n)
    have h₁ := h 1 hk
    intro i hi
    simp only [one_mul, h i hi,h₁, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  omega

def ArbitrarilyLongRises : Prop := ∀ k : ℕ, ∃ n, 0 < n ∧ Run n k 1

theorem no_arbitrary_rises : ¬ArbitrarilyLongRises := by
  intro h
  obtain ⟨_,_,hr⟩ := h 4
  have := hr.length
  omega

theorem Collision.Triple.progression (h : Triple n c) : Progression n 1 3 := by
  obtain ⟨_,_,⟨hl,hr⟩,_⟩ := triple_iff.mp h
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp only [one_mul, add_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> omega

/-- The unrestricted affine bound on consecutive inputs is sharp. -/
theorem longest_progression : IsGreatest {k | ∃ n, 0 < n ∧ Progression n 1 k} 3 := by
  exact ⟨⟨1233, by decide, triple_1233.progression⟩, fun _ ⟨_,_,h⟩ => h.length⟩

end ArithmeticDerivative
