module

public import ArithmeticDerivative.Conjectures.UnitPreimages.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Constants and the exceptional part of their fibers

A positive constant c scales the prime inputs to cp. With that family
removed, all positive constants have exactly the same infinitude question.
-/

public section
namespace ArithmeticDerivative.UnitPreimages

variable {c x : ℚ}

/-- Numerator and denominator consist of equally many self-powers. -/
theorem constant_iff (hc : 0 < c) :
    Dq c = 0 ↔ ∃ k, SelfPowers c.num.natAbs k ∧ SelfPowers c.den k := by
  have h := reduced_iff (Nat.pos_of_ne_zero c.den_nz) c.reduced 0
  simp only [repr hc, Nat.cast_zero, zero_mul, zero_add] at h
  have hn := Int.natAbs_pos.mpr (Rat.num_pos.mpr hc).ne'
  simpa only [selfPowers_iff, hn, Nat.pos_of_ne_zero c.den_nz, true_and, and_comm] using h

theorem constant_mul (hd : Dq c = 0) (x : ℚ) : Dq (c*x) = c * Dq x := by
  rw [Dq_mul, hd, zero_mul, zero_add]

private theorem nonintegral (hc : 0 < c) (hd : Dq c = 0) (hne : c ≠ 1) :
    ¬ ∃ n : ℕ, c = (n : ℚ) := by
  rintro ⟨n,rfl⟩
  rw [Dq_natCast, Nat.cast_eq_zero, D_eq_zero_iff] at hd
  rcases hd with rfl | rfl <;> simp_all

/-- In fact every preimage of a nonunit positive constant is nonintegral. -/
theorem constant_fiber_infinite (hc : 0 < c) (hd : Dq c = 0) (hne : c ≠ 1) :
    Set.Infinite {x : ℚ | 0 < x ∧ Dq x = c ∧ ¬ ∃ n : ℕ, x = (n : ℚ)} := by
  have hi : Function.Injective (fun p : ℕ => c*(p : ℚ)) :=
    (mul_right_injective₀ hc.ne').comp Rat.natCast_injective
  refine (Nat.infinite_setOfPred_prime.image hi.injOn).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  change p.Prime at hp
  have he : Dq (c*p) = c := by rw [constant_mul hd, Dq_natCast,D_prime hp,Nat.cast_one,mul_one]
  refine ⟨mul_pos hc (by exact_mod_cast hp.pos),he,?_⟩
  rintro ⟨n,hn⟩
  change c*p = (n:ℚ) at hn
  rw [hn, Dq_natCast] at he
  exact nonintegral hc hd hne ⟨D n, he.symm⟩

theorem integral_iff_prime (he : Dq x = 1) :
    (∃ n : ℕ, x = (n : ℚ)) ↔ ∃ p : ℕ, p.Prime ∧ x = (p : ℚ) := by
  constructor
  · rintro ⟨n,rfl⟩
    rw [Dq_natCast] at he
    exact ⟨n,(D_eq_one_iff n).mp (by exact_mod_cast he),rfl⟩
  · rintro ⟨p,_,hp⟩
    exact ⟨p,hp⟩

/-- Scaling identifies exactly the fibers left after deleting the prime family. -/
theorem exceptional_image (hc : 0 < c) (hd : Dq c = 0) :
    (fun x : ℚ => c*x) '' {x | 0 < x ∧ Dq x = 1 ∧ ¬ ∃ n : ℕ, x = (n : ℚ)} =
      {x | 0 < x ∧ Dq x = c ∧ ¬ ∃ p : ℕ, p.Prime ∧ x = c*p} := by
  ext x
  constructor
  · rintro ⟨u,⟨hu,he,hn⟩,rfl⟩
    refine ⟨mul_pos hc hu, by rw [constant_mul hd,he,mul_one],?_⟩
    rintro ⟨p,_,hp⟩
    exact hn ⟨p,mul_left_cancel₀ hc.ne' hp⟩
  · rintro ⟨hx,he,hn⟩
    have hu := mul_div_cancel₀ x hc.ne'
    have h : Dq (x/c) = 1 := by
      apply mul_left_cancel₀ hc.ne'
      rw [← constant_mul hd,hu,he,mul_one]
    refine ⟨x/c,⟨div_pos hx hc,h,?_⟩,hu⟩
    rw [integral_iff_prime h]
    rintro ⟨p,hp,hp'⟩
    exact hn ⟨p,hp,hu.symm.trans (congrArg (c*·) hp')⟩

theorem exceptional_infinite_iff (hc : 0 < c) (hd : Dq c = 0) :
    Set.Infinite {x : ℚ | 0 < x ∧ Dq x = c ∧ ¬ ∃ p : ℕ, p.Prime ∧ x = c*p} ↔
      InfinitelyManyNonIntegralUnitPreimages := by
  rw [← exceptional_image hc hd]
  exact Set.infinite_image_iff (mul_right_injective₀ hc.ne').injOn

end ArithmeticDerivative.UnitPreimages
