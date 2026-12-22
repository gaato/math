module

public import ArithmeticDerivative.RationalFibers.PrimeGroups

/-!
# How unit preimages enter the second group
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open Finset Filter NumberTheory.RationalHeight
open scoped Classical

variable {p : ℕ} {y : ℚ}

/-- Both signs of the input are included. -/
def exceptions : Set ℚ := {y | Dq y = 1 ∧ 1 < y.den}

/-- An odd prime indexes a pair of opposite targets. -/
def target (p : ℕ) : ℚ := 4 / (↑(p^p : ℕ) : ℚ)

/-- Heights are governed by the reduced fraction 4y = A/B up to sign. -/
def A (y : ℚ) := (4*y).num.natAbs
def B (y : ℚ) := (4*y).den

theorem target_data (hp : p.Prime) (ho : 2 < p) :
    (target p).num.natAbs = 4 ∧ (target p).den = p^p ∧ Active (target p) := by
  have hc : Nat.Coprime 4 (p^p) := by
    have h := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact h.pow 2 p
  have hd : 0 < p^p := pow_pos hp.pos _
  have he : (target p).den = p^p := reduced_den hd hc
  have hn := Rat.num_div_eq_of_coprime (a := 4) (b := ↑(p^p : ℕ)) (by omega)
    (by rw [Int.natAbs_natCast]; exact hc)
  push_cast at hn
  have hn' : (target p).num.natAbs = 4 := by
    unfold target
    push_cast
    rw [hn]
    rfl
  exact ⟨hn',he,(four_iff hn').mpr ⟨p,hp,he⟩⟩

theorem unit_shape (h : Dq y = 1) :
    ∃ k, D y.den = y.den*k ∧
      (D y.num.natAbs = y.den + y.num.natAbs*k ∨
       D y.num.natAbs + y.den = y.num.natAbs*k) := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  rcases lt_or_gt_of_ne hy with hlt|hgt
  · have he : Dq ((y.num.natAbs:ℚ) / y.den) = -1 := by
      have hh := UnitPreimages.repr (neg_pos.mpr hlt)
      simp only [Rat.neg_num,Int.natAbs_neg,Rat.neg_den] at hh
      rw [hh,Dq_neg,h]
    have hd : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    rw [Dq_div _ _ hd,Dq_natCast,Dq_natCast,div_eq_iff (pow_ne_zero _ hd)] at he
    have hh : D y.num.natAbs*y.den + y.den*y.den = y.num.natAbs * D y.den := by
      apply Nat.cast_injective (R := ℚ)
      push_cast
      linarith only [he]
    have hv : y.den ∣ y.num.natAbs * D y.den := hh ▸ dvd_add (dvd_mul_left ..) (dvd_mul_left ..)
    obtain ⟨k,hk⟩ := y.reduced.symm.dvd_of_dvd_mul_left hv
    refine ⟨k,hk,Or.inr (Nat.eq_of_mul_eq_mul_right y.den_pos ?_)⟩
    rw [hk] at hh
    rw [add_mul,hh]; ring
  have he := (UnitPreimages.reduced_iff y.den_pos y.reduced 1).mp
    (by rw [UnitPreimages.repr hgt,h,Nat.cast_one])
  obtain ⟨k,hk,hk'⟩ := he
  exact ⟨k,hk,Or.inl (by simpa using hk')⟩

theorem unit_squarefree (h : Dq y = 1) : Squarefree y.num.natAbs := by
  rw [← coprime_D_iff_squarefree]
  obtain ⟨k,_,h₁|h₂⟩ := unit_shape h
  · rw [h₁,Nat.coprime_add_mul_left_right]
    exact y.reduced
  refine Nat.coprime_of_dvd' fun r _ hr hd => ?_
  rw [← y.reduced]
  refine Nat.dvd_gcd hr ?_
  exact (Nat.dvd_add_iff_right hd).mpr (by rw [h₂]; exact dvd_mul_of_dvd_left hr k)

theorem integral_unit (h : Dq y = 1) (hd : y.den ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ y = p := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have ho : y.den = 1 := by have := y.den_pos; omega
  rcases lt_or_gt_of_ne hy with hl|hr
  · have hh := UnitPreimages.repr (neg_pos.mpr hl)
    simp only [Rat.neg_num,Int.natAbs_neg,Rat.neg_den,ho,Nat.cast_one,div_one] at hh
    have hn := congrArg Dq hh
    rw [Dq_natCast,Dq_neg,h] at hn
    linarith [Nat.cast_nonneg (α := ℚ) (D y.num.natAbs)]
  have hh := UnitPreimages.repr hr
  rw [ho,Nat.cast_one,div_one] at hh
  refine ⟨y.num.natAbs,(D_eq_one_iff _).mp ?_,hh.symm⟩
  have he := congrArg Dq hh
  rw [Dq_natCast,h] at he
  exact_mod_cast he

theorem cross (y : ℚ) : A y * y.den = 4 * y.num.natAbs * B y := by
  have he : (4*y).num * (y.den:ℤ) = 4 * y.num * (↑(4*y).den:ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← (4*y).mul_den_eq_num,← y.mul_den_eq_num]
    ring
  have h := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact h

theorem reduced (y : ℚ) : (A y).Coprime (B y) := (4*y).reduced

theorem num_dvd (y : ℚ) : y.num.natAbs ∣ A y :=
  Nat.Coprime.dvd_of_dvd_mul_right y.reduced
    (by rw [cross]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem den_dvd (y : ℚ) : y.den ∣ 4 * B y :=
  Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm y.reduced)
    (by rw [mul_right_comm,← cross]; exact dvd_mul_left ..)

theorem A_pos (h : Dq y = 1) : 0 < A y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (mul_ne_zero (by norm_num) hy))

theorem B_pos (y : ℚ) : 0 < B y := (4*y).den_pos

theorem odd_square (h : Dq y = 1) (hp : p.Prime) (ho : 2 < p) :
    ¬ p^2 ∣ A y := by
  have hd : A y ∣ 4 * y.num.natAbs := (reduced y).dvd_of_dvd_mul_right
    (by rw [← cross]; exact dvd_mul_right ..)
  have hc : (p^2).Coprime 4 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow 2 2
  intro he
  have hh := hc.dvd_of_dvd_mul_left (he.trans hd)
  rw [sq] at hh
  exact Nat.squarefree_iff_prime_squarefree.mp (unit_squarefree h) p hp hh

theorem scale_iff (hp : p.Prime) (ho : 2 < p) :
    Dq (target p * y) = target p ↔ Dq y = 1 := by
  have ht := (target_data hp ho).2.2
  rw [Dq_mul,ht.2,zero_mul,zero_add]
  exact ⟨fun he => mul_left_cancel₀ ht.1 (he.trans (mul_one _).symm),fun he => by rw [he,mul_one]⟩

/-- The only possible cancellation at the target prime is in the numerator of 4y. -/
theorem height_product (y : ℚ) (hp : 0 < p) :
    height (target p * y) * (A y).gcd (p^p) = max (A y) (B y * p^p) := by
  let z := (4*y)
  let u : ℚ := ⟨1,p^p,(pow_pos hp p).ne',by simp⟩
  have hu : (↑(p^p:ℕ):ℚ)⁻¹ = u := by
    simpa only [show u.num = 1 from rfl,show u.den = p^p from rfl,Int.cast_one,one_div] using
      u.num_div_den
  have hh : target p * y = z*u := by rw [← hu]; unfold target z; ring
  have h : z.num.natAbs.gcd (z.den * p^p) = (A y).gcd (p^p) :=
    (reduced y).symm.gcd_mul_left_cancel_right _
  have hg : (↑((A y).gcd (p^p)) : ℤ) ∣ z.num :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_left ..)
  rw [hh,height,Rat.num_mul z u,Rat.den_mul z u,show u.num = 1 from rfl,show u.den = p^p from rfl,
    mul_one,h,Int.natAbs_ediv_of_dvd hg,Int.natAbs_natCast,max_mul_of_nonneg _ _ (Nat.zero_le _),
    Nat.div_mul_cancel (show (A y).gcd (p^p) ∣ z.num.natAbs from Nat.gcd_dvd_left ..),
    Nat.div_mul_cancel (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)]
  rfl

theorem height_uncancelled (hp : p.Prime) (hn : ¬ p ∣ A y) :
    height (target p*y) = max (A y) (B y*p^p) := by
  have he := height_product y hp.pos
  rw [(hp.coprime_pow_of_not_dvd hn : (A y).Coprime (p^p)).gcd_eq_one,mul_one] at he
  exact he

theorem height_cancelled (h : Dq y = 1) (hp : p.Prime) (ho : 2 < p) (hd : p ∣ A y) :
    height (target p*y)*p = max (A y) (B y*p^p) := by
  have he : (A y).gcd (p^p) = p := by
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (A y) (p^p))
    have hm := Nat.dvd_gcd hd (dvd_pow_self p hp.ne_zero)
    have hu := Nat.gcd_dvd_left (A y) (p^p)
    rw [hj] at hm hu ⊢
    rcases j with _|j
    · exact (hp.not_dvd_one (by simpa using hm)).elim
    rcases j with _|j
    · rw [pow_one]
    exact (odd_square h hp ho ((Nat.pow_dvd_pow p (by omega)).trans hu)).elim
  simpa only [he] using height_product y hp.pos

/-- At a numerator jump p is absent. At a denominator jump at least p² remains. -/
theorem height_cases (h : Dq y = 1) (hp : p.Prime) (ho : 2 < p) :
    (height (target p*y) ∣ A y ∧ ¬ p ∣ height (target p*y)) ∨
    p^2 ∣ height (target p*y) := by
  by_cases hd : p ∣ A y
  · have he := height_cancelled h hp ho hd
    rcases le_total (B y*p^p) (A y) with h'|h'
    · rw [max_eq_left h'] at he
      refine Or.inl ⟨by rw [← he]; exact dvd_mul_right ..,fun hv => odd_square h hp ho ?_⟩
      rw [← he,sq]
      exact Nat.mul_dvd_mul hv (dvd_refl _)
    rw [max_eq_right h'] at he
    right
    apply (Nat.dvd_of_mul_dvd_mul_right hp.pos)
    rw [he,← pow_succ]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p ho) _
  rw [height_uncancelled hp hd]
  rcases le_total (B y*p^p) (A y) with h'|h'
  · exact Or.inl (by rw [max_eq_left h']; exact ⟨dvd_refl _,hd⟩)
  exact Or.inr (by rw [max_eq_right h']; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p ho.le) _)

end ArithmeticDerivative.RationalFibers.RunnerUp
