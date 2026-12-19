module

public import ArithmeticDerivative.RationalFibers.Asymptotic

/-!
# Which leading coefficients occur in the rational counting theorem?
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers

open Finset UnitPreimages

variable {t : ℚ} {a : ℕ}

theorem active_iff_products (ht : t ≠ 0) :
    Active t ↔ ∃ k, SelfPowers t.num.natAbs k ∧ SelfPowers t.den k := by
  rcases lt_or_gt_of_ne ht with h|h
  · have he := constant_iff (neg_pos.mpr h)
    simpa [Active,ht] using he
  simp [Active,ht,constant_iff h]

theorem Active.numerator (h : Active t) : 0 < t.num.natAbs ∧ t.num.natAbs ∣ D t.num.natAbs := by
  obtain ⟨k,hk,_⟩ := (active_iff_products h.1).mp h
  exact ⟨(selfPowers_iff.mp hk).1,k,(selfPowers_iff.mp hk).2⟩

theorem Active.unit (h : Active t) (hu : t.num.natAbs = 1) : t = 1 ∨ t = -1 := by
  obtain ⟨k,hk,he⟩ := (active_iff_products h.1).mp h
  rw [selfPowers_iff,hu,D_one,one_mul] at hk
  have hd := selfPowers_iff.mp he
  rw [← hk.2,mul_zero,D_eq_zero_iff] at hd
  have h₁ : t.den = 1 := by omega
  have hh := t.num_div_den
  rcases Int.natAbs_eq_iff.mp hu with hn|hn
  · left; simpa [h₁,hn] using hh.symm
  · right; simpa [h₁,hn] using hh.symm

theorem Active.nonunit (h : Active t) (hp : t ≠ 1) (hm : t ≠ -1) : 4 ≤ t.num.natAbs := by
  obtain ⟨hn,hd⟩ := h.numerator
  have hh : t.num.natAbs ≠ 1 := fun he => (h.unit he).elim hp hm
  by_contra! hlt
  have hq : t.num.natAbs.Prime := by
    rcases (show t.num.natAbs = 2 ∨ t.num.natAbs = 3 by omega) with he|he <;> rw [he] <;> decide
  rw [D_prime hq] at hd
  exact hq.not_dvd_one hd

/-- Fix a numerator with positive integral logarithmic derivative.
Arbitrarily large primes give reduced denominators without changing
the leading coefficient. -/
theorem constant_with_num (ha : 1 < a) (hd : a ∣ D a) (M : ℕ) :
    ∃ t : ℚ, Active t ∧ t.num.natAbs = a ∧ M < t.den := by
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := by
    have := D_pos ha
    rw [hk] at this
    exact Nat.pos_of_mul_pos_left this
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (a+M+1)
  have hcop := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (show 0 < a by omega) (by omega))).symm
  let d := (p^p)^k
  have hd' : M < d := by
    have hle : p ≤ p^p := Nat.le_self_pow hq.ne_zero _
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow hk'.ne' (p^p))
  have hd : 0 < d := by omega
  let t : ℚ := ⟨a,d,hd.ne',by simpa [d] using (hcop.pow_right p).pow_right k⟩
  have ht : t ≠ 0 := Rat.num_ne_zero.mp (by change (a:ℤ) ≠ 0; omega)
  have hv : t.num.natAbs = a := by simp [t]
  refine ⟨t,(active_iff_products ht).mpr ⟨k,?_,?_⟩,hv,hd'⟩
  · rw [hv,selfPowers_iff]
    exact ⟨by omega,hk⟩
  refine ⟨List.replicate k p,by simp,?_,?_⟩
  · intro q h
    rwa [(List.mem_replicate.mp h).2]
  simp [t,d]

theorem numerator_iff (a : ℕ) :
    (∃ t : ℚ, Active t ∧ t.num.natAbs = a) ↔ 0 < a ∧ a ∣ D a := by
  constructor
  · rintro ⟨t,h,rfl⟩; exact h.numerator
  rintro ⟨ha,hd⟩
  by_cases h : a = 1
  · exact ⟨1,⟨one_ne_zero,Dq_one⟩,by simp [h]⟩
  obtain ⟨t,ht,he,_⟩ := constant_with_num (by omega : 1 < a) hd 0
  exact ⟨t,ht,he⟩

theorem coefficient_iff {r : ℝ} (hr : 0 < r) :
    (∃ t, coefficient t = r) ↔ ∃ a : ℕ, 0 < a ∧ a ∣ D a ∧ r = 1/(a:ℝ) := by
  constructor
  · rintro ⟨t,rfl⟩
    by_cases h : Active t
    · exact ⟨_,h.numerator.1,h.numerator.2,by simp [coefficient,h]⟩
    simp [coefficient,h] at hr
  rintro ⟨a,ha,hd,rfl⟩
  obtain ⟨t,h,he⟩ := (numerator_iff a).mpr ⟨ha,hd⟩
  exact ⟨t,by simp [coefficient,h,he]⟩

theorem four_iff (hu : t.num.natAbs = 4) :
    Active t ↔ ∃ p : ℕ, p.Prime ∧ t.den = p^p := by
  have ht : t ≠ 0 := Rat.num_ne_zero.mp (by omega)
  rw [active_iff_products ht]
  simp only [selfPowers_iff,hu,show D 4 = 4 by decide +kernel]
  rw [← fixed_iff t.den_nz]
  exact ⟨fun ⟨k,⟨_,hk⟩,_,he⟩ => by rwa [show k = 1 by omega,mul_one] at he,
    fun he => ⟨1,⟨by decide,by decide⟩,t.den_pos,by rwa [mul_one]⟩⟩

end ArithmeticDerivative.RationalFibers
