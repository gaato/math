module

public import ArithmeticDerivative.Pasten.FixedPowers
import Mathlib.Algebra.Ring.GeomSum

/-!
# Enough exponents for the unrestricted half-loss estimate

For the minus sign it suffices to test prime exponents. For the plus
sign also test powers of two. The reduction uses divisibility and makes
no claim for a restriction on the original sum or its radical.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open UniqueFactorizationMonoid

/-- Test both signs at prime exponents, and only the plus sign at
powers of two starting with four. -/
def PrimeAndDyadicRadicals : Prop :=
  (∀ j : ℕ, j.Prime → PowerEstimate Neighbours j) ∧
    ∀ k : ℕ, 2 ≤ k → PowerEstimate (fun x q j => Neighbours x q j ∧ q^j+1 = x) (2^k)

private theorem plus_exponent {j : ℕ} (hj : 2 ≤ j) :
    ∃ i m : ℕ, j = i*m ∧ Odd m ∧ (i.Prime ∨ ∃ k : ℕ, 2 ≤ k ∧ i = 2^k) := by
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j ≠ 0)
  by_cases hk : k = 0
  · rw [hk,pow_zero,one_mul] at he
    subst m
    obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
    rw [hu,Nat.odd_mul] at hm
    exact ⟨p,u,hu,hm.2,Or.inl hp⟩
  refine ⟨2^k,m,he,hm,?_⟩
  by_cases hk' : k = 1
  · exact Or.inl (by rw [hk',pow_one]; exact Nat.prime_two)
  exact Or.inr ⟨k,by omega,rfl⟩

theorem fixed_iff_prime_and_dyadic : FixedPowerRadicals ↔ PrimeAndDyadicRadicals := by
  constructor
  · intro h
    refine ⟨fun j hp => h j hp.two_le,fun k hk ε hε => ?_⟩
    obtain ⟨Q,hQ⟩ := h (2^k) (Nat.le_pow (by omega)) ε hε
    exact ⟨Q,fun x q ht => hQ x q ht.1⟩
  rintro ⟨hsub,hadd⟩ j hj ε hε
  obtain ⟨p,hp,hpj⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
  obtain ⟨Q,hQ⟩ := hsub p hp ε hε
  obtain ⟨i,m,hjm,hm,hi⟩ := plus_exponent hj
  have hi' : 2 ≤ i ∧ PowerEstimate (fun x q j => Neighbours x q j ∧ q^j+1 = x) i := by
    rcases hi with hp' | ⟨k,hk,rfl⟩
    · refine ⟨hp'.two_le,fun α hα => ?_⟩
      obtain ⟨R,hR⟩ := hsub i hp' α hα
      exact ⟨R,fun x q ht => hR x q ht.1⟩
    exact ⟨Nat.le_pow (by omega),hadd k hk⟩
  obtain ⟨R,hR⟩ := hi'.2 ε hε
  refine ⟨max Q R,fun x q hn hq => ?_⟩
  have hx : x ≠ 0 := by
    have := one_lt_pow₀ hn.1.one_lt (by omega : j ≠ 0)
    have := hn.2.2.2
    omega
  rcases hn.2.2.2 with he|he
  · have ht : Neighbours (q^p-1) q p :=
      ⟨hn.1,hn.2.1,hp.two_le,Or.inl (Nat.sub_add_cancel (pow_pos hn.1.pos p))⟩
    have hd := Nat.pow_sub_one_dvd_pow_sub_one q hpj
    rw [← he,Nat.add_sub_cancel] at hd
    exact (hQ _ _ ht ((le_max_left ..).trans hq)).trans
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.radical_pos x) (radical_dvd_radical hd hx)))
  have ht : Neighbours (q^i+1) q i := ⟨hn.1,hn.2.1,hi'.1,Or.inr rfl⟩
  have hd := hm.nat_add_dvd_pow_add_pow (q^i) 1
  rw [one_pow,← pow_mul,← hjm,he] at hd
  exact (hR _ _ ⟨ht,rfl⟩ ((le_max_right ..).trans hq)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.radical_pos x) (radical_dvd_radical hd hx)))

theorem half_transfer_iff_prime_and_dyadic : HalfTransfer ↔ PrimeAndDyadicRadicals :=
  half_transfer_iff_fixed.trans fixed_iff_prime_and_dyadic

end ArithmeticDerivative.Pasten
