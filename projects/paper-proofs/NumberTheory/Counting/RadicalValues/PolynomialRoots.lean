module

public import NumberTheory.Counting.RadicalValues.Fibres
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Roots of a separable integer polynomial modulo arbitrary moduli

The resultant supplies a nonzero integral combination of the polynomial
and its derivative. The cost at the bad primes is paid only once.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues

open Polynomial Finset
open scoped Classical

def values (F : ℤ[X]) (n : ℕ) := (F.eval (n : ℤ)).natAbs

namespace PolynomialRoots

variable {F : ℤ[X]} {p k h m n : ℕ} {D : ℤ}

/-- A fixed integral combination. No monicity or content condition is needed. -/
def Certificate (F : ℤ[X]) (D : ℤ) : Prop :=
  D ≠ 0 ∧ ∃ U V : ℤ[X], F * U + F.derivative * V = C D

/-- Coprimality over the rationals gives a nonzero integral combination.
Both the derivative and a second factor can play the role of G. -/
theorem resultant_certificate {G : ℤ[X]} (hd : 0 < F.natDegree)
    (hc : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    F.resultant G ≠ 0 ∧ ∃ U V : ℤ[X], F * U + G * V = C (F.resultant G) := by
  let φ := Int.castRingHom ℚ
  have hi : Function.Injective φ := Int.cast_injective
  have hn := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map] at hn
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (.inl hd.ne')
  exact ⟨fun he => hn (by rw [he,map_zero]),U,V,he⟩

theorem certificate (hd : 0 < F.natDegree)
    (hs : (F.map (Int.castRingHom ℚ)).Separable) :
    Certificate F (F.resultant F.derivative) := by
  apply resultant_certificate hd
  rw [← derivative_map]
  exact hs

theorem dvd_eval (hn : n ∈ classes (values F) m) : (m : ℤ) ∣ F.eval (n : ℤ) := by
  obtain ⟨_,r,rfl,hr⟩ := mem_filter.mp hn
  have h := Nat.modEq_iff_dvd.mp (Nat.mod_modEq r m).symm
  obtain ⟨a,ha⟩ := F.binom_expansion (r : ℤ) (↑(r%m) - (r : ℤ))
  rw [add_sub_cancel] at ha
  rw [ha]
  exact dvd_add (dvd_add (Int.natCast_dvd.mpr hr) (dvd_mul_of_dvd_right h _))
    (dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)

theorem project {u : ℕ} (hu : u ∣ m) (hn : n ∈ classes (values F) m) :
    n % u ∈ classes (values F) u := by
  have hm := (mem_range.mp (mem_filter.mp hn).1)
  have hp := Nat.pos_of_dvd_of_pos hu ((Nat.zero_le _).trans_lt hm)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),n,rfl,
    hu.trans (Int.natCast_dvd.mp (dvd_eval hn))⟩

private theorem good (hp : p.Prime) (hc : Certificate F D) (hu : ¬(p : ℤ) ∣ D) :
    (classes (values F) p).card ≤ F.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have hn : F.map φ ≠ 0 := by
    obtain ⟨_,U,V,e⟩ := hc
    intro hz
    have hm := congrArg (Polynomial.map φ) e
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,
      hz,derivative_zero,zero_mul,zero_mul,zero_add,map_C] at hm
    exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp
      (C_injective (hm.symm.trans (map_zero C).symm)))
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans
    ((card_roots' (F.map φ)).trans natDegree_map_le))
  apply card_le_card_of_injOn (fun r : ℕ => (r : ZMod p))
  · intro r hr
    change (r : ZMod p) ∈ (F.map φ).roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    have he := eval_map_apply (p := F) φ (r : ℤ)
    rw [show φ (r : ℤ) = (r : ZMod p) by simp [φ]] at he
    exact he.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_eval hr))
  · intro a ha b hb he
    exact ((ZMod.natCast_eq_natCast_iff a b p).mp he).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

private theorem cancel_power {q a b : ℤ} (hp : Prime q)
    (hd : q^k ∣ a*b) (hu : ¬q^(h+1) ∣ b) : q^(k-h) ∣ a := by
  induction h generalizing k b with
  | zero =>
    rw [zero_add,pow_one] at hu
    exact hp.pow_dvd_of_dvd_mul_right k hu hd
  | succ h ih =>
    by_cases hb : q ∣ b
    · obtain ⟨c,rfl⟩ := hb
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ',mul_left_comm a] at hd
        rw [pow_succ'] at hu
        rw [Nat.add_sub_add_right]
        exact ih ((mul_dvd_mul_iff_left hp.ne_zero).mp hd)
          (fun he => hu (mul_dvd_mul_left q he))
    · exact (pow_dvd_pow q (Nat.sub_le _ _)).trans (hp.pow_dvd_of_dvd_mul_right k hb hd)

/-- Two roots already equal modulo p^(h+1) coincide modulo p^(k-h).
The factor multiplying their difference is the derivative modulo p^(h+1). -/
theorem lift {a b : ℕ} (hp : p.Prime) (hc : Certificate F D)
    (hu : ¬(p : ℤ)^(h+1) ∣ D)
    (ha : a ∈ classes (values F) (p^k)) (hb : b ∈ classes (values F) (p^k))
    (he : a ≡ b [MOD p^(h+1)]) : a ≡ b [MOD p^(k-h)] := by
  by_cases hk : k ≤ h
  · rw [Nat.sub_eq_zero_of_le hk,pow_zero]
    exact Nat.modEq_one
  have ua := dvd_eval ha
  have ub := dvd_eval hb
  rw [Nat.cast_pow] at ua ub
  rw [Nat.modEq_iff_dvd,Nat.cast_pow] at he ⊢
  let z := (b : ℤ) - a
  obtain ⟨c,ec⟩ := F.binom_expansion (a : ℤ) z
  rw [show (a : ℤ)+z = b by dsimp [z]; ring] at ec
  have eq : z * (F.derivative.eval (a : ℤ) + c*z) = F.eval (b : ℤ) - F.eval (a : ℤ) := by
    rw [ec]
    ring
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine cancel_power pp
    (eq.symm ▸ dvd_sub ub ua : (p : ℤ)^k ∣ z * (F.derivative.eval (a : ℤ) + c*z)) ?_
  intro hx
  have hx' := dvd_sub hx (dvd_mul_of_dvd_right (show (p : ℤ)^(h+1) ∣ z from he) c)
  rw [add_sub_cancel_right] at hx'
  obtain ⟨_,U,V,e⟩ := hc
  have he' := congrArg (Polynomial.eval (a : ℤ)) e
  rw [eval_add,eval_mul,eval_mul,eval_C] at he'
  apply hu
  rw [← he']
  exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : h+1 ≤ k)).trans ua) _)
    (dvd_mul_of_dvd_left hx' _)

private theorem trivial_bound (F : ℤ[X]) (m : ℕ) : (classes (values F) m).card ≤ m :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range m)

/-- The first key records the short residue. The other records at most h
base-p digits at the top. Lifting determines all intervening digits. -/
theorem lifts (hp : p.Prime) (hc : Certificate F D)
    (hu : ¬(p : ℤ)^(h+1) ∣ D) (hk : h < k) :
    (classes (values F) (p^k)).card ≤ (classes (values F) (p^(h+1))).card * p^h := by
  have hpos := hp.pos
  let r := p^(k-h)
  have hr : 0 < r := pow_pos hpos _
  have hr' : p^h * r = p^k := by rw [← pow_add,Nat.add_sub_of_le hk.le]
  let key (a : ℕ) := (a % p^(h+1), a / r)
  rw [← card_range (p^h),← card_product]
  apply card_le_card_of_injOn key
  · intro a ha
    refine mem_product.mpr ⟨project (pow_dvd_pow _ hk) ha,mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul hr,hr']
    exact mem_range.mp (mem_filter.mp ha).1
  intro a ha b hb he
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
  have hm : a % r = b % r := lift hp hc hu ha hb e₁
  exact (Nat.div_add_mod a r).symm.trans (by rw [e₂,hm,Nat.div_add_mod])

/-- For a bad prime the bound p^(2h+1) is independent of the modulus exponent. -/
theorem bad (hp : p.Prime) (hc : Certificate F D) (hu : ¬(p : ℤ)^(h+1) ∣ D) :
    (classes (values F) (p^k)).card ≤ p^(2*h+1) := by
  by_cases hk : h < k
  · refine (lifts hp hc hu hk).trans ?_
    rw [show 2*h+1 = h+1+h by omega,pow_add _ (h+1)]
    exact Nat.mul_le_mul_right _ (trivial_bound F _)
  exact (trivial_bound F _).trans (Nat.pow_le_pow_right hp.pos (by omega))

theorem prime_power (hp : p.Prime) (hc : Certificate F D) (hd : 0 < F.natDegree) (hk : 0 < k) :
    (classes (values F) (p^k)).card ≤ F.natDegree * (Nat.gcd (p^k) D.natAbs)^3 := by
  let t := D.natAbs
  have ht : t ≠ 0 := Int.natAbs_ne_zero.mpr hc.1
  let h := t.factorization p
  have hu : ¬(p : ℤ)^(h+1) ∣ D := by
    rw [← Nat.cast_pow, Int.natCast_dvd,hp.pow_dvd_iff_le_factorization ht]
    exact Nat.not_succ_le_self _
  have hpos := hp.pos
  let c := Nat.gcd (p^k) D.natAbs
  have hc' : 0 < c := Nat.gcd_pos_of_pos_left _ (pow_pos hpos k)
  rcases h.eq_zero_or_pos with he|he
  · rw [he] at hu
    have h₀ := lifts hp hc hu hk
    rw [pow_one,pow_zero,mul_one] at h₀
    rw [pow_one] at hu
    exact (h₀.trans (good hp hc hu)).trans (Nat.le_mul_of_pos_right _ (pow_pos hc' _))
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ hd)
  have hdv : p^(min k h) ∣ c := Nat.dvd_gcd (pow_dvd_pow _ (min_le_left ..))
    ((hp.pow_dvd_iff_le_factorization ht).mpr (min_le_right ..))
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.le_of_dvd hc' hdv) 3)
  rw [← pow_mul]
  rcases le_total k h with e|e
  · exact (trivial_bound F _).trans (Nat.pow_le_pow_right hpos (by omega))
  exact (bad hp hc hu).trans (Nat.pow_le_pow_right hpos (by omega))

private theorem coprime_bound (h : m.Coprime n) :
    (classes (values F) (m*n)).card ≤
      (classes (values F) m).card * (classes (values F) n).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun a => (a % m, a % n))
  · intro a ha
    exact mem_product.mpr ⟨project (dvd_mul_right m n) ha,project (dvd_mul_left n m) ha⟩
  intro a ha b hb he
  have hm : a ≡ b [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp (Prod.mk.inj he)
  exact hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

/-- An explicit all-moduli estimate. The entire bad-prime contribution
is bounded by the cube of a single gcd. -/
theorem count (hc : Certificate F D) (hd : 0 < F.natDegree) (m : ℕ) :
    (classes (values F) m).card ≤ F.natDegree^m.primeFactors.card * (m.gcd D.natAbs)^3 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (trivial_bound _ 0).trans (Nat.zero_le _)
  | one => simpa using trivial_bound F 1
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_one]
    exact prime_power hp hc hd hk
  | coprime a b ha hb h ih₁ ih₂ =>
    have hdv : a.gcd D.natAbs * b.gcd D.natAbs ∣ (a*b).gcd D.natAbs := by
      refine Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)) ?_
      exact (Nat.Coprime.of_dvd (Nat.gcd_dvd_left a _)
        (Nat.gcd_dvd_left b _) h).mul_dvd_of_dvd_of_dvd
        (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
    have hpos := Nat.gcd_pos_of_pos_right (a*b) (Int.natAbs_pos.mpr hc.1)
    refine (coprime_bound h).trans ((Nat.mul_le_mul ih₁ ih₂).trans ?_)
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      card_union_of_disjoint h.disjoint_primeFactors,pow_add,mul_mul_mul_comm,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hpos hdv) 3)

end PolynomialRoots
end NumberTheory.Counting.RadicalValues
