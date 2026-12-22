module

public import NumberTheory.Reciprocals.Congruences
public import NumberTheory.Reciprocals.Pairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exceptional Giuga numbers and simultaneous completions
-/

@[expose] public section
namespace NumberTheory

open Finset

theorem Giuga.large {n : ℕ} (h : Giuga n) (hne : S n.primeFactors ≠ 1 + 1 / n) :
    59 ≤ n.primeFactors.card ∧ 8 * 10^112 < n := by
  have ht : PrimeCongruences 0 1 n := h.2.2
  have hs := ht.squarefree (by decide)
  have he : reciprocalNumerator n ≡ 1 [MOD n] :=
    (squarefree_modEq hs).mpr fun p hp hd => (reciprocalNumerator_modEq hp hd).trans (h.2.2 p hp hd)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1.ne'
  have hm := hp.mem_primeFactors hd hs.ne_zero
  have h₀ : 1 < n/p := by
    have hl := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd) hp.pos
    by_contra! hu
    have hn := Nat.div_mul_cancel hd
    rw [show n/p=1 by omega,one_mul] at hn
    exact h.2.1 (hn ▸ hp)
  have hb : 1 < reciprocalNumerator n := h₀.trans_le
    (single_le_sum (f := fun r => n/r) (fun _ _ => Nat.zero_le _) hm)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hb.le).mp he.symm
  have hp0 : 0 < (n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hu : 2 ≤ a := by
    by_contra! hu
    have hh : reciprocalNumerator n = n+1 := by
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> simp at ha <;> omega
    apply hne
    apply mul_left_cancel₀ hp0.ne'
    rw [← cast_reciprocalNumerator,hh]
    push_cast
    field_simp
  have hh : 2 ≤ S n.primeFactors := by
    apply le_of_mul_le_mul_left _ hp0
    rw [← cast_reciprocalNumerator]
    exact_mod_cast (show n * 2 ≤ reciprocalNumerator n by have := Nat.mul_le_mul_left n hu; omega)
  have hcard : 59 ≤ n.primeFactors.card := by
    by_contra! hl
    exact ((primeSet_factors n).sum_lt_two (by omega)).not_ge hh
  have hprod := (primeSet_factors n).prod_gt hcard
  exact ⟨hcard,by rwa [Nat.prod_primeFactors_of_squarefree hs] at hprod⟩

variable {m p q : ℕ}

/-- Simultaneous completions force twin primes. The proof uses only the
two systems of congruences at the primes of the common cofactor. -/
theorem twin_completions (hm : 1 < m) (hp : p.Prime) (hq : q.Prime) :
    Giuga (m*p) ∧ PrimaryPseudoperfect (m*q) ↔
    PrimaryPseudoperfect m ∧ p+1 = m ∧ q = m+1 := by
  have hm' : 0 < m := by omega
  constructor
  · rintro ⟨h,g⟩
    have ht : PrimeCongruences 0 1 (m*p) := h.2.2
    obtain ⟨_,hs,_⟩ := Nat.squarefree_mul_iff.mp (ht.squarefree (by decide))
    have hq' := (Nat.squarefree_mul_iff.mp g.2.1).1
    have h₁ := h.2.2 p hp (dvd_mul_left ..)
    have h₂ := primary_congruences g q hq (dvd_mul_left ..)
    rw [Nat.mul_div_cancel _ hp.pos] at h₁
    rw [Nat.mul_div_cancel _ hq.pos,Nat.modEq_zero_iff_dvd] at h₂
    have h₃ : p+q ≡ 0 [MOD m] := by
      apply (squarefree_modEq hs).mpr
      intro r hr hd
      have h₄ := h.2.2 r hr (dvd_mul_of_dvd_left hd p)
      have h₅ := primary_congruences g r hr (dvd_mul_of_dvd_left hd q)
      rw [Nat.mul_div_right_comm hd] at h₄ h₅
      have hc : r.Coprime (m/r) := hr.coprime_iff_not_dvd.mpr
        (fun hdiv => Nat.squarefree_iff_prime_squarefree.mp hs r hr
          ((Nat.dvd_div_iff_mul_dvd hd).mp hdiv))
      apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      rw [mul_add,mul_zero,add_comm]
      exact (h₄.add_left _).trans h₅
    have h₄ := (Nat.modEq_iff_dvd' hm.le).mp h₁.symm
    have hl := Nat.le_of_dvd (by omega : 0 < m-1) h₄
    have hr := Nat.le_of_dvd (Nat.succ_pos m) h₂
    have hsum : p+q = 2*m := by
      obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp h₃
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      rcases lt_trichotomy k 1 with hlt|h1|hgt
      · rw [show k=0 by omega,mul_zero] at hk
        omega
      · rw [h1,mul_one] at hk
        have h₆ : p ∣ q-1 := by
          rw [← Nat.dvd_add_right (dvd_refl p),show p+(q-1) = m-1 by omega]
          exact h₄
        have h₇ : q ∣ p+1 := by
          rw [← Nat.dvd_add_right (dvd_refl q),show q+(p+1) = m+1 by omega]
          exact h₂
        have := Nat.le_of_dvd (by omega : 0 < q-1) h₆
        have := Nat.le_of_dvd (Nat.succ_pos p) h₇
        have := hp.eq_two_or_odd
        have := hq.eq_two_or_odd
        have he : m = 5 := by omega
        have hq3 : q = 3 := by omega
        have hf := primary_congruences g m (by rw [he]; decide) (dvd_mul_right ..)
        rw [he,hq3] at hf
        exact False.elim ((by decide : ¬ (5*3)/5+1 ≡ 0 [MOD 5]) hf)
      have := Nat.mul_le_mul_left m (show 2 ≤ k by omega)
      omega
    have he := (primary_iff_numerator.mp g).2
    rw [reciprocalNumerator_mul_prime hm' hq hq'] at he
    have hw : reciprocalNumerator m + 1 = m := by
      apply Nat.eq_of_mul_eq_mul_right hq.pos
      rw [add_mul,one_mul]
      omega
    exact ⟨primary_iff_numerator.mpr ⟨hm,hw⟩,by omega,by omega⟩
  rintro ⟨h,hp',hq'⟩
  have hcp : m.Coprime p := by rw [← hp']; simp
  have hcq : m.Coprime q := by rw [hq']; simp
  have ha := (primary_iff_numerator.mp h).2
  have he : reciprocalNumerator (m*p) = m*p+1 := by
    rw [reciprocalNumerator_mul_prime hm' hp hcp]
    have ht := congrArg (· * p) ha
    rw [add_mul,one_mul] at ht
    omega
  refine ⟨⟨one_lt_mul_of_lt_of_le hm hp.one_lt.le,
    Nat.not_prime_mul hm.ne' hp.ne_one,?_⟩,primary_iff_numerator.mpr
      ⟨one_lt_mul_of_lt_of_le hm hq.one_lt.le,?_⟩⟩
  · intro r hr hd
    apply (reciprocalNumerator_modEq hr hd).symm.trans
    rw [he]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [reciprocalNumerator_mul_prime hm' hq hcq]
  have ht := congrArg (· * q) ha
  rw [add_mul,one_mul] at ht
  omega

end NumberTheory
