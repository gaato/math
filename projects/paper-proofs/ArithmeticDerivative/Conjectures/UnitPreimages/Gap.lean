module

public import ArithmeticDerivative.Conjectures.UnitPreimages.Basic
import Mathlib.Tactic.Linarith

/-!
# A gap between one prime self-power and several

In the borderline case of 59 primes, deleting a numerator prime bounds it
from above. Inserting any denominator prime bounds it from below. These two
bounds contradict the size of the denominator forced by its exponents.
-/

public section
namespace ArithmeticDerivative.UnitPreimages

open NumberTheory
open Finset

variable {n d k p : ℕ} {s : Finset ℕ}

theorem sum_insert_prime (hp : p ∉ s) :
    S (insert p s) = 1 / (p : ℚ) + S s := by
  simp only [S, sum_insert hp]

theorem sum_le_of_missing (hs : PrimeSet s) (hp : p.Prime) (hm : p ∉ s)
    {b : ℕ} (hb : 0 < b) (hc : s.card + 1 ≤ (primesBelow b).card) :
    1 / (p : ℚ) + S s ≤ S (primesBelow b) := by
  have hi : PrimeSet (insert p s) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | h
    · exact hp
    · exact hs r h
  rw [← sum_insert_prime hm]
  exact hi.sum_le_prefix hb (by rwa [card_insert_of_notMem hm])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem upper58 : S (primesBelow 272) < 2 - 1/1000 := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem upper60 :
    (primesBelow 282).card = 60 ∧ S (primesBelow 282) < 2 + 1/100 := by
  decide +kernel

private theorem small_factors (hs : PrimeSet s) (hc : s.card ≤ 59) (h : 2 < S s)
    (p : ℕ) (hp : p ∈ s) : p ≤ 1000 := by
  have ht : PrimeSet (s.erase p) := fun r hr => hs r (mem_erase.mp hr).2
  have hb := (ht.sum_le_prefix (n := 272) (by decide)
    (by rw [first58.1, card_erase_of_mem hp]; omega)).trans_lt upper58
  have he := sum_insert_prime (notMem_erase p s)
  rw [insert_erase hp] at he
  by_contra! hlarge
  have hx : 1 / (p : ℚ) ≤ 1/1000 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hlarge.le)
  linarith

namespace Solution
variable (w : Solution n d k)
include w

/-- A denominator with more than one block requires at least 60 distinct
numerator primes, even if the blocks are powers of the same prime. -/
theorem sixty (hk : 2 ≤ k) : 60 ≤ n.primeFactors.card := by
  by_contra! hsmall
  have hs := primeSet_factors n
  have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have h := hk'.trans_lt w.slope_lt
  have hn : n ≤ 1000^59 := by
    calc
      n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree w.numerator_squarefree).symm
      _ ≤ 1000^n.primeFactors.card := prod_le_pow_card _ _ _ (small_factors hs (by omega) h)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd w.hd.ne'
  have hpn : p ∉ n.primeFactors :=
    fun hm => (hp.coprime_iff_not_dvd.mp (w.coprime.of_dvd_left
      (Nat.dvd_of_mem_primeFactors hm))) hpd
  have hb := (sum_le_of_missing hs hp hpn (b := 282) (by decide)
    (by rw [upper60.1]; omega)).trans_lt upper60.2
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hbig : 100 ≤ p := by
    by_contra! hlt
    have hx : (1 : ℚ)/100 ≤ 1/p :=
      div_le_div_of_nonneg_left zero_le_one hpq (by exact_mod_cast hlt.le)
    linarith
  have hd₀ : d ≠ 0 := (Nat.zero_lt_of_lt w.hd).ne'
  have hd : 100^100 ≤ d := by
    have he := Nat.le_of_dvd (hp.factorization_pos_of_dvd hd₀ hpd)
      (w.denominator_structure.exponent hp)
    calc
      _ ≤ p^100 := Nat.pow_le_pow_left hbig _
      _ ≤ p^p := Nat.pow_le_pow_right hp.pos hbig
      _ ≤ d := Nat.le_of_dvd (Nat.zero_lt_of_lt w.hd) ((hp.pow_dvd_iff_le_factorization hd₀).mpr he)
  have hdlt : d < n := by
    rw [w.reciprocal_sum] at hb
    have hq : (d : ℚ) / n < 1 := by linarith [show 0 < (1:ℚ)/p by positivity]
    have he := (div_lt_iff₀ (by exact_mod_cast w.hn : (0 : ℚ) < n)).mp hq
    rw [one_mul] at he
    exact_mod_cast he
  exact (not_le_of_gt (by decide +kernel : (1000 : ℕ)^59 < 100^100))
    (hd.trans (hdlt.le.trans hn))

theorem one_of_lt_sixty (hc : n.primeFactors.card < 60) : k = 1 := by
  have := w.positive
  by_contra h
  exact hc.not_ge (w.sixty (by omega))

end Solution
end ArithmeticDerivative.UnitPreimages
