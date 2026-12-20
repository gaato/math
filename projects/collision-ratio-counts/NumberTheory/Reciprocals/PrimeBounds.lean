module

public import NumberTheory.PrimeSets

/-!
# Exact bounds from the smallest primes

Replacing a prime in an initial segment by a larger one can only decrease
the reciprocal sum and increase the product. The two numerical certificates
are reduced by the Lean kernel, including the primality checks.
-/

@[expose] public section
namespace NumberTheory
open Finset

def primesBelow (n : ℕ) := (range n).filter Nat.Prime

theorem mem_primesBelow {p n : ℕ} : p ∈ primesBelow n ↔ p < n ∧ p.Prime := by
  simp [primesBelow]

theorem PrimeSet.le_of_mem_sdiff {s : Finset ℕ} {p n : ℕ} (hs : PrimeSet s)
    (h : p ∈ s \ primesBelow n) : n ≤ p := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp h
  exact le_of_not_gt fun hlt => hn (mem_primesBelow.mpr ⟨hlt, hs p hp⟩)

theorem PrimeSet.sum_le_prefix {s : Finset ℕ} {n : ℕ} (hs : PrimeSet s) (hn : 0 < n)
    (hc : s.card ≤ (primesBelow n).card) : S s ≤ S (primesBelow n) := by
  let t := primesBelow n
  unfold S
  rw [← sum_inter_add_sum_sdiff s t, ← sum_inter_add_sum_sdiff t s, inter_comm s t]
  apply add_le_add_right
  calc
    _ ≤ (s \ t).card • ((1 : ℚ) / n) := by
      apply sum_le_card_nsmul
      intro p hp
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast hs.le_of_mem_sdiff hp)
    _ ≤ (t \ s).card • ((1 : ℚ) / n) :=
      nsmul_le_nsmul_left (by positivity) (card_sdiff_le_card_sdiff_iff.mpr hc)
    _ ≤ _ := by
      apply card_nsmul_le_sum
      intro p hp
      obtain ⟨hlt, hprime⟩ := mem_primesBelow.mp (mem_sdiff.mp hp).1
      exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hprime.pos)
        (by exact_mod_cast hlt.le)

theorem PrimeSet.prod_ge_prefix {s : Finset ℕ} {n : ℕ} (hs : PrimeSet s) (hn : 0 < n)
    (hc : (primesBelow n).card ≤ s.card) : (∏ p ∈ primesBelow n, p) ≤ ∏ p ∈ s, p := by
  let t := primesBelow n
  rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ n ^ (t \ s).card :=
      prod_le_pow_card _ _ _ fun _ hp => (mem_primesBelow.mp (mem_sdiff.mp hp).1).1.le
    _ ≤ n ^ (s \ t).card := Nat.pow_le_pow_right hn (card_sdiff_le_card_sdiff_iff.mpr hc)
    _ ≤ _ := pow_card_le_prod _ _ _ fun _ hp => hs.le_of_mem_sdiff hp

set_option maxRecDepth 3500 in
set_option maxHeartbeats 900000 in
theorem first58 : (primesBelow 272).card = 58 ∧ S (primesBelow 272) < 2 := by
  decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 900000 in
theorem first59 : (primesBelow 278).card = 59 ∧
    8 * 10 ^ 112 < ∏ p ∈ primesBelow 278, p := by
  decide +kernel

end NumberTheory
