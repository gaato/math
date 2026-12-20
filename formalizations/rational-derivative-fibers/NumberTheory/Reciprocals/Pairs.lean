module

public import NumberTheory.Reciprocals.Numerator
public import NumberTheory.Reciprocals.PrimeBounds
import Mathlib.Tactic.Linarith

/-!
# Prime sets with mutually reciprocal sums
-/

@[expose] public section
namespace NumberTheory

open Finset

theorem PrimeSet.union {s t : Finset ℕ} (hs : PrimeSet s) (ht : PrimeSet t) :
    PrimeSet (s ∪ t) := by
  intro p hp
  exact (mem_union.mp hp).elim (hs p) (ht p)

theorem PrimeSet.sum_lt_two {s : Finset ℕ} (hs : PrimeSet s) (hc : s.card ≤ 58) :
    S s < 2 :=
  lt_of_le_of_lt (hs.sum_le_prefix (n := 272) (by decide) (by rwa [first58.1])) first58.2

theorem PrimeSet.prod_gt {s : Finset ℕ} (hs : PrimeSet s) (hc : 59 ≤ s.card) :
    8 * 10 ^ 112 < ∏ p ∈ s, p :=
  lt_of_lt_of_le first59.2 (hs.prod_ge_prefix (n := 278) (by decide) (by rwa [first59.1]))

theorem S_nonneg (s : Finset ℕ) : 0 ≤ S s :=
  sum_nonneg fun _ _ => by positivity

theorem ReciprocalPair.symm {s t : Finset ℕ} (h : ReciprocalPair s t) : ReciprocalPair t s :=
  ⟨h.2.1,h.1,by rw [mul_comm,h.2.2]⟩

theorem ReciprocalPair.cross {s t : Finset ℕ} (h : ReciprocalPair s t) :
    reciprocalNumerator (∏ p ∈ s,p) = ∏ q ∈ t,q := by
  let m := ∏ p ∈ s,p
  let n := ∏ q ∈ t,q
  have he : reciprocalNumerator m * reciprocalNumerator n = m*n := by
    apply Nat.cast_injective (R := ℚ)
    unfold m n
    rw [Nat.cast_mul,Nat.cast_mul,h.1.scaled_prod,h.2.1.scaled_prod,mul_mul_mul_comm,h.2.2,mul_one]
  have cm := coprime_reciprocalNumerator h.1.squarefree_prod
  have cn := coprime_reciprocalNumerator h.2.1.squarefree_prod
  exact Nat.dvd_antisymm
    (cm.symm.dvd_of_dvd_mul_left (he ▸ Nat.dvd_mul_right (reciprocalNumerator m) (reciprocalNumerator n)))
    (cn.dvd_of_dvd_mul_right (he.symm ▸ Nat.dvd_mul_left n m))

theorem ReciprocalPair.disjoint {s t : Finset ℕ} (h : ReciprocalPair s t) : Disjoint s t := by
  have hc := coprime_reciprocalNumerator h.1.squarefree_prod
  rw [h.cross] at hc
  simpa only [Nat.primeFactors_prod h.1, Nat.primeFactors_prod h.2.1] using hc.disjoint_primeFactors

theorem ReciprocalPair.two_le_sum {s t : Finset ℕ} (h : ReciprocalPair s t) :
    2 ≤ S (s ∪ t) := by
  unfold S
  rw [sum_union h.disjoint]
  change 2 ≤ S s + S t
  have hsq : 4 ≤ (S s + S t) ^ 2 := by nlinarith [h.2.2, sq_nonneg (S s - S t)]
  nlinarith [S_nonneg s, S_nonneg t]

theorem ReciprocalPair.card_bound {s t : Finset ℕ} (h : ReciprocalPair s t) :
    59 ≤ (s ∪ t).card := by
  by_contra! hc
  exact (not_lt_of_ge h.two_le_sum) ((h.1.union h.2.1).sum_lt_two (by omega))

theorem ReciprocalPair.product_bound {s t : Finset ℕ} (h : ReciprocalPair s t) :
    8 * 10 ^ 112 < (∏ p ∈ s,p) * (∏ q ∈ t,q) := by
  rw [← prod_union h.disjoint]
  exact (h.1.union h.2.1).prod_gt h.card_bound

theorem ReciprocalPair.entry_bound {s t : Finset ℕ} (h : ReciprocalPair s t) :
    2 * 10 ^ 56 < ∏ p ∈ s,p := by
  by_cases hc : 59 ≤ s.card
  · exact lt_trans (by decide) (h.1.prod_gt hc)
  have hlt := h.1.sum_lt_two (by omega)
  let m := ∏ p ∈ s,p
  let n := ∏ q ∈ t,q
  have hm : 0 < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h.1.squarefree_prod.ne_zero
  have hl : n < m*2 := by
    have he := mul_lt_mul_of_pos_left hlt hm
    unfold m at he
    rw [← h.1.scaled_prod,h.cross] at he
    exact_mod_cast he
  by_contra! hsmall
  have hnn : n ≤ 2 * 10 ^ 56 * 2 := hl.le.trans (Nat.mul_le_mul_right _ hsmall)
  exact (not_le_of_gt h.product_bound) ((Nat.mul_le_mul hsmall hnn).trans (by decide))

end NumberTheory
