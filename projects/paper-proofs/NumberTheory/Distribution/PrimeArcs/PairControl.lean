module

public import NumberTheory.Distribution.PrimeArcs.PairProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict gain at three

For at least half the choices at the larger primes the two background
scores lie in a fixed bounded interval. Prescribing a suitable valuation
at two then places the two endpoints on opposite sides of the threshold.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Real Finset

theorem capped_nonneg (s : Finset ℕ) (E : ℕ → ℕ) (n : ℕ) : 0 ≤ cappedSum s E n :=
  sum_nonneg fun _ _ => by positivity

private theorem large_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N d : ℕ},
      (∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) → (∀ p ∈ s, p.Coprime d) →
      (∀ p ∈ s, E p ≤ N) → ∀ b : ℕ,
      avg (period N s) (fun n => cappedSum s E (d*n+b)) ≤ C := by
  obtain ⟨C,hC,h⟩ := large_primes_moment
  have hl : 0 < log 16 := log_pos (by norm_num)
  refine ⟨C/(2*log 16),by positivity,?_⟩
  intro s E N d hs hd he b
  rw [le_div_iff₀ (by positivity),← avg_mul]
  refine le_trans (avg_mono fun i => ?_) (h hs hd he b b)
  exact le_trans (by ring_nf; linarith) (add_one_le_exp _)

def typical (D : ℕ) (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (n : ℕ) : Prop :=
  |localSum β s E true n| ≤ D ∧ |localSum β s E true (n+1)| ≤ D

theorem typical_mass :
    ∃ D : ℕ, ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N : ℕ} {β : ℝ},
      (∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) → (∀ p ∈ s, E p ≤ N) → 0 ≤ β → β ≤ 1 →
      1/2 ≤ avg (period N s) (fun n => bit (typical D β s E n)) := by
  obtain ⟨C,hC,h⟩ := large_mean
  obtain ⟨D,hD⟩ := exists_nat_gt (8*C)
  refine ⟨D,?_⟩
  intro s E N β hs he hβ hβ'
  have hd : ∀ p ∈ s, p.Coprime 2 := fun p hp =>
    (Nat.coprime_primes (hs p hp).1 Nat.prime_two).mpr (by have := (hs p hp).2; omega)
  have h₁ (i : ℕ) : avg (period N s) (fun n => cappedSum s E (n+i)) ≤ C := by
    simpa only [one_mul] using h hs (fun p _ => Nat.coprime_one_right p) he i
  have h₂ := h hs hd he
  let W := fun n => cappedSum s E (n+1) + cappedSum s E (2*n+3) +
    (cappedSum s E (n+2) + cappedSum s E (2*n+5))
  have hw : avg (period N s) W ≤ 4*C := by
    unfold W
    rw [avg_add,avg_add,avg_add]
    linarith only [h₁ 1,h₁ 2,h₂ 3,h₂ 5]
  have hb (n) : |localSum β s E true n| ≤
      cappedSum s E (n+1) + cappedSum s E (2*n+3) := by
    rw [sum_eq,offset,ite_eq_left rfl]
    have hi := capped_nonneg s E (2*n+3)
    have hj := capped_nonneg s E (n+1)
    exact abs_le.mpr ⟨by linarith only [mul_le_of_le_one_left hi hβ',hj],
      by linarith only [mul_nonneg hβ hi,hi]⟩
  have hm (n) : 0 ≤ W n :=
    add_nonneg (add_nonneg (capped_nonneg ..) (capped_nonneg ..))
      (add_nonneg (capped_nonneg ..) (capped_nonneg ..))
  have ha (n) : (D:ℝ) ≤ W n + bit (typical D β s E n) * D := by
    by_cases ht : typical D β s E n
    · rw [bit_yes ht,one_mul]
      exact le_add_of_nonneg_left (hm n)
    rw [bit_no ht,zero_mul,add_zero]
    apply le_of_not_gt
    intro hlt
    refine ht ⟨(hb n).trans ((le_add_of_nonneg_right
      (add_nonneg (capped_nonneg ..) (capped_nonneg ..))).trans hlt.le),?_⟩
    have hn := hb (n+1)
    rw [show 2*(n+1)+3 = 2*n+5 by omega] at hn
    exact hn.trans ((le_add_of_nonneg_left
      (add_nonneg (capped_nonneg ..) (capped_nonneg ..))).trans hlt.le)
  have hu := avg_mono (P := period N s) ha
  rw [avg_const (period_pos _ (fun p hp => (hs p hp).1)),avg_add,avg_mul] at hu
  apply (mul_le_mul_iff_left₀ (show 0 < (D:ℝ) by linarith)).mp
  linarith only [hu,hw,hD]

variable {N D L m : ℕ} {E : ℕ → ℕ} {s : Finset ℕ} {β T : ℝ}

theorem strict_odd (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) (he : ∀ p ∈ s, E p ≤ N)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hD : 1/2 ≤ avg (period N s) (fun n => bit (typical D β s E n)))
    (hm : 3*(D+2) ≤ m) (hm' : 3*(2*(D:ℝ)+3) < β*m)
    (hl : D+1 ≤ L) (ht : (L:ℝ) ≤ T) (hu : T ≤ L+2)
    (he₃ : E 3 ≤ N) (hd : 3*L+m ≤ E 3) :
    (1/2) * (1/(3:ℝ)^(3*L+m)) ≤
      avg (period N (insert 3 s)) (experiment β (insert 3 s) E (-T) (L+D+3-T) true) -
      avg (period N (insert 3 s)) (experiment β (insert 3 s) E (-T) (L+D+3-T) false) := by
  have hn : 3 ∉ s := fun h => (by decide : ¬5 ≤ 3) (hs 3 h).2
  have hp p (h : p ∈ s) : Nat.Prime p ∧ 3 ≤ p := ⟨(hs p h).1,by have := (hs p h).2; omega⟩
  refine le_trans (mul_le_mul_of_nonneg_right hD (by positivity)) ?_
  rw [← avg_mul]
  refine le_trans (avg_mono ?_) (swap_last (fun p h => (hp p h).1) he Nat.prime_three hn he₃
    (-T) (L+D+3-T) (swap_all hp he hβ.le))
  intro n
  by_cases h : typical D β s E n
  · rw [bit_yes h,one_mul]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h.1
    obtain ⟨h₃,h₄⟩ := abs_le.mp h.2
    have hl' : (D:ℝ)+1 ≤ L := by exact_mod_cast hl
    have hm₀ : 3*((D:ℝ)+2) ≤ m := by exact_mod_cast hm
    apply swap_strict hd he₃ hβ.le
    · linarith
    · linarith
    · push_cast
      linarith
    · push_cast
      linarith only [hm',ht,h₄,mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) L)]
  rw [bit_no h,zero_mul]
  exact sub_nonneg.mpr (swap Nat.prime_three le_rfl hβ.le he₃ _ _)

end NumberTheory.Distribution.PrimeArcs.Pair
