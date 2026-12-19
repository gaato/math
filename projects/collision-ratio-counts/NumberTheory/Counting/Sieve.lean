module

public import NumberTheory.Counting.Squarefree
import NumberTheory.Distribution.Density
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided elementary bounds for the two-residue sieve

The upper bound follows by removing multiples of one prime at a time
from a harmonic sum. The lower bound uses only squarefree products and
a telescoping correction factor. Neither estimate uses a prime number
theorem.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting

open Real Finset Distribution

variable {Y : ℕ} {s : Finset ℕ}

private def sifted (s : Finset ℕ) (Y : ℕ) :=
  ∑ n ∈ Ioc 0 Y, (if ∀ p ∈ s, ¬p ∣ n then (n:ℝ)⁻¹ else 0)

private theorem sifted_lower (Y : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    H Y * (∏ p ∈ s, (1-(p:ℝ)⁻¹)) ≤ sifted s Y := by
  induction s using Finset.induction_on with
  | empty => simp [sifted,H]
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self ..)
    have hn := h.pos
    specialize ih (fun q hq => hs q (mem_insert_of_mem hq))
    let f := fun n : ℕ => if ∀ q ∈ s, ¬q ∣ n then (n:ℝ)⁻¹ else 0
    have hf (i : ℕ) : f (i*p) ≤ f i * (p:ℝ)⁻¹ := by
      unfold f
      split_ifs with hi hi'
      · rw [Nat.cast_mul,mul_inv]
      · exact (hi' (fun q hq hd => hi q hq (dvd_mul_of_dvd_left hd _))).elim
      all_goals positivity
    have hl : (∑ n ∈ Ioc 0 Y with p ∣ n, f n) ≤ sifted s Y * (p:ℝ)⁻¹ := by
      rw [sum_multiples hn,Nat.floor_div_eq_div,sifted,sum_mul]
      apply (sum_le_sum (fun i _ => hf i)).trans
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self Y p))
      intro i _ _
      unfold f
      split <;> positivity
    have he : sifted (insert p s) Y + (∑ n ∈ Ioc 0 Y with p ∣ n, f n) = sifted s Y := by
      rw [sifted,sifted,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hpn : p ∣ n <;> simp [hpn,f]
    have hm : 0 ≤ 1-(p:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast h.one_le))
    rw [prod_insert hp,mul_left_comm,mul_comm (1-_)]
    apply (mul_le_mul_of_nonneg_right ih hm).trans
    linarith only [hl,he]

/-- Sieve out all primes up to Y. Only 1 survives. -/
theorem prime_product_upper (Y : ℕ) :
    log ↑(Y+1 : ℕ) * (∏ p ∈ primesBelow (Y+1), (1-(p:ℝ)⁻¹)) ≤ 1 := by
  have hp : ∀ p ∈ primesBelow (Y+1), Nat.Prime p := fun p h => (mem_primesBelow.mp h).2
  have h := sifted_lower Y hp
  have hn : 0 ≤ ∏ p ∈ primesBelow (Y+1), (1-(p:ℝ)⁻¹) :=
    prod_nonneg fun p he => sub_nonneg.mpr
      (inv_le_one_of_one_le₀ (by exact_mod_cast (hp p he).one_le))
  have hl : log ↑(Y+1 : ℕ) ≤ H Y := by
    have he : Icc 1 Y = Ioc 0 Y := by ext; simp; omega
    simpa only [H,harmonic_eq_sum_Icc,he,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using log_add_one_le_harmonic Y
  apply (mul_le_mul_of_nonneg_right hl hn).trans
  apply h.trans
  rw [sifted]
  by_cases hy : Y = 0
  · simp [hy]
  rw [sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨one_pos,by omega⟩)]
  · split <;> simp
  intro n hn hne
  obtain ⟨hn,hY⟩ := mem_Ioc.mp hn
  have hpn := Nat.minFac_prime hne
  have hpY := Nat.le_of_dvd hn (Nat.minFac_dvd n)
  apply ite_eq_right
  intro hu
  exact hu n.minFac (mem_primesBelow.mpr ⟨by omega,hpn⟩) (Nat.minFac_dvd n)

private theorem correction (n : ℕ) :
    (∏ i ∈ Ico 3 (n+3), (1-4/(i:ℝ)^2)) =
      ((n:ℝ)+3)*(n+4)/(6*(n+1)*(n+2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ+3 = n+3+1 by omega,prod_Ico_succ_top (by omega),ih]
    push_cast
    field_simp
    ring

private theorem correction_lower (hs : s ⊆ Ico 3 Y) :
    1/6 ≤ ∏ p ∈ s, (1-4/(p:ℝ)^2) := by
  have ht : s ⊆ Ico 3 (Y+3) := hs.trans (Ico_subset_Ico_right (by omega))
  apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ ht ?_
    (fun _ _ _ => sub_le_self _ (by positivity)))
  · rw [correction,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) Y]
  intro i hi
  have hi' : (3:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
  have hh : 0 < (i:ℝ) := by linarith
  rw [sub_nonneg,div_le_one (by positivity)]
  nlinarith

/-- The proportion of residue classes avoiding two adjacent values
at every odd prime strictly below Y. -/
def pairProduct (Y : ℕ) :=
  ∏ p ∈ (primesBelow Y).erase 2, (1-2/(p:ℝ))

private theorem odd_size {p : ℕ} (h : p ∈ (primesBelow Y).erase 2) : 3 ≤ p := by
  obtain ⟨h₂,hp⟩ := mem_erase.mp h
  have := (mem_primesBelow.mp hp).2.two_le
  omega

private theorem nonneg {p : ℕ} (h : p ∈ (primesBelow Y).erase 2) : 0 ≤ 1-2/(p:ℝ) := by
  have : (3:ℝ) ≤ p := by exact_mod_cast odd_size h
  apply sub_nonneg.mpr
  apply (div_le_one (by linarith : 0 < (p:ℝ))).mpr
  linarith

theorem pair_product_lower (hy : 1 < Y) :
    1 ≤ 6 * (2+8*log Y)^2 * pairProduct Y := by
  have hs : (primesBelow Y).erase 2 ⊆ Ico 3 Y := fun p h =>
    mem_Ico.mpr ⟨odd_size h,(mem_primesBelow.mp (mem_erase.mp h).2).1⟩
  have hh := squarefree_product_le (erase_subset 2 (primesBelow Y)) hy
  have ht : 0 ≤ ∏ p ∈ (primesBelow Y).erase 2, ((p:ℝ)⁻¹+1) :=
    prod_nonneg fun _ _ => by positivity
  have hp : 0 ≤ pairProduct Y := prod_nonneg fun _ h => nonneg h
  rw [mul_assoc,← div_le_iff₀' (by norm_num : (0:ℝ)<6)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hh 2) hp)
  rw [pairProduct,← prod_pow,← prod_mul_distrib]
  apply (correction_lower hs).trans
  refine prod_le_prod₀ (fun p h => ?_) (fun p h => ?_)
  · have : (3:ℝ) ≤ p := by exact_mod_cast odd_size h
    rw [sub_nonneg,div_le_one (sq_pos_of_pos (by linarith))]
    nlinarith
  have hl : 0 ≤ (p:ℝ)⁻¹^2 * (1-2/(p:ℝ)) := mul_nonneg (sq_nonneg _) (nonneg h)
  convert le_add_of_nonneg_right hl using 1
  ring

theorem pair_product_upper (hy : 2 < Y) :
    (log Y)^2 * pairProduct Y ≤ 4 := by
  have h₁ : 2 ∈ primesBelow Y := mem_primesBelow.mpr ⟨hy,Nat.prime_two⟩
  have h := prime_product_upper (Y-1)
  rw [Nat.sub_add_cancel (by omega),← mul_prod_erase _ _ h₁,Nat.cast_ofNat] at h
  let P := ∏ p ∈ (primesBelow Y).erase 2, (1-(p:ℝ)⁻¹)
  have hp : 0 ≤ P := by
    refine prod_nonneg fun p he => sub_nonneg.mpr (inv_le_one_of_one_le₀ ?_)
    exact_mod_cast (show 1 ≤ p from le_trans (by decide) (odd_size he))
  have h₂ : log Y * P ≤ 2 := by unfold P; linarith only [h]
  have h₃ : pairProduct Y ≤ P^2 := by
    unfold P
    rw [pairProduct,← prod_pow]
    refine prod_le_prod₀ (fun p he => nonneg he) (fun p _ => ?_)
    rw [div_eq_mul_inv]
    nlinarith only [sq_nonneg (p:ℝ)⁻¹]
  apply (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (log_natCast_nonneg Y) hp) h₂ 2).trans_eq (by norm_num)

end NumberTheory.Counting
