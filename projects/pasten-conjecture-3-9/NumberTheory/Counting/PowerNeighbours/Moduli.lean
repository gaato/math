module

public import NumberTheory.Counting.PowerNeighbours.Congruences
public import NumberTheory.Counting.PowerNeighbours.Layers
public import NumberTheory.Counting.Radicals
public import NumberTheory.DivisorBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting intermediate divisors by reciprocal radicals
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open Real UniqueFactorizationMonoid

variable {K m D : ℕ} {σ : ℝ}

/-- The square roots of -1 in the relevant interval. -/
def roots (K m : ℕ) := (Icc 1 (K^2)).filter fun q => m ∣ q^2 + 1

def moduli (K : ℕ) := (Icc 1 (K^4)).filter fun m =>
  radical m ≤ K ∧ K * radical m ≤ m

def middle (K : ℕ) := (moduli K).biUnion (roots K)

def mass (K : ℕ) : ℝ := ∑ m ∈ Icc 1 (K^4), (↑(radical m : ℕ):ℝ)⁻¹

theorem mass_nonneg (K : ℕ) : 0 ≤ mass K := sum_nonneg (fun _ _ => by positivity)

theorem mass_bound (hσ : 0 < σ) : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
    mass K ≤ C * (↑(K^4:ℕ):ℝ)^σ := by
  let S := ∑' n : ℕ, Radicals.weight σ n
  have hs : 1 ≤ S := by
    simpa [Radicals.weight,S] using
      (Radicals.summable hσ).sum_le_tsum {1} (fun n _ => Radicals.nonneg _ _)
  refine ⟨S,by linarith,fun K => ?_⟩
  have he := (Radicals.summable hσ).sum_le_tsum (Icc 1 (K^4))
    (fun n _ => Radicals.nonneg _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (↑(K^4:ℕ):ℝ)^σ))
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn,hx⟩ := mem_Icc.mp hn
  have hp : 0 < n := hn
  have hr := Nat.radical_pos n
  rw [Radicals.weight,one_div,le_inv_mul_iff₀ (by positivity),mul_comm _ ((↑(radical n : ℕ):ℝ)⁻¹),
    ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr hx) hσ.le

private theorem roots_bound_aux (hK : 0 < K) (hm : m ∈ moduli K) :
    (roots K m).card * radical m ≤ m.divisors.card * (3*K) := by
  obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hm
  have hp' : 0 < m := (mem_Icc.mp hp).1
  have hr : (roots K m).card ≤ m.divisors.card * ((2*K^2-1)/m + 1) := by
    apply roots_interval hp'
    · intro q hq
      obtain ⟨hh,hd⟩ := mem_filter.mp hq
      refine ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,?_⟩
      exact Nat.Coprime.of_dvd hd (dvd_pow_self q (by decide : 2 ≠ 0))
        (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
    intro q hq t ht
    have he := Nat.dvd_sub (mem_filter.mp ht).2 (mem_filter.mp hq).2
    simpa [show t^2+1-(q^2+1) = t^2-q^2 by omega] using he
  apply (Nat.mul_le_mul_right _ hr).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have h₃ := (Nat.mul_le_mul_right ((2*K^2-1)/m) h₂).trans (Nat.mul_div_le (2*K^2-1) m)
  apply le_of_mul_le_mul_left _ hK
  nlinarith only [h₃,Nat.sub_le (2*K^2) 1,Nat.mul_le_mul_left K h₁]

theorem middle_bound (hK : 0 < K)
    (hD : ∀ n : ℕ, 0 < n → n ≤ K^4 → n.divisors.card ≤ D) :
    ((middle K).card:ℝ) ≤ D * (3*K) * mass K := by
  unfold middle
  apply (Nat.cast_le.mpr (card_biUnion_le ..)).trans
  rw [Nat.cast_sum,mass,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show moduli K ⊆ Icc 1 (K^4) from filter_subset ..)
    (f := fun m => (D:ℝ)*(3*K)*(↑(radical m : ℕ):ℝ)⁻¹) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro m hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
  have := Nat.radical_pos m
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast (roots_bound_aux hK hm).trans (Nat.mul_le_mul_right _ (hD m hl hu))

end NumberTheory.Counting.PowerNeighbours
