module

public import NumberTheory.Distribution.PrimeArcs.MomentProduct
public import NumberTheory.Distribution.PrimeArcs.Reindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential moments after prescribing a progression

If the step contains p^h exactly, the valuation on a progression
either stays below h or the excess has the original geometric law.
The bound does not depend on the step or the residue.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {N p d h e : ℕ} {s : Finset ℕ} {E F : ℕ → ℕ}

def excess (s : Finset ℕ) (E F : ℕ → ℕ) (n : ℕ) :=
  ∑ p ∈ s, (↑(cap (E p) p n - F p) : ℝ) / p

def Exact (d p h : ℕ) : Prop := ∃ u : ℕ, d = p^h*u ∧ p.Coprime u

theorem cap_sub_le (hp : 0 < p) (e h u b n : ℕ) :
    cap e p (p^h*u*n+b) - h ≤ cap e p (u*n+b/p^h) := by
  let l := cap e p (p^h*u*n+b)
  by_cases hl : l ≤ h
  · exact (Nat.sub_eq_zero_of_le hl).trans_le (Nat.zero_le _)
  have hd : p^l ∣ p^h*u*n+b := cap_dvd ..
  have hd' : p^h ∣ b :=
    (Nat.dvd_add_iff_right ((dvd_mul_right (p^h) u).mul_right n)).mpr
      ((Nat.pow_dvd_pow p (by omega : h ≤ l)).trans hd)
  refine (le_cap ((Nat.sub_le _ _).trans (cap_le ..))).mpr ?_
  change p^(l-h) ∣ _
  rw [← Nat.mul_dvd_mul_iff_left (pow_pos hp h),← pow_add,Nat.add_sub_of_le (le_of_not_ge hl),
    mul_add,← mul_assoc,Nat.mul_div_cancel' hd']
  exact hd

private theorem exponential_product (hs : ∀ p ∈ s, Nat.Prime p) (he : ∀ p ∈ s, E p ≤ N)
    (F : ℕ → ℕ) (d b : ℕ) :
    avg (period N s) (fun n => exp (log 16 * excess s E F (d*n+b))) =
    ∏ p ∈ s, avg (p^N) (fun n =>
      exp (log 16 * ((↑(cap (E p) p (d*n+b) - F p) : ℝ)/p))) := by
  let f := fun p n => exp (log 16 * ((↑(cap (E p) p (d*n+b) - F p) : ℝ)/p))
  have hw : Periodic N f s := by
    intro p hp i j h
    have h' := (h.of_dvd (Nat.pow_dvd_pow p (he p hp))).mul_left d
    simp only [f,cap_mod (h'.add_right b)]
  rw [← avg_product hs hw]
  apply avg_congr
  intro n
  rw [excess,mul_sum,exp_sum]
  rfl

theorem excess_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : Finset ℕ} {E F : ℕ → ℕ} {N d : ℕ},
      (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, Exact d p (F p)) →
      (∀ p ∈ s, E p ≤ N) → ∀ b : ℕ,
      avg (period N s) (fun n => exp (log 16 * excess s E F (d*n+b))) ≤ C := by
  obtain ⟨C,hC,h⟩ := odd_primes_moment
  refine ⟨C,hC,?_⟩
  intro s E F N d hs hd he b
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (hs p h).1
  have h₀ := h hs (fun p _ => Nat.coprime_one_right p) he 0 1 0 (by
    intro i hi
    have hh : 3^i ∣ 1 := Nat.modEq_zero_iff_dvd.mp hi.symm
    exact le_of_not_gt fun h' => (Nat.one_lt_pow h'.ne' (by decide : 1 < 3)).not_ge
      (Nat.le_of_dvd (by decide) hh))
  simp only [one_mul,add_zero,Nat.cast_zero,zero_div,mul_zero,exp_zero,mul_one] at h₀
  refine le_trans ?_ h₀
  apply le_trans (b := avg (period N s) (fun n =>
    exp (log 16 * excess s E (fun _ => 0) (1*n+0))))
  · rw [exponential_product hp he,exponential_product hp he]
    refine prod_le_prod₀ (fun _ _ => avg_nonneg (fun _ => (exp_pos _).le)) ?_
    intro p ht
    obtain ⟨u,rfl,hu⟩ := hd p ht
    let f (v : ℕ) := exp (log 16 * ((v:ℝ) / p))
    rw [show (fun n : ℕ => exp (log 16 * ((↑(cap (E p) p (1*n+0) - 0) : ℝ)/p))) =
      (fun n => f (cap (E p) p n)) by simp [f],← avg_cap (hp p ht).pos hu (he p ht) f (b/p^F p)]
    apply avg_mono
    intro n
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (cap_sub_le (hp p ht).pos ..)) (by positivity))
        (log_nonneg (by norm_num))
  apply avg_mono
  intro n
  simp only [excess,Nat.sub_zero,one_mul,add_zero]
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => by positivity)) (log_nonneg (by norm_num))

end NumberTheory.Distribution.DyadicPatterns
