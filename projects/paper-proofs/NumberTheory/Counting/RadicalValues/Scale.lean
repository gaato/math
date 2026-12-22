module

public import NumberTheory.Counting.RadicalValues.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subpower bounds for the three input estimates
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open Real UniqueFactorizationMonoid

/-- The three arithmetic estimates may each lose less than any
positive power of the scale. -/
def Controlled (f : ℕ → ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ A : ℝ, 0 < A ∧ ∀ K : ℕ, 0 < K →
    ∃ D : ℕ, (D:ℝ) ≤ A * (K:ℝ)^σ ∧ Estimates f K D

theorem scaled_power {K n : ℕ} (hn : 0 < n) (σ : ℝ) :
    (↑(K^n:ℕ):ℝ)^(σ/n) = (K:ℝ)^σ := by
  rw [Nat.cast_pow,← rpow_natCast_mul (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem mass_subpower {σ : ℝ} (hσ : 0 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, PowerNeighbours.mass (K^2) ≤ B*(K:ℝ)^σ := by
  obtain ⟨B,hB,hb⟩ := PowerNeighbours.mass_bound (show 0 < σ/8 by positivity)
  refine ⟨B,hB,fun K => ?_⟩
  have h := hb (K^2)
  rw [← pow_mul] at h
  have he := scaled_power (K := K) (n := 8) (by decide) σ
  norm_num at h he
  rwa [he] at h

theorem Controlled.count {f : ℕ → ℕ} (hf : Controlled f) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 0 < K → ((hits f K).card:ℝ) ≤ C*(K:ℝ)^s := by
  let σ := (s-1)/2
  have hσ : 0 < σ := by unfold σ; linarith
  obtain ⟨A,hA,ha⟩ := hf σ hσ
  obtain ⟨B,hB,hb⟩ := mass_subpower hσ
  refine ⟨A*(1+2*B),by positivity,fun K hK => ?_⟩
  obtain ⟨D,hd,he⟩ := ha K hK
  have hm : 1 + 2*PowerNeighbours.mass (K^2) ≤ (1+2*B)*(K:ℝ)^σ := by
    have h := hb K
    have hh : 1 ≤ (K:ℝ)^σ := one_le_rpow (by exact_mod_cast (show 1 ≤ K from hK)) hσ.le
    linarith
  apply (he.bound hK).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) K)) hm
    (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (PowerNeighbours.mass_nonneg _)))
    (by positivity)).trans
  have hpow : (K:ℝ)^s = (K:ℝ)*(K:ℝ)^σ*(K:ℝ)^σ := by
    calc
      _ = (K:ℝ)^((1:ℝ)+σ+σ) := by rw [show (1:ℝ)+σ+σ = s by unfold σ; ring]
      _ = _ := by rw [rpow_add (by positivity),rpow_add (by positivity),rpow_one]
  exact le_of_eq (by rw [hpow]; ring)

def inputs (f : ℕ → ℕ) (X Y : ℕ) :=
  (Icc 1 X).filter fun n => radical (f n) ≤ Y

theorem scale_choice {M : ℕ} (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ M ≤ K^10 ∧ K^10 ≤ 1024*M := by
  let k := Nat.nthRoot 10 M
  have hk : 1 ≤ k := (Nat.le_nthRoot_iff (by decide : 10 ≠ 0)).mpr (by simpa)
  refine ⟨k+1,by omega,(Nat.lt_pow_nthRoot_add_one (by decide : 10 ≠ 0) M).le,?_⟩
  have hh : k^10 ≤ M := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  calc
    _ ≤ (2*k)^10 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hh

/-- Take M at least the square of the largest value and at least the
fifth power of the radical cutoff. Only the estimates depend on f. -/
theorem Controlled.uniform {f : ℕ → ℕ} (hf : Controlled f) {s : ℝ} (hs : 1/10 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y M : ℕ,
      (∀ n ∈ Icc 1 X, n^2 ≤ f n ∧ (f n)^2 ≤ M) → Y^5 ≤ M →
        ((inputs f X Y).card:ℝ) ≤ C*(M:ℝ)^s := by
  obtain ⟨A,hA,h⟩ := hf.count (s := (↑(10:ℕ):ℝ)*s) (by push_cast; linarith)
  refine ⟨A*(1024:ℝ)^s,by positivity,fun X Y M hb hy => ?_⟩
  by_cases hM : M = 0
  · have hx : X = 0 := by
      by_contra! hp
      obtain ⟨hl,hu⟩ := hb 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
      simp [hM] at hu
      omega
    have he : inputs f X Y = ∅ := by simp [inputs,hx]
    rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨K,hK,h₁,h₂⟩ := scale_choice (Nat.pos_of_ne_zero hM)
  have sub : inputs f X Y ⊆ hits f K := by
    intro n hn
    obtain ⟨hi,hr⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := hb n hi
    have upper : f n ≤ K^5 := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← pow_mul]
      exact hu.trans h₁
    have lim : Y ≤ K^2 := by
      apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
      rw [← pow_mul]
      exact hy.trans h₁
    have arg : n ≤ K^3 := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← pow_mul]
      exact (hl.trans upper).trans (Nat.pow_le_pow_right hK (by decide))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,arg⟩,hl,upper,hr.trans lim⟩
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  apply (h K hK).trans
  rw [rpow_natCast_mul (by positivity),mul_assoc,← mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact rpow_le_rpow (by positivity) (by exact_mod_cast h₂) (by linarith)

end NumberTheory.Counting.RadicalValues
