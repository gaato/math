module

public import NumberTheory.Counting.RadicalValues.Higher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic and higher growth under power-fibre bounds
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open Real PowerNeighbours

/-- Uniformly small residue sets and fibres of all bounded orders.
The constant can depend on the order limit. -/
def PowerControlled (f : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∀ σ : ℝ, 0 < σ → ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, 0 < T →
    ∃ D : ℕ, (D:ℝ) ≤ A * (T:ℝ)^σ ∧ PowerBounds f L T D

private theorem choose_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ (T : ℕ) (v : ℝ), 0 < T → 1 ≤ v →
      ∃ K : ℕ, T ≤ K^L ∧ v ≤ K ∧ (K:ℝ) ≤ 2*((T:ℝ)^δ * v) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1/δ)
  refine ⟨L,fun T v ht hv => ?_⟩
  let u := (T:ℝ)^δ
  let K := ⌈u*v⌉₊
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hu : 1 ≤ u := one_le_rpow ht' hδ.le
  have h₁ : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le hu hv
  have h₂ : u*v ≤ K := Nat.le_ceil _
  refine ⟨K,?_,?_,?_⟩
  · have hh : (1:ℝ) ≤ δ*L := by
      rw [mul_comm]
      exact ((div_lt_iff₀ hδ).mp hL).le
    have hp : (T:ℝ) ≤ (K:ℝ)^L := by
      calc
        _ = (T:ℝ)^(1:ℝ) := (rpow_one _).symm
        _ ≤ (T:ℝ)^(δ*L) := rpow_le_rpow_of_exponent_le ht' hh
        _ = u^L := rpow_mul_natCast (by positivity) _ _
        _ ≤ _ := pow_le_pow_left₀ (by linarith) ((le_mul_of_one_le_right
          (by linarith) hv).trans h₂) L
    exact_mod_cast hp
  · exact (le_mul_of_one_le_left (by linarith) hu).trans h₂
  change (↑⌈u*v⌉₊:ℝ) ≤ 2*(u*v)
  exact (Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ u*v)).le.trans (by linarith)

private theorem PowerControlled.count_aux {f : ℕ → ℕ} (hf : PowerControlled f) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y T : ℕ) (v : ℝ), 1 ≤ v → 0 < T →
      (∀ n ∈ Icc 1 X, n ≤ f n ∧ f n ≤ T) →
      (∀ K L : ℕ, v ≤ K → T ≤ K^L → ∀ n ∈ inputs f X Y, Covered n (f n) K L) →
        ((inputs f X Y).card:ℝ) ≤ C*(T:ℝ)^σ * v := by
  let δ := σ/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL⟩ := choose_scale hδ
  obtain ⟨A,hA,ha⟩ := hf L δ hδ
  obtain ⟨B,hB,hb⟩ := mass_bound (show 0 < δ/4 by positivity)
  refine ⟨2 * (2+L) * A * B,by positivity,fun X Y T v hv ht hg hcover => ?_⟩
  obtain ⟨K,h₁,h₂,hK⟩ := hL T v ht hv
  obtain ⟨D,hd,hf⟩ := ha T ht
  have hm : mass T ≤ B*(T:ℝ)^δ := by
    have he := scaled_power (K := T) (n := 4) (by decide) δ
    rw [Nat.cast_ofNat] at he
    simpa only [he] using hb T
  apply (hf.count hg (hcover K L h₂ h₁)).trans
  push_cast
  apply (mul_le_mul (mul_le_mul hK (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity) (by positivity)) hm (mass_nonneg T) (by positivity)).trans
  have he : (T:ℝ)^σ = (T:ℝ)^δ*(T:ℝ)^δ*(T:ℝ)^δ := by
    rw [← rpow_add (by positivity),← rpow_add (by positivity)]
    rw [show δ+δ+δ = σ by unfold δ; ring]
  rw [he]
  exact le_of_eq (by ring)

theorem PowerControlled.count {f : ℕ → ℕ} (hf : PowerControlled f)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y T : ℕ, 0 < Y → 0 < T →
      (∀ n ∈ Icc 1 X, n^3 ≤ f n ∧ f n ≤ T) →
        ((inputs f X Y).card:ℝ) ≤ C*(T:ℝ)^σ * √Y := by
  obtain ⟨C,hC,h⟩ := hf.count_aux hσ
  refine ⟨C,hC,fun X Y T hy ht hg => h X Y T _ ?_ ht ?_ ?_⟩
  · exact Real.one_le_sqrt.mpr (by exact_mod_cast hy)
  · intro n hn
    exact ⟨(Nat.le_pow (by decide : 0 < 3)).trans (hg n hn).1,(hg n hn).2⟩
  intro K L hk hu n hn
  obtain ⟨hi,hr⟩ := mem_filter.mp hn
  have hp : 0 < n := (mem_Icc.mp hi).1
  obtain ⟨hl,hf⟩ := hg n hi
  apply split_cubic (lt_of_lt_of_le (by positivity) hl) _ hl (hf.trans hu)
  exact hr.trans (by exact_mod_cast (Real.sqrt_le_iff.mp hk).2)

theorem PowerControlled.quadratic_count {f : ℕ → ℕ} (hf : PowerControlled f)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y T : ℕ, 0 < Y → 0 < T →
      (∀ n ∈ Icc 1 X, n^2 ≤ f n ∧ f n ≤ T) →
        ((inputs f X Y).card:ℝ) ≤ C*(T:ℝ)^σ * (Y:ℝ)^((2:ℝ)/3) := by
  obtain ⟨C,hC,h⟩ := hf.count_aux hσ
  refine ⟨C,hC,fun X Y T hy ht hg => h X Y T _ ?_ ht ?_ ?_⟩
  · exact one_le_rpow (by exact_mod_cast hy) (by norm_num)
  · intro n hn
    exact ⟨(Nat.le_pow (by decide : 0 < 2)).trans (hg n hn).1,(hg n hn).2⟩
  intro K L hk hu n hn
  obtain ⟨hi,hr⟩ := mem_filter.mp hn
  have hp : 0 < n := (mem_Icc.mp hi).1
  obtain ⟨hl,hf⟩ := hg n hi
  apply split_quadratic (lt_of_lt_of_le (by positivity) hl) _ hl (hf.trans hu)
  apply (Nat.pow_le_pow_left hr 2).trans
  have hh := pow_le_pow_left₀ (by positivity) hk 3
  rw [← rpow_mul_natCast (by positivity)] at hh
  norm_num at hh
  exact_mod_cast hh

/-- For a polynomial of degree d ≥ 3 one can shift the input by a
constant to meet the growth hypotheses. The power-fibre and residue
estimates enter through hf. -/
theorem PowerControlled.growth_count {f : ℕ → ℕ} (hf : PowerControlled f) {d B : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hg : ∀ n : ℕ, 0 < n → n^3 ≤ f n ∧ f n ≤ B*n^d)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 0 < Y →
      ((inputs f X Y).card:ℝ) ≤ C*(X:ℝ)^σ * √Y := by
  obtain ⟨C,hC,h⟩ := hf.count (show (0:ℝ) < σ/d by positivity)
  refine ⟨C*(B:ℝ)^(σ/d),by positivity,fun X Y hy => ?_⟩
  rcases X.eq_zero_or_pos with rfl|hx
  · rw [show inputs f 0 Y = ∅ by simp [inputs],card_empty,Nat.cast_zero]
    positivity
  have hb (n : ℕ) (hn : n ∈ Icc 1 X) : n^3 ≤ f n ∧ f n ≤ B*X^d := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    obtain ⟨hp,hq⟩ := hg n hl
    exact ⟨hp,hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu d))⟩
  apply (h X Y _ hy (by positivity) hb).trans
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity),scaled_power hd]
  exact le_of_eq (by ring)
/-- For a polynomial of degree d ≥ 2 one can shift the input by a
constant to meet the growth hypotheses. The power-fibre and residue
estimates enter through hf. -/
theorem PowerControlled.quadratic_growth_count {f : ℕ → ℕ} (hf : PowerControlled f) {d B : ℕ}
    (hd : 0 < d) (hB : 0 < B) (hg : ∀ n : ℕ, 0 < n → n^2 ≤ f n ∧ f n ≤ B*n^d)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 0 < Y →
      ((inputs f X Y).card:ℝ) ≤ C*(X:ℝ)^σ * (Y:ℝ)^((2:ℝ)/3) := by
  obtain ⟨C,hC,h⟩ := hf.quadratic_count (show (0:ℝ) < σ/d by positivity)
  refine ⟨C*(B:ℝ)^(σ/d),by positivity,fun X Y hy => ?_⟩
  rcases X.eq_zero_or_pos with rfl|hx
  · rw [show inputs f 0 Y = ∅ by simp [inputs],card_empty,Nat.cast_zero]
    positivity
  have hb (n : ℕ) (hn : n ∈ Icc 1 X) : n^2 ≤ f n ∧ f n ≤ B*X^d := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    obtain ⟨hp,hq⟩ := hg n hl
    exact ⟨hp,hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu d))⟩
  apply (h X Y _ hy (by positivity) hb).trans
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity),scaled_power hd]
  exact le_of_eq (by ring)

end NumberTheory.Counting.RadicalValues
