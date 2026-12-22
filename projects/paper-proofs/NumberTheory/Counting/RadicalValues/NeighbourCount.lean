module

public import NumberTheory.Counting.RadicalValues.Factored
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting all perfect powers with a small radical next door
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open Real

private theorem cover_count {X Y : ℕ} {S : Finset ℕ}
    (h : ∀ n ∈ inputs squarePlusOne X Y, squarePlusOne n ≤ X → n ∈ S) :
    ((neighbours X Y).card:ℝ) ≤ (factored X Y).card + (S.card:ℝ) := by
  have sub : neighbours X Y ⊆ factored X Y ∪ S.image squarePlusOne := by
    intro c hc
    by_cases hh : c ∈ (inputs squarePlusOne X Y).image squarePlusOne
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hh
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨n,h n hn
        (mem_Icc.mp (mem_filter.mp hc).1).2,rfl⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hc,hh⟩))
  exact_mod_cast (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

private theorem empty_cases {X Y : ℕ} (h : ¬(0 < X ∧ 0 < Y)) :
    neighbours X Y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hm,_,_,x,_,_,_,hr,_⟩ := mem_filter.mp hc
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  exact h ⟨by omega,(Nat.radical_pos x).trans_le hr⟩

theorem neighbour_small {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ,
      ((neighbours X Y).card:ℝ) ≤ C*(X:ℝ)^σ*(Y:ℝ)^((2:ℝ)/3) := by
  obtain ⟨A,hA,ha⟩ := factored_count hσ
  obtain ⟨B,hB,hb⟩ := small_cutoff hσ
  refine ⟨A+B,by positivity,fun X Y => ?_⟩
  by_cases h : 0 < X ∧ 0 < Y
  · apply (cover_count (X := X) (Y := Y) (fun _ hn _ => hn)).trans
    have hs : √(Y:ℝ) ≤ (Y:ℝ)^((2:ℝ)/3) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast h.2) (by norm_num)
    rw [add_mul,add_mul]
    exact add_le_add ((ha X Y h.1 h.2).trans (mul_le_mul_of_nonneg_left hs (by positivity)))
      (hb X Y h.2)
  rw [empty_cases h,card_empty,Nat.cast_zero]
  positivity

private theorem scale_count {s : ℝ} (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ K X Y : ℕ, 0 < K → X ≤ K^5 → Y ≤ K^2 →
      ((neighbours X Y).card:ℝ) ≤ A*(K:ℝ)^s := by
  obtain ⟨A,hA,ha⟩ := factored_count (show 0 < (s-1)/5 by linarith)
  obtain ⟨B,hB,hb⟩ := square_controlled.count hs
  refine ⟨A+B,by positivity,fun K X Y hK hX hY => ?_⟩
  by_cases h : 0 < X ∧ 0 < Y
  · have hf : ((factored X Y).card:ℝ) ≤ A*(K:ℝ)^s := by
      have h₁ : (X:ℝ)^((s-1)/5) ≤ (K:ℝ)^(s-1) := by
        rw [← scaled_power (K := K) (n := 5) (by decide) (s-1),Nat.cast_ofNat]
        exact rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by linarith)
      have h₂ : √(Y:ℝ) ≤ K := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hY⟩
      apply (ha X Y h.1 h.2).trans
      apply (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hA.le) h₂
        (by positivity) (by positivity)).trans
      rw [mul_assoc,← rpow_add_one (by positivity),sub_add_cancel]
    rw [add_mul]
    apply le_trans _ (add_le_add hf (hb K hK))
    apply cover_count
    intro n hn hl
    obtain ⟨hi,hr⟩ := mem_filter.mp hn
    have hu : n^2 ≤ squarePlusOne n := Nat.le_succ _
    have hm : n ≤ K^3 := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← pow_mul]
      exact ((hu.trans hl).trans hX).trans (Nat.pow_le_pow_right hK (by decide))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hm⟩,hu,hl.trans hX,hr.trans hY⟩
  rw [empty_cases h,card_empty,Nat.cast_zero]
  positivity

/-- Count the larger endpoint, over all bases and all exponents at once.
The cutoff Y applies to the neighbour on either side. -/
theorem neighbour_count {s : ℝ} (hs : 1/10 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ,
      ((neighbours X Y).card:ℝ) ≤ C*(↑(max (X^2) (Y^5)):ℝ)^s := by
  obtain ⟨A,hA,h⟩ := scale_count (s := (↑(10:ℕ):ℝ)*s) (by push_cast; linarith)
  refine ⟨A*(1024:ℝ)^s,by positivity,fun X Y => ?_⟩
  rcases X.eq_zero_or_pos with rfl|hx
  · rw [show neighbours 0 Y = ∅ by simp [neighbours],card_empty,Nat.cast_zero]
    positivity
  obtain ⟨K,hK,h₁,h₂⟩ := scale_choice (show 0 < max (X^2) (Y^5) by positivity)
  obtain ⟨hx,hy⟩ := max_le_iff.mp h₁
  have hX : X ≤ K^5 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul]
    exact hx
  have hY : Y ≤ K^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    rw [← pow_mul]
    exact hy
  apply (h K X Y hK hX hY).trans
  rw [rpow_natCast_mul (by positivity),mul_assoc,← mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact rpow_le_rpow (by positivity) (by exact_mod_cast h₂) (by linarith)

/-- If the radical cutoff is at most the size bound, even the consecutive
pairs (q²,q²+1) give order √Y distinct maxima. -/
theorem neighbour_lower {X Y : ℕ} (h : Y ≤ X) :
    (Y-1).sqrt ≤ (neighbours X Y).card + 1 := by
  let n := (Y-1).sqrt
  have hl : (Icc 2 n).card ≤ (neighbours X Y).card := by
    apply card_le_card_of_injOn (fun q => q^2+1)
    · intro q hq
      obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
      have hh := (Nat.pow_le_pow_left hq' 2).trans (Nat.sqrt_le' (Y-1))
      have hp : 0 < q^2 := pow_pos (by omega) _
      have hy : q^2+1 ≤ Y := by omega
      change q^2+1 ∈ neighbours X Y
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hy.trans h⟩,q,2,q^2+1,hq,le_rfl,
        by omega,(Nat.radical_le_self_iff.mpr (by omega)).trans hy,Or.inl rfl,by omega⟩
    intro a _ b _ he
    dsimp at he
    nlinarith
  rw [Nat.card_Icc] at hl
  change n ≤ _
  omega

end NumberTheory.Counting.RadicalValues
