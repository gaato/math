module

public import NumberTheory.Counting.RadicalValues.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound with independent argument and radical cutoffs
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open Real Filter

/-- Reduction for polynomial growth. The same constants work for all
sizes X and all cutoffs Y. A fixed positive shift can be built into f. -/
theorem Controlled.growth_count {f : ℕ → ℕ} (hf : Controlled f) {d B : ℕ}
    (hB : 0 < B) (hg : ∀ n : ℕ, 0 < n → n^2 ≤ f n ∧ f n ≤ B*n^d)
    {s : ℝ} (hs : 1/10 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ,
      ((inputs f X Y).card:ℝ) ≤ C*(↑(max (X^(d*2)) (Y^5)):ℝ)^s := by
  obtain ⟨A,hA,h⟩ := hf.uniform hs
  refine ⟨A*(↑(B^2:ℕ):ℝ)^s,by positivity,fun X Y => ?_⟩
  let M := max (X^(d*2)) (Y^5)
  have hi (n : ℕ) (hn : n ∈ Icc 1 X) :
      n^2 ≤ f n ∧ (f n)^2 ≤ B^2*M := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    obtain ⟨hl,hf⟩ := hg n hl
    refine ⟨hl, (Nat.pow_le_pow_left hf 2).trans ?_⟩
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu _).trans (le_max_left ..))
  have hy : Y^5 ≤ B^2*M := (le_max_right ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  apply (h X Y _ hi hy).trans
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity),mul_assoc]

/-- Independently prescribe the size X and the bound Y on the radical.
Up to arbitrarily small powers the bound is max(X^(2/5), √Y). -/
theorem balanced_count {s : ℝ} (hs : 1/10 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ,
      ((inputs squarePlusOne X Y).card:ℝ) ≤ C*(↑(max (X^4) (Y^5)):ℝ)^s := by
  refine square_controlled.growth_count (d := 2) (B := 2) (by decide) ?_ hs
  intro n hn
  unfold squarePlusOne
  exact ⟨by omega,by nlinarith⟩

private theorem max_le {X Y : ℕ} : max (X^4) (Y^5) ≤ (max X Y)^5 := by
  apply max_le_iff.mpr
  refine ⟨?_,Nat.pow_le_pow_left (le_max_right ..) 5⟩
  apply le_trans _ (Nat.pow_le_pow_left (le_max_left ..) 5)
  by_cases hx : X = 0
  · simp [hx]
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by decide)

/-- In particular, a single square-root scale suffices on the diagonal. -/
theorem uniform_count {s : ℝ} (hs : 1/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ,
      ((inputs squarePlusOne X Y).card:ℝ) ≤ C*(↑(max X Y):ℝ)^s := by
  obtain ⟨A,hA,h⟩ := balanced_count (s := s/5) (by linarith)
  refine ⟨A,hA,fun X Y => (h X Y).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hA.le
  have he := scaled_power (K := max X Y) (n := 5) (by decide) s
  rw [← he]
  norm_num
  exact rpow_le_rpow (by positivity) (by exact_mod_cast (max_le (X := X) (Y := Y))) (by linarith)

/-- All inputs up to the ordinary size cutoff contribute, independent
of the prime factorization. -/
theorem initial_segment {X Y n : ℕ} (hx : n ≤ X) (hy : n^2+1 ≤ Y) :
    n ≤ (inputs squarePlusOne X Y).card := by
  have sub : Icc 1 n ⊆ inputs squarePlusOne X Y := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans hx⟩,?_⟩
    exact (Nat.radical_le_self_iff.mpr (show squarePlusOne m ≠ 0 by
      unfold squarePlusOne; positivity)).trans ((Nat.add_le_add_right
        (Nat.pow_le_pow_left hu 2) 1).trans hy)
  simpa [Nat.card_Icc] using card_le_card sub

/-- For 2 ≤ Y ≤ X², the initial segment alone gives at least √Y/2. -/
theorem sqrt_lower {X Y : ℕ} (hy : 2 ≤ Y) (hx : Y ≤ X^2) :
    (Y:ℝ)^((1:ℝ)/2) ≤ 2*((inputs squarePlusOne X Y).card:ℝ) := by
  let n := (Y-1).sqrt
  have h₁ : 1 ≤ n := Nat.le_sqrt.mpr (by omega)
  have h₂ : n^2+1 ≤ Y := by
    have h : n^2 ≤ Y-1 := Nat.sqrt_le' _
    omega
  have hn : n ≤ X :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by omega)
  have hh : Y ≤ (2*(inputs squarePlusOne X Y).card)^2 := by
    have h : Y-1 < (n+1)^2 := Nat.lt_succ_sqrt' _
    have hh := initial_segment hn h₂
    exact le_trans (by omega : Y ≤ (n+1)^2) (Nat.pow_le_pow_left (by omega) 2)
  rw [← sqrt_eq_rpow]
  exact (sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hh⟩)

/-- Every smaller exponent fails even if the two cutoffs are equal. -/
theorem below_half {s : ℝ} (hs : s < 1/2) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^s < ((inputs squarePlusOne X X).card:ℝ) := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2,h.eventually (eventually_gt_atTop (2*C))] with X hx hu
  change 2*C < (X:ℝ)^(1/2-s) at hu
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh := mul_lt_mul_of_pos_right hu (rpow_pos_of_pos hp s)
  rw [← rpow_add hp,sub_add_cancel] at hh
  linarith only [hh,sqrt_lower hx (show X ≤ X^2 by nlinarith)]

end NumberTheory.Counting.RadicalValues
