module

public import NumberTheory.Distribution.Avoidance
public import NumberTheory.Distribution.Units
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Sets of natural density zero
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset Filter Topology Real

variable {P Q : ℕ → Prop}

theorem Density.subzero (h : Density Q 0) (hp : ∀ᶠ n in atTop, P n → Q n) : Density P 0 := by
  apply density_zero_of_upper
  exact fun _ he => ⟨_,0,h,he,hp⟩

theorem Density.union_zero (hp : Density P 0) (hq : Density Q 0) :
    Density (fun n => P n ∨ Q n) 0 := by
  apply density_of_mean
  have ht := (density_iff_mean.mp hp).add (density_iff_mean.mp hq)
  rw [add_zero] at ht
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun _ hn => (mean_bit_bounds _ hn).1) ?_ ht
  · filter_upwards with N
    unfold mean total
    rw [← add_div,← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_) (by positivity)
    by_cases h : P n <;> by_cases h' : Q n <;> simp [h,h']

theorem empty_density : Density (fun _ => False) 0 := by
  have he : freq (fun _ => False) = fun _ => 0 := by funext; simp [freq,bit]
  rw [Density,he]
  exact tendsto_const_nhds

theorem finite_density (h : Set.Finite {n | P n}) : Density P 0 := by
  obtain ⟨b,hb⟩ := h.bddAbove
  apply empty_density.subzero
  filter_upwards [eventually_gt_atTop b] with n hn hP
  exact hn.not_ge (hb hP)

theorem prime_inputs : Density Nat.Prime 0 := by
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (Nat.coprime_one_right 0)
  have hud := ht.div_atTop tendsto_log_atTop
  apply density_of_mean
  apply Tendsto.congr' _ (hud.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 1] with N hn
  have hl := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  simp only [Function.comp_apply,Nat.floor_natCast,Nat.ModEq, Nat.mod_one, and_true, mean_count]
  field_simp

theorem freq_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ freq P N :=
  div_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity)

theorem freq_mono (h : ∀ n, P n → Q n) (N : ℕ) : freq P N ≤ freq Q N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum fun n _ => ?_
  by_cases hp : P n
  · rw [bit_yes hp,bit_yes (h n hp)]
  rw [bit_no hp]; exact bit_nonneg _

theorem Density.lower_density {a : ℝ} (h : Density P a) (hs : ∀ n, P n → Q n) :
    a ≤ liminf (freq Q) atTop := by
  rw [← (show Tendsto _ _ _ from h).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (freq_mono hs))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (freq_nonneg P)))
    (isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall (freq_le Q)))

theorem Density.upper_density {a : ℝ} (h : Density P a) (hs : ∀ n, Q n → P n) :
    limsup (freq Q) atTop ≤ a := by
  rw [← (show Tendsto _ _ _ from h).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (freq_mono hs))
    (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall (freq_nonneg Q)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (freq_le P)))

/-- Changes on any set of density zero preserve a natural density. -/
theorem Density.change {a : ℝ} (h : Density P a)
    (hd : Density (fun n => ¬ (P n ↔ Q n)) 0) : Density Q a := by
  have hp : Density (fun n => P n ∧ ¬Q n) 0 :=
    hd.subzero (.of_forall fun _ hn he => hn.2 (he.mp hn.1))
  have hq : Density (fun n => Q n ∧ ¬P n) 0 :=
    hd.subzero (.of_forall fun _ hn he => hn.2 (he.mpr hn.1))
  have h₁ : Density (fun n => P n ∧ Q n) (a-0) := by
    apply density_sub h hp
    intro n
    by_cases he : P n <;> by_cases hf : Q n <;> simp [he,hf]
  rw [← sub_zero a,← add_zero (a-0)]
  apply density_sum h₁ hq
  intro n
  by_cases he : P n <;> by_cases hf : Q n <;> simp [he,hf]

end NumberTheory.Distribution
