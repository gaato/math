module

public import NumberTheory.Distribution.DyadicPatterns.Progressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Controlling all the finer levels at once

Use a threshold A + 3h/8 at depth h. The 2^h possible numerators
leave a geometric factor 2^(-h/2). A single A therefore works for
every grid and every choice of prescribed prime powers.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {P : ℕ}

private theorem union {ι : Type} (s : Finset ι) (f : ι → ℕ → Prop) :
    avg P (fun n => bit (¬∀ i ∈ s, f i n)) ≤
      ∑ i ∈ s, avg P (fun n => bit (¬f i n)) := by
  rw [← avg_sum P s (fun i n => bit (¬f i n))]
  apply avg_mono
  intro n
  by_cases h : ∀ i ∈ s, f i n
  · rw [bit_no (not_not.mpr h)]
    exact sum_nonneg fun _ _ => bit_nonneg _
  rw [bit_yes h]
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  simpa only [bit_yes hn] using single_le_sum
    (f := fun i => bit (¬f i n)) (fun _ _ => bit_nonneg _) hi

def level (A : ℝ) (h : ℕ) := A + 3*h/8

private def ratio := 2 * exp (-(log 16 * (3/8)))

private theorem ratio_lt : ratio < 1 := by
  have h : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
  rw [ratio,← exp_log (by norm_num : (2:ℝ) > 0),← exp_add,exp_lt_one_iff,h]
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

private theorem term (A C : ℝ) (l h : ℕ) (hc : 0 < C) :
    ((↑(l*2^h+1:ℕ):ℝ) * (2 * (C * exp (-(log 16 * level A h))))) ≤
      (l+1:ℝ)*2*C*exp (-(log 16 * A))*ratio^h := by
  have he : exp (-(log 16 * level A h)) =
      exp (-(log 16 * A)) * exp (-(log 16 * (3/8)))^h := by
    rw [← exp_natCast_mul,← exp_add,level]
    congr 1
    ring
  rw [he,ratio,mul_pow]
  push_cast
  have hp : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (l*2^h+2^h:ℝ)*(2*(C*(exp (-(log 16*A))*exp (-(log 16*(3/8)))^h))) := by
      gcongr
    _ = _ := by ring

def Good (l j : ℕ) (A : ℝ) (f : ℕ → ℕ → Bool → ℝ) : Prop :=
  ∀ h ∈ Icc 0 j, ∀ v ∈ range (l*2^h+1), ∀ b ∈ (univ : Finset Bool), f h v b < level A h

def JointCutoff (l : ℕ) (C A : ℝ) : Prop :=
  ∀ {P j : ℕ} {f : ℕ → ℕ → Bool → ℕ → ℝ}, 0 < P →
      (∀ h v b T, avg P (fun z => bit (T ≤ f h v b z)) ≤ C * exp (-(log 16 * T))) →
      1/2 ≤ avg P (fun z => bit (Good l j A (fun h v b => f h v b z)))

theorem joint_cutoff (l : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ JointCutoff l C A := by
  have hr := sub_pos.mpr ratio_lt
  let A := 1 + |log ((l+1:ℝ)*4*C/(1-ratio))| / log 16
  have h16 : 0 < log 16 := log_pos (by norm_num)
  have ha : 0 < A := by unfold A; positivity
  have he : (l+1:ℝ)*4*C / (1-ratio) ≤ exp (log 16*A) := by
    rw [← log_le_iff_le_exp (by positivity)]
    unfold A
    rw [mul_add,mul_one,mul_div_cancel₀ _ h16.ne']
    exact (le_abs_self _).trans (le_add_of_nonneg_left h16.le)
  refine ⟨A,ha,?_⟩
  intro P j f hP hf
  have hnot : avg P (fun z => bit (¬Good l j A (fun h v b => f h v b z))) ≤ 1/2 := by
    apply le_trans (union (Icc 0 j) (fun h n => ∀ v ∈ range (l*2^h+1),
      ∀ b ∈ (univ : Finset Bool), f h v b n < level A h))
    apply le_trans (b := ∑ h ∈ Icc 0 j, (l+1:ℝ)*2*C*exp (-(log 16*A))*ratio^h)
    · refine sum_le_sum fun h _ => le_trans (union (range (l*2^h+1)) (fun v n =>
        ∀ b ∈ (univ : Finset Bool), f h v b n < level A h)) ?_
      refine le_trans ?_ (term A C l h hc)
      rw [← card_range (l*2^h+1),← nsmul_eq_mul,← sum_const,card_range]
      apply sum_le_sum
      intro v _
      apply le_trans (union (univ : Finset Bool) (fun b n => f h v b n < level A h))
      simp only [not_lt]
      apply le_trans (sum_le_sum (fun b _ => hf h v b (level A h)))
      simp
    rw [← mul_sum]
    have hp : 0 < ratio := by unfold ratio; positivity
    refine le_trans (mul_le_mul_of_nonneg_left (geom_tail hp.le ratio_lt 0 j) (by positivity)) ?_
    rw [pow_zero,exp_neg]
    rw [div_le_iff₀ hr] at he
    field_simp
    linarith
  have hsum : avg P (fun z => bit (Good l j A (fun h v b => f h v b z))) + avg P (fun z => bit (¬ Good l j A (fun h v b => f h v b z))) = 1 := by
    rw [← avg_add,← avg_const hP 1]
    refine avg_congr fun z => ?_
    by_cases h : Good l j A (fun h v b => f h v b z) <;> simp [bit,h]
  linarith

end NumberTheory.Distribution.DyadicPatterns
