module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Counting in complete blocks and arbitrary initial segments

The error on complete blocks can be uniform in the higher digits even
when the predicate itself is not periodic.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution
open Finset Filter Topology

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem bit_yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] theorem bit_no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
theorem bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num

def freq (P : ℕ → Prop) (X : ℕ) : ℝ := (∑ n ∈ range X, bit (P n)) / X
def Density (P : ℕ → Prop) (c : ℝ) : Prop := Tendsto (freq P) atTop (𝓝 c)

theorem Density.congr {P Q : ℕ → Prop} {c : ℝ} (h : Density P c) (he : ∀ n, P n ↔ Q n) :
    Density Q c := (funext fun n => propext (he n)) ▸ h

theorem density_sum {P Q R : ℕ → Prop} {a b : ℝ} (h : Density P a) (g : Density Q b)
    (he : ∀ n, bit (R n) = bit (P n) + bit (Q n)) : Density R (a+b) := by
  have eq : freq R = fun X => freq P X + freq Q X := by
    funext X
    simp only [freq,he,sum_add_distrib,add_div]
  rw [Density,eq]
  exact Tendsto.add h g

theorem density_sub {P Q R : ℕ → Prop} {a b : ℝ} (h : Density P a) (g : Density Q b)
    (he : ∀ n, bit (R n) = bit (P n) - bit (Q n)) : Density R (a-b) := by
  have eq : freq R = fun X => freq P X - freq Q X := by
    funext X
    simp only [freq,he,sum_sub_distrib,sub_div]
  rw [Density,eq]
  exact Tendsto.sub h g

theorem Density.complement {P : ℕ → Prop} {a : ℝ} (h : Density P a) :
    Density (fun n => ¬P n) (1-a) := by
  apply Tendsto.congr' _ (tendsto_const_nhds.sub (show Tendsto _ _ _ from h))
  filter_upwards [eventually_gt_atTop 0] with X hx
  have eq (n : ℕ) : bit (¬P n) = 1 - bit (P n) := by by_cases h : P n <;> simp [bit,h]
  have hp : (X:ℝ) ≠ 0 := by positivity
  simp [freq,eq,sum_sub_distrib,sub_div,hp]

/-- A finite number of exceptions does not change a lower density bound. -/
theorem Density.lower {P Q : ℕ → Prop} {a : ℝ} (h : Density P a)
    (sub : ∀ᶠ n in atTop, P n → Q n) {b : ℝ} (hb : b < a) :
    ∀ᶠ X in atTop, b < freq Q X := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp sub
  have ht : Tendsto (fun X : ℕ => freq P X - M / (X:ℝ)) atTop (𝓝 a) := by
    simpa using (show Tendsto (freq P) atTop (𝓝 a) from h).sub
      ((tendsto_const_nhds (x := (M:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually (lt_mem_nhds hb),eventually_ge_atTop M] with X hx hm
  refine hx.trans_le ?_
  rw [freq,freq,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add]
  have hs (n : ℕ) : bit (P n) ≤ bit (Q n) + (if n ∈ range M then 1 else 0) := by
    by_cases hn : n < M
    · simp only [mem_range,hn,↓reduceIte]
      exact (bit_le _).trans (le_add_of_nonneg_left (bit_nonneg _))
    simp only [mem_range,hn,↓reduceIte,add_zero]
    by_cases hp : P n
    · rw [bit_yes hp,bit_yes (hM n (by omega) hp)]
    rw [bit_no hp]; exact bit_nonneg _
  have hf : (range X).filter (fun n => n ∈ range M) = range M :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr (range_mono hm))
  have hsum := sum_le_sum (s := range X) fun n _ => hs n
  rw [sum_add_distrib,← sum_filter,hf] at hsum
  simpa using hsum

theorem freq_le (P : ℕ → Prop) (X : ℕ) : freq P X ≤ 1 := by
  by_cases hX : X = 0
  · simp [freq,hX]
  rw [freq, div_le_iff₀ (by positivity : (0:ℝ) < X), one_mul]
  simpa using sum_le_sum (s := range X) (fun n _ => bit_le (P n))

theorem Density.full {P Q : ℕ → Prop} (h : Density P 1)
    (sub : ∀ n, P n → Q n) : Density Q 1 := by
  apply tendsto_order.2
  exact ⟨fun _ hb => h.lower (Eventually.of_forall sub) hb,
    fun _ hb => Eventually.of_forall fun X => lt_of_le_of_lt (freq_le Q X) hb⟩

theorem Density.excludes {P Q : ℕ → Prop} (h : Density P 1)
    (disj : ∀ n, P n → ¬Q n) : Density Q 0 := by
  simpa only [not_not, sub_self] using (h.full disj).complement

/-- Frequencies use the half-open interval `[0,X)` and agree with cardinality counts. -/
theorem freq_card (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    freq P X = (((range X).filter P).card : ℝ) / X := by
  unfold freq
  congr 1
  have hb (n : ℕ) : bit (P n) = if P n then 1 else 0 := by by_cases h : P n <;> simp [h]
  rw [sum_congr rfl (fun n _ => hb n), ← sum_filter]
  simp

theorem Density.counts {P : ℕ → Prop} [DecidablePred P] {a : ℝ} (h : Density P a) :
    Tendsto (fun X => (((range X).filter P).card : ℝ) / X) atTop (𝓝 a) :=
  (show Tendsto _ _ _ from h).congr fun X => freq_card P X

theorem blocks (f : ℕ → ℝ) (b t : ℕ) :
    ∑ n ∈ range (b*t), f n =
      ∑ j ∈ range t, ∑ r ∈ range b, f (r + b*j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ t]
    simp only [add_comm (b*t)]

theorem abs_total {f : ℕ → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ j < n, |f j| ≤ c) : |∑ j ∈ range n, f j| ≤ n * c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range n) (f := fun j => |f j|) (g := fun _ => c)
    (fun j hj => h j (mem_range.mp hj))

theorem block_error {P : ℕ → Prop} {b : ℕ} (hb : 0 < b)
    {c δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ j : ℕ, |(∑ r ∈ range b, bit (P (r+b*j))) - b*c| ≤ b*δ) (X : ℕ) :
    |(∑ n ∈ range X, bit (P n)) - X*c| ≤ X*δ + b*(1+|c|) := by
  have full : |∑ n ∈ range (b*(X/b)), (bit (P n) - c)| ≤ (X:ℝ)*δ := by
    rw [blocks (fun n => bit (P n) - c)]
    refine (abs_total (c := (b:ℝ)*δ) ?_).trans ?_
    · intro j _
      simpa [sum_sub_distrib] using h j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self X b) hd
  have rem : |∑ n ∈ range (X%b), (bit (P (b*(X/b)+n)) - c)| ≤ b*(1+|c|) := by
    refine (abs_total (c := 1+|c|) fun j _ => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt X hb).le) (by positivity))
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (bit_nonneg _)]; apply bit_le) le_rfl)
  have he : (∑ n ∈ range X, bit (P n)) - X*c = ∑ n ∈ range X, (bit (P n) - c) := by
    simp [sum_sub_distrib]
  rw [he]
  conv_lhs => arg 1; arg 1; arg 1; rw [← Nat.div_add_mod X b]
  rw [sum_range_add]
  exact (abs_add_le _ _).trans (add_le_add full rem)

theorem density_of_blocks {P : ℕ → Prop} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 0 < b ∧ ∀ j : ℕ,
      |(∑ r ∈ range b, bit (P (r+b*j))) - b*c| ≤ b*ε) : Density P c := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb,hblock⟩ := h _ (half_pos hε)
  have ht : Tendsto (fun X : ℕ => b*(1+|c|)/(X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with X hh hx
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  rw [Real.dist_eq,freq, div_sub' hx'.ne', abs_div, abs_of_pos hx',div_lt_iff₀ hx']
  have le := block_error hb (half_pos hε).le hblock X
  have lt := (div_lt_iff₀ hx').mp hh
  nlinarith

theorem residue_error {m r : ℕ} (hr : r < m) (q : ℕ) :
    |(∑ a ∈ range q, bit (a % m = r)) - q * (1 / (m:ℝ))| ≤ m * (1 + |1/(m:ℝ)|) := by
  have hm : 0 < m := by omega
  have hn : (m:ℝ) ≠ 0 := by positivity
  have h : ∀ j : ℕ, |(∑ a ∈ range m, bit ((a+m*j) % m = r)) - m*(1/(m:ℝ))| ≤ m*(0:ℝ) := by
    intro j
    have he : (∑ a ∈ range m, bit ((a+m*j) % m = r)) = 1 := by
      rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
      · exact bit_yes (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])
      intro a ha hne
      exact bit_no (by rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp ha)])
    rw [he,mul_one_div,div_self hn, sub_self,abs_zero,mul_zero]
  simpa using block_error (P := fun a => a % m = r) hm le_rfl h q

end NumberTheory.Distribution
