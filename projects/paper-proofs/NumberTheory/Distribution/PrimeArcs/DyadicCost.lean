module

public import NumberTheory.Distribution.PrimeArcs.PairGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform cost of all intermediate dyadic points

On the grid of spacing 2^(-j), an offset i has reduced denominator 2^h.
Its extra logarithmic threshold is h/2. The loss from a common power of
three is at most 2^(h log 16 / (3 log 3)). The resulting cost is summable
even after counting the 2^h possible numerators.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Real Finset

def depth (j i : ℕ) := j - cap j 2 i
def cost := exp (log 16 * (log 2/(3*log 3) - 1/2))

theorem cost_pos : 0 < cost := exp_pos _

theorem cost_lt : 2*cost < 1 := by
  have h₁ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h₂ := log_pos (show (1:ℝ) < 3 by norm_num)
  have h₃ : log 16 < 3*log 3 := by
    have h := log_lt_log (by norm_num : (0:ℝ) < 16) (by norm_num : (16:ℝ) < 3^3)
    rw [log_pow] at h
    push_cast at h
    exact h
  have h₄ : log 16 = 4 * log 2 := by rw [show (16:ℝ) = 2^4 by norm_num,log_pow]; norm_num
  have hl : log 16 * (log 2/(3*log 3)) < log 2 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right h₃ h₁]
  rw [← exp_log (by norm_num : (0:ℝ) < 2),cost]
  rw [← exp_add,exp_lt_one_iff,mul_sub]
  linarith

theorem depth_sum (j : ℕ) :
    ∑ i ∈ Ico 1 (2^j), cost ^ depth j i ≤ 1/(1-2*cost) := by
  have hw := cost_pos
  let D := 2^j
  let g := fun h i => cost^h * bit (2^(j-h) ∣ 1*i+0)
  have hg (h i) : 0 ≤ g h i := mul_nonneg (by positivity) (bit_nonneg _)
  have he (i : ℕ) : cost ^ depth j i ≤ ∑ h ∈ Icc 0 j, g h i := by
    have h₀ : depth j i ∈ Icc 0 j := mem_Icc.mpr ⟨Nat.zero_le _,Nat.sub_le ..⟩
    apply le_trans _ (single_le_sum (f := fun h => g h i) (fun h _ => hg h i) h₀)
    have hd : 2^(j-depth j i) ∣ 1*i+0 := by
      rw [depth,Nat.sub_sub_self (cap_le ..),one_mul,add_zero]
      exact cap_dvd ..
    unfold g
    rw [bit_yes hd,mul_one]
  refine le_trans (sum_le_sum fun i _ => he i) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range D) ?_
    (fun i _ _ => sum_nonneg fun h _ => hg h i)) ?_
  · exact fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  rw [sum_comm]
  have hu (h : ℕ) (hh : h ∈ Icc 0 j) :
      ∑ i ∈ range D, g h i = (2*cost)^h := by
    have hj := (mem_Icc.mp hh).2
    have hp : 0 < D := by unfold D; positivity
    have hf := avg_dvd (by positivity : 0 < 2^(j-h)) (Nat.coprime_one_right _)
      (Nat.pow_dvd_pow 2 (Nat.sub_le j h)) hp 0
    rw [avg,div_eq_iff (by positivity : (D:ℝ) ≠ 0)] at hf
    unfold g
    rw [← mul_sum,hf,show D = 2^(j-h)*2^h by rw [← pow_add,Nat.sub_add_cancel hj],
      Nat.cast_mul,one_div,inv_mul_cancel_left₀ (by positivity),Nat.cast_pow,
      Nat.cast_ofNat,mul_pow,mul_comm]
  rw [sum_congr rfl hu]
  simpa only [pow_zero] using geom_tail (by positivity) cost_lt 0 j

variable {j i u : ℕ}

/-- A positive distance, at most a full grid cell, in units of 2^(-j). -/
def near (j i u : ℕ) : Prop := u = 0 ∨ u = 2^j ∨ u = i+2^j

theorem third_loss (hi : i ∈ Ico 1 (2^j)) (hu : near j i u) :
    ∃ l : ℕ, (∀ k, i ≡ u [MOD 3^k] → k ≤ l) ∧
      (l:ℝ)*log 3 ≤ depth j i * log 2 := by
  have hd : 2^cap j 2 i ∣ 2^j := Nat.pow_dvd_pow _ (cap_le ..)
  have hc : 2^cap j 2 i ∣ i := cap_dvd ..
  obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
  obtain ⟨z,hz,hz',hv,h⟩ : ∃ z : ℕ, 0 < z ∧ z ≤ 2^j ∧ 2^cap j 2 i ∣ z ∧
      ∀ k, i ≡ u [MOD 3^k] → 3^k ∣ z := by
    rcases hu with rfl|rfl|rfl
    · exact ⟨i,hi,hi'.le,hc,fun _ h => Nat.modEq_zero_iff_dvd.mp h⟩
    · exact ⟨2^j-i,by omega,Nat.sub_le ..,Nat.dvd_sub hd hc,fun _ h =>
        (Nat.modEq_iff_dvd' hi'.le).mp h⟩
    · refine ⟨2^j,by positivity,le_rfl,hd,?_⟩
      intro k h
      simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mp h
  let l := z.factorization 3
  refine ⟨l,fun k hk => (Nat.prime_three.pow_dvd_iff_le_factorization hz.ne').mp (h k hk),?_⟩
  have hprod : 2^cap j 2 i * 3^l ≤ 2^j :=
    (Nat.le_of_dvd hz (((by decide : Nat.Coprime 2 3).pow _ _).mul_dvd_of_dvd_of_dvd
      hv (Nat.ordProj_dvd z 3))).trans hz'
  have hj : 3^l ≤ 2^depth j i := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^cap j 2 i)
    rw [← pow_add,depth,Nat.add_sub_of_le (cap_le ..)]
    exact hprod
  have ha := log_le_log (by positivity : (0:ℝ) < 3^l)
    (by exact_mod_cast hj : (3:ℝ)^l ≤ 2^depth j i)
  rwa [log_pow,log_pow] at ha

theorem moment_ratio {h L l : ℕ} (hl : (l:ℝ)*log 3 ≤ h*log 2) :
    exp (log 16 * (l/3:ℝ)) / exp (log 16 * (2*L + (h:ℝ)/2)) ≤ cost^h / 256^L := by
  have h₁ : 0 < log 3 := log_pos (by norm_num)
  have h₂ : 0 < log 16 := log_pos (by norm_num)
  have hi : l/3 ≤ (h:ℝ)*(log 2/(3*log 3)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have he : (256:ℝ) = exp (2*log 16) := by
    rw [two_mul,exp_add,exp_log (by norm_num)]
    norm_num
  rw [cost,he,← exp_natCast_mul,← exp_natCast_mul,← exp_sub,← exp_sub,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi h₂.le]

end NumberTheory.Distribution.PrimeArcs.Pair
