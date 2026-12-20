module

public import ArithmeticDerivative.Concentration.Inverse.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting inverse-index successes from below

Use multiples of a single power of two just above C X^(H/a).
A uniform first-moment estimate on the successor progression
shows that at least half the chosen multiples work.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open NumberTheory.Distribution NumberTheory.Correlations Finset Filter Real Topology
open Summatory

variable {m K X M q : ℕ} {a θ C : ℝ}

private theorem ordinaryK_nonneg : 0 ≤ ordinaryK := by
  rw [← marginal_series.tsum_eq]
  exact tsum_nonneg marginal_nonneg

/-- A finite estimate valid for a step growing with the sample. -/
theorem many_small (h : q*M ≤ X) (he : log ↑(X+1) * logCost ≤ M) :
    (M:ℝ)/2 ≤ ∑ i ∈ Ioc 0 M, bit ((L (q*i+1):ℝ) ≤ 2*(ordinaryK+1)) := by
  have hv := Concentration.progression_total (show 0 < X+1 by omega) (Nat.coprime_one_right q)
    one_pos (Nat.add_le_add_right h 1)
  have ht := ordinaryK_nonneg
  have h₀ (i : ℕ) :
      (2*(ordinaryK+1))*(1 - bit ((L (q*i+1):ℝ) ≤ 2*(ordinaryK+1))) ≤ L (q*i+1) := by
    rcases le_or_gt (L (q*i+1):ℝ) (2*(ordinaryK+1)) with hi|hi
    · rw [bit_yes hi,sub_self,mul_zero]
      exact Concentration.L_nonneg _
    rw [bit_no hi.not_ge,sub_zero,mul_one]
    exact hi.le
  have h₁ := (sum_le_sum (s := Ioc 0 M) (fun i _ => h₀ i)).trans hv
  rw [← mul_sum,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one] at h₁
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(ordinaryK+1) by positivity)).mp
  linarith only [h₁,he]

theorem passes_of_slope {n : ℕ} (hm : 0 < m) (hn : 0 < n) (ht : 0 < θ)
    (h : θ*(log ↑(n+1) + logPenalty m) < log 4 * (slope rule n - slope rule (n+1))) :
    passes θ (logPenalty m) n := by
  have hp := mul_nonneg topRate_pos.le (penalty_nonneg hm)
  have hn' : 0 < (n:ℝ) := by positivity
  unfold passes
  linarith only [mul_lt_mul_of_pos_left h (mul_pos topRate_pos hn'),
    congrArg (fun v => v * n * (slope rule n - slope rule (n+1))) topRate_log,
    mul_nonneg (mul_pos ht hn').le (slope_nonneg (n+1)),hp,slope_le_log (Nat.succ_pos n)]

private theorem seed (hm : 0 < m) (K : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (k i : ℕ), 0 < i → 2^k*i ≤ X →
      C * (X:ℝ)^(topRate/a) < (2:ℝ)^k → (L (2^k*i+1):ℝ) ≤ 2*(ordinaryK+1) →
      Covers m K (a/↑(2^k*i : ℕ)) (2^k*i) := by
  let θ := topRate/a
  let C := exp (θ*(log 2 + logPenalty m) + log 4 * (2*(ordinaryK+1)))
  have hc : 0 < C := exp_pos _
  have ht := div_pos topRate_pos ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (inverse_criterion hm K ha)
  have hu := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  refine ⟨C,hc,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop (N:ℝ)),eventually_gt_atTop 0]
    with X hX hX' k i hi hki hk hl
  have hn : 0 < 2^k*i := by positivity
  have hn' : N ≤ 2^k*i := by
    have : N ≤ 2^k := by exact_mod_cast (le_trans hX hk.le : (N:ℝ) ≤ 2^k)
    exact this.trans (Nat.le_mul_of_pos_right _ hi)
  apply (hN _ hn').mpr
  apply passes_of_slope hm hn ht
  have hq := log_lt_log (by positivity) hk
  rw [log_mul hc.ne' (by positivity),log_rpow (by positivity)] at hq
  have hpow : log ((2:ℝ)^k) ≤ log 4 * slope rule (2^k*i) := by
    rw [ordinary_rule.slope_mul (by positivity) hi,two_power_slope,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [congrArg (fun x => x * log ((2:ℝ)^k)) topRate_log,
      mul_nonneg log_four_pos.le (slope_nonneg i)]
  have hlog := (log_successor_le hn).trans
    (add_le_add_left (log_le_log (by positivity) (by exact_mod_cast hki : (↑(2^k*i:ℕ):ℝ) ≤ X)) _)
  rw [slope_eq (Nat.succ_pos _)]
  unfold C θ at hq
  rw [log_exp] at hq
  linarith only [hq,hpow,mul_le_mul_of_nonneg_left hlog ht.le,
    mul_le_mul_of_nonneg_left hl log_four_pos.le]

private theorem log_budget (hθ : θ < 1) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, log ↑(X+1)*logCost ≤ (X:ℝ)^(1-θ)/(4*C) := by
  have hb := sub_pos.mpr hθ
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero.comp hu
  have h₂ := (tendsto_const_nhds (x := log 2)).div_atTop ((tendsto_rpow_atTop hb).comp hu)
  have h₃ := (h₁.add h₂).mul_const logCost
  rw [zero_add,zero_mul] at h₃
  filter_upwards [h₃.eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/(4*C))),
    eventually_gt_atTop 0] with X h hX
  refine (mul_le_mul_of_nonneg_right (log_successor_le hX) logCost_nonneg).trans ?_
  simp only [Function.comp_apply,← add_div,div_mul_eq_mul_div] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  exact (le_div_iff₀ (by positivity)).mpr h.le

private theorem sample (ht : 0 < θ) (hθ : θ < 1) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∃ k M : ℕ, C * (X:ℝ)^θ < (2:ℝ)^k ∧ 2^k*M ≤ X ∧
      log ↑(X+1)*logCost ≤ M ∧ (X:ℝ)^(1-θ)/(4*C) ≤ M := by
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := ((tendsto_rpow_atTop ht).comp hu).const_mul_atTop hc
  have h₂ := ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp hu).atTop_div_const
    (show 0 < 4*C by positivity)
  filter_upwards [log_budget hθ hc,h₁.eventually (eventually_ge_atTop 1),
    h₂.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with X h hv hw hX
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hv (by norm_num : (1:ℝ)<2)
  let M := ⌊(X:ℝ)^(1-θ)/(2*C)⌋₊
  have hm : (X:ℝ)^(1-θ)/(4*C) ≤ M := by
    have hsplit : (X:ℝ)^(1-θ)/(2*C) = 2*((X:ℝ)^(1-θ)/(4*C)) := by ring
    have hh : (X:ℝ)^(1-θ)/(2*C) < (M:ℝ)+1 := Nat.lt_floor_add_one _
    change 1 ≤ (X:ℝ)^(1-θ)/(4*C) at hw
    linarith
  refine ⟨j+1,M,hj',?_,h.trans hm,hm⟩
  have hle : (2:ℝ)^(j+1)*M ≤ X := by
    rw [pow_succ]
    change (2:ℝ)^j ≤ C * (X:ℝ)^θ at hj
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hj (by norm_num : (0:ℝ)≤2))
      (Nat.floor_le (by positivity : (0:ℝ) ≤ (X:ℝ)^(1-θ)/(2*C))) (by positivity)
        (by positivity)).trans_eq ?_
    rw [rpow_sub (by positivity),rpow_one]
    field_simp
  exact_mod_cast hle

/-- Multiples of one power of two alone realize the required order. -/
theorem inverse_lower (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c*(X:ℝ)^(1-topRate/a) ≤ inverseCount m K a X := by
  have ha' := topRate_pos.trans ha
  obtain ⟨C,hC,h⟩ := seed hm K ha'
  refine ⟨1/(8*C),by positivity,?_⟩
  filter_upwards [h,sample (div_pos topRate_pos ha') ((div_lt_one ha').mpr ha) hC]
    with X hp hX
  obtain ⟨k,M,hk,hmX,he,hs⟩ := hX
  refine le_trans ?_ (le_trans (many_small hmX he) ?_)
  · calc
      _ = (X:ℝ)^(1-topRate/a)/(4*C)/2 := by ring
      _ ≤ _ := by gcongr
  unfold inverseCount total
  refine sum_le_sum_of_injOn (fun i => 2^k*i) ?_ ?_ ?_ (fun _ _ _ => bit_nonneg _)
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨by positivity,(Nat.mul_le_mul_left _ hi').trans hmX⟩
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
  by_cases hl : (L (2^k*i+1):ℝ) ≤ 2*(ordinaryK+1)
  · simp only [bit_yes (hp k i hi ((Nat.mul_le_mul_left _ hi').trans hmX) hk hl), bit_yes hl,
      le_refl]
  rw [bit_no hl]
  exact bit_nonneg _

end ArithmeticDerivative.Collision.Ordinary
