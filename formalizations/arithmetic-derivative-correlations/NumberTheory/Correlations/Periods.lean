module

public import NumberTheory.Correlations.Identification
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto

/-!
# Uniform approximation of the injective coefficient by periodic functions
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Filter Topology Real PrimeSeries Distribution

theorem tailBound_zero : Tendsto tailBound atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one,Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have h₂ : Tendsto (fun N : ℕ => (log N)^2 / N) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp ht
  have h₀ : Tendsto (fun N : ℕ => 16 / (N:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hu := ((h₀.add (h₁.const_mul 8)).add h₂).const_mul (8 * logCost^2)
  simp only [mul_zero,add_zero] at hu
  exact hu.congr fun N => by unfold tailBound; ring

theorem pairSum_periodic {a b M : ℕ} (he : a ≡ b [MOD M.factorial]) :
    pairSum a M = pairSum b M := by
  apply sum_congr rfl
  intro z hz
  have hd := Nat.dvd_factorial (modulus_pos z.1) (mem_powers.mp (mem_product.mp hz).1).2
  have hc := he.dvd_iff (dvd_trans (Nat.gcd_dvd_left _ (modulus z.2)) hd)
  rw [chance,chance,overlap,overlap,hc]

theorem coefficient_close {a b M : ℕ} (hm : 0 < M) (he : a ≡ b [MOD M.factorial]) :
    |coefficient a - coefficient b| ≤ tailBound M := by
  have ht := pairSum_periodic he
  exact abs_le.mpr ⟨by linarith [coefficient_le b hm,pairSum_le a M],
    by linarith [coefficient_le a hm,pairSum_le b M]⟩

/-- One period works simultaneously for every shift. -/
theorem uniform_period {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ a b : ℕ, a ≡ b [MOD m] → |coefficient a - coefficient b| < ε := by
  obtain ⟨M,hm,hlt⟩ := ((eventually_gt_atTop 0).and
    (tailBound_zero.eventually (gt_mem_nhds hε))).exists
  exact ⟨M.factorial,Nat.factorial_pos _,fun _ _ he => lt_of_le_of_lt (coefficient_close hm he) hlt⟩

/-- Exact recovery has no uniform positive tolerance, even at a fixed shift. -/
theorem no_isolated_shift (a B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, B < b ∧ 0 < |coefficient a - coefficient b| ∧
      |coefficient a - coefficient b| < ε := by
  obtain ⟨m,hm,he⟩ := uniform_period hε
  have h₁ : B < (B+1)*m := Nat.lt_succ_self B |>.trans_le (Nat.le_mul_of_pos_right _ hm)
  refine ⟨a+(B+1)*m,by omega,abs_pos.mpr (sub_ne_zero.mpr
    (coefficient_injective.ne (by omega))),he _ _ ?_⟩
  simp [Nat.ModEq]

end NumberTheory.Correlations
