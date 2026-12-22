module

public import NumberTheory.Correlations.CompositeMinimum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import NumberTheory.PrimePairs.Counts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic size of the minimum composite gap

The exact pair is known for every M ≥ 9. The prime number theorem
places its base asymptotically at the square root of the cutoff.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations

open Finset Filter Real Topology PrimePairs

private theorem near {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ u*x < p ∧ (p:ℝ) ≤ x := by
  have h (v : ℝ) (hv : 0 ≤ v) :
      Tendsto (primeCount 1 1 v) atTop (𝓝 v) := by
    simpa using primeCount_limit (m := 1) (a := 1) (by decide) (by decide) hv
  filter_upwards [eventually_gt_atTop 1,(h u hu).eventually_lt (h 1 zero_le_one) hu'] with x hx hlt
  have hx' := zero_lt_one.trans hx
  have hn : ¬ primes 1 1 (1*x) ⊆ primes 1 1 (u*x) := by
    intro hs
    exact hlt.not_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
      (div_nonneg (log_nonneg hx.le) hx'.le))
  obtain ⟨p,hp,ho⟩ := Finset.not_subset.mp hn
  obtain ⟨hp,hc,hb⟩ := (mem_primes (by positivity)).mp hp
  rw [one_mul] at hb
  exact ⟨p,hp,lt_of_not_ge (fun hl => ho ((mem_primes (by positivity)).mpr ⟨hp,hc,hl⟩)),hb⟩

theorem squarePrime_ratio :
    Tendsto (fun M : ℕ => (squarePrime M:ℝ) / √(M:ℝ)) atTop (𝓝 1) := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_order.mpr ⟨fun u hu => ?_,fun u hu => ?_⟩
  · have hs := near (le_max_right u 0) (max_lt hu zero_lt_one)
    filter_upwards [eventually_gt_atTop 0,ht.eventually hs] with M hM h
    obtain ⟨p,hp,hl,hb⟩ := h
    have hq : (p:ℝ)^2 ≤ M := (Real.le_sqrt (by positivity) (by positivity)).mp hb
    have hm : (p:ℝ) ≤ squarePrime M := by exact_mod_cast le_squarePrime hp (by exact_mod_cast hq)
    apply (le_max_left u 0).trans_lt
    exact (lt_div_iff₀ (by positivity)).mpr (hl.trans_le hm)
  · filter_upwards [eventually_ge_atTop 4] with M hM
    have ⟨_,hs⟩ := squarePrime_spec hM
    have hh : (squarePrime M:ℝ) ≤ √(M:ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hs)
    exact (div_le_one_of_le₀ hh (by positivity)).trans_lt hu


/-- Scaled gap for the candidate pair. -/
theorem square_gap_limit :
    Tendsto (fun M : ℕ => (M:ℝ)^2 * gain (squarePrime M) 2) atTop (𝓝 1) := by
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htop : Tendsto (fun M : ℕ => (squarePrime M:ℝ)) atTop atTop := by
    refine (squarePrime_ratio.pos_mul_atTop zero_lt_one ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact div_mul_cancel₀ _ (by change √(M:ℝ) ≠ 0; positivity)
  have hm : Tendsto (fun M : ℕ => 1 + 2/((squarePrime M:ℝ)-1)) atTop (𝓝 1) := by
    have hu : Tendsto (fun M : ℕ => (squarePrime M:ℝ) - 1) atTop atTop := by
      refine tendsto_atTop.mpr fun x => ?_
      filter_upwards [htop.eventually (eventually_ge_atTop (x+1))] with M h
      exact le_sub_iff_add_le.mpr h
    simpa using (hu.const_div_atTop 2).const_add 1
  have hg := hm.mul ((squarePrime_ratio.inv₀ one_ne_zero).pow 4)
  rw [inv_one,one_pow,mul_one] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with M hM
  have hp : (1:ℝ) < squarePrime M := by exact_mod_cast (squarePrime_spec hM).1.one_lt
  have hn := sub_pos.mpr hp
  have h₀ := zero_lt_one.trans hp
  have hs : 0 < √(M:ℝ) := by positivity
  dsimp only [gain]
  rw [inv_div,div_pow,show (√(M:ℝ))^4 = (M:ℝ)^2 by
    rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (by positivity)]]
  field_simp
  ring

theorem composite_gap_limit :
    Tendsto (fun M : ℕ => (M:ℝ)^2 * compositeGap M) atTop (𝓝 1) := by
  refine square_gap_limit.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with M hM
  rw [compositeGap_eq hM]

end NumberTheory.Correlations
