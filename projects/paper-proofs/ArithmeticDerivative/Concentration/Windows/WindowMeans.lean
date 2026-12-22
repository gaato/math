module

public import ArithmeticDerivative.Concentration.Windows.Subsequences
public import ArithmeticDerivative.Concentration.Windows.Geometric
public import NumberTheory.Distribution.Moving.Coherence
public import NumberTheory.Distribution.Moving.SlowVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging over consecutive windows preserves nonconvergence
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical

open NumberTheory.Distribution.Moving

variable {m : ℕ} {a : ℝ} {f : ℝ → ℝ}

/-- A relative perturbation of the cutoff tending to zero has no effect
on the limiting test averages, even if the phase does not converge. -/
theorem gap_slow_variation (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    SlowVariation (fun X => average (block m K a X) ((X:ℝ)^(topRate/a)) f) := by
  intro X Y hx hy
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,hφ,k,hk,hres,t,ht,h⟩ := stable_subsequence m ha (hx.comp hψ)
  let i := ψ ∘ φ
  let Z (n : ℕ) := if n % 2 = 0 then X (i n) else Y (i n)
  have ht' := zero_lt_one.trans_le ht.1
  have hi := hψ.comp hφ.tendsto_atTop
  have hY : Tendsto (fun n => (Y (i n):ℝ)/size m a (k n)) atTop (𝓝 t) := by
    have h' := (hy.comp hi).mul h
    rw [one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [(hx.comp hi).eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply] at hn ⊢
    exact div_mul_div_cancel₀ (by positivity)
  have hz : Tendsto (fun n => (Z n:ℝ)/size m a (k n)) atTop (𝓝 t) := by
    refine (h.if' (p := fun n => n % 2 = 0) hY).congr fun n => ?_
    unfold Z i
    split <;> rfl
  obtain ⟨p,hp⟩ := gap_law hm K ha hk hres ht' (X := X ∘ i) h
  obtain ⟨q,hq⟩ := gap_law hm K ha hk hres ht' (X := Y ∘ i) hY
  obtain ⟨r,hr⟩ := gap_law hm K ha hk hres ht' (X := Z) hz
  have he := interleaved_limit (hp.weak f hf hb) (hq.weak f hf hb) (hr.weak f hf hb)
    (fun n => by simp [Z]) (fun n => by simp [Z])
  have hl := (hq.weak f hf hb).sub (hp.weak f hf hb)
  rw [he,sub_self] at hl
  exact ⟨φ,hl⟩

/-- Unlike the mean over geometric exponents, the ordinary mean over
integer cutoffs does not converge. The same continuous test distinguishes
the factorial subsequences and obstructs ordinary averaging. -/
theorem no_cesaro_gap_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ c : ℝ,
      ¬ Tendsto (cesaro fun X => average (block m K a X) ((X:ℝ)^(topRate/a)) f)
        atTop (𝓝 c) := by
  obtain ⟨f,hf,hb,h⟩ := no_geometric_gap_limit hm K ha (show (0:ℝ) < 1 by norm_num)
  have hx := phase_top ha (k := id) tendsto_id (div_pos one_pos (unit_pos m))
    (floor_phase m ha tendsto_id one_pos)
  exact ⟨f,hf,hb,fun c hc => h c (((gap_slow_variation hm K ha hf hb).tendsto_iff.mp hc).comp hx)⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
