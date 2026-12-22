module

public import NumberTheory.Distribution.DyadicMixture.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing the atomic laws over one period
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicMixture

open Real Filter Topology MeasureTheory
open scoped Classical


variable {p : ℝ → ℚ → ℝ} {f : ℝ → ℝ}

def expectation (p : ℝ → ℚ → ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∑' d : ℚ, p s d * f (position d s)

theorem periodic (h : ∀ s d, p (s+1) (2*d) = p s d) (f : ℝ → ℝ) :
    Function.Periodic (expectation p f) 1 := by
  intro s
  unfold expectation
  rw [← (Equiv.mulLeft₀ (2:ℚ) (by norm_num)).tsum_eq]
  refine tsum_congr fun d => ?_
  change p (s+1) (2*d) * f (position (↑(2*d:ℚ)) (s+1)) = _
  rw [h,Rat.cast_mul,Rat.cast_ofNat]
  have he : position (2*(d:ℝ)) (s+1) = position d s := by
    rw [position,position,mul_add,mul_one,exp_add,exp_neg,exp_log (by norm_num)]
    ring
  rw [he]

private def timeTerm (p : ℝ → ℚ → ℝ) (f : ℝ → ℝ) (d : ℚ) (s : ℝ) :=
  band s * p s d * f (position d s)

private def spaceTerm (p : ℝ → ℚ → ℝ) (f : ℝ → ℝ) (d : ℚ) (x : ℝ) :=
  contribution d (fun s => p s d) x * f x

private theorem time_eq (p : ℝ → ℚ → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    (∑' d, timeTerm p f d s) = band s * expectation p f s := by
  simp only [timeTerm,mul_assoc,tsum_mul_left,expectation]

private theorem space_eq (p : ℝ → ℚ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (∑' d, spaceTerm p f d x) = density p x * f x := by
  simp only [spaceTerm,tsum_mul_right,density_eq]

private theorem time_cont (hp : Weights p) (hf : Continuous f) (d : ℚ) :
    Continuous (timeTerm p f d) :=
  (band_continuous.mul (hp.continuous d)).mul
    (hf.comp (show Continuous (position d) by unfold position; fun_prop))

private theorem change (hp : Weights p) (hf : Continuous f) (d : ℚ) :
    Integrable (spaceTerm p f d) volume ∧ (∫ x, spaceTerm p f d x) =
      ∫ s in Set.Ioc (-1:ℝ) 1, timeTerm p f d s := by
  by_cases hd : 0 < d
  · rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact local_integral (by exact_mod_cast hd : 0 < (d:ℝ)) (hp.continuous d) hf
  have he : spaceTerm p f d = fun _ => 0 := by
    ext; simp [spaceTerm,contribution,hp.zero (le_of_not_gt hd)]
  simp [he,timeTerm,hp.zero (le_of_not_gt hd)]

private theorem integral_norm_sum {ι : Type*} {μ : Measure ℝ} {G : ι → ℝ → ℝ}
    (hp : ∀ i x, 0 ≤ G i x) (hs : Summable (fun i => ∫ x, G i x ∂μ))
    (hi : ∀ i, Integrable (G i) μ) [Countable ι] :
    (∫ x, ∑' i, G i x ∂μ) = ∑' i, ∫ x, G i x ∂μ := by
  apply (integral_tsum_of_summable_integral_norm hi _).symm
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hp _ _)] using hs


/-- The density is independent of the test. In phase coordinates
the mixture is the uniform integral of the atomic expectations. -/
theorem Weights.integral (hp : Weights p)
    (h : ∀ s d, p (s+1) (2*d) = p s d) (hf : Continuous f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, density p x * f x) = ∫ s in (0:ℝ)..1, expectation p f s := by
  obtain ⟨v,hv,hv'⟩ := hp.envelope
  have h₀ (d : ℚ) (s : ℝ) : 0 ≤ timeTerm p f d s :=
    mul_nonneg (mul_nonneg (band_nonneg _) (hp.nonneg _ _)) (hb _).1
  have h₁ (d : ℚ) (s : ℝ) : timeTerm p f d s ≤ v d :=
    (mul_le_of_le_one_right (mul_nonneg (band_nonneg _) (hp.nonneg _ _)) (hb _).2).trans
      (hp.band_le_weight s d hv')
  have h₂ (d : ℚ) (x : ℝ) : 0 ≤ spaceTerm p f d x := by
    apply mul_nonneg _ (hb _).1
    unfold contribution
    split
    · rename_i hx
      exact div_nonneg (mul_nonneg (band_nonneg _) (hp.nonneg _ _)) (mul_pos log_two_pos hx).le
    exact le_rfl
  have he : (-1:ℝ) ≤ 1 := by norm_num
  have hi (d : ℚ) := (time_cont hp hf d).intervalIntegrable (μ := volume) (-1) 1
  have ht : Continuous (fun s => band s * expectation p f s) := by
    simp_rw [← time_eq]
    exact continuous_tsum (time_cont hp hf) hv fun d s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h₀ d s)]
      exact h₁ d s
  have hs : Summable (fun d => ∫ s in Set.Ioc (-1:ℝ) 1, timeTerm p f d s) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg (h₀ d)) ?_
      (hv.mul_left (1-(-1)))
    intro d
    rw [← intervalIntegral.integral_of_le he]
    have hm := intervalIntegral.integral_mono_on he (hi d)
      (intervalIntegrable_const (c := v d)) (fun s _ => h₁ d s)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hm
  have hs' : Summable (fun d => ∫ x, spaceTerm p f d x) := hs.congr fun d => (change hp hf d).2.symm
  rw [← integrate_period (periodic h f) (ht.intervalIntegrable _ _),
    intervalIntegral.integral_of_le he]
  simp_rw [← space_eq,← time_eq]
  rw [integral_norm_sum h₂ hs' (fun d => (change hp hf d).1),
    integral_norm_sum h₀ hs (fun d => (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mp (hi d))]
  exact tsum_congr fun d => (change hp hf d).2

theorem Weights.probability (hp : Weights p) (h : ∀ s d, p (s+1) (2*d) = p s d) :
    Integrable (density p) volume ∧ (∫ x, density p x) = 1 := by
  have he := hp.integral h (f := fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [mul_one,expectation,fun s => (hp.total s).tsum_eq,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at he
  refine ⟨?_,he⟩
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans he)

end NumberTheory.Distribution.DyadicMixture
