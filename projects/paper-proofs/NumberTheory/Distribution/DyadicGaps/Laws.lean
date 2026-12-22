module

public import NumberTheory.Distribution.DyadicGaps.Classes
public import NumberTheory.Distribution.DyadicGaps.Phases
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsequential gap laws as probability measures
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps
open Finset
open scoped Classical


open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

/-- Weak convergence along a subsequence. The sample is given by
the finite set s X and gap lengths are divided by X^θ. -/
def GapLimit (s : ℕ → Finset ℕ) (θ : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ X : ℕ → ℕ, StrictMono X ∧
    ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => average (s (X n)) ((X n:ℝ)^θ) f) atTop (𝓝 (∫ x, f x ∂μ))

variable {s : ℕ → Finset ℕ} {θ u : ℝ} {X k : ℕ → ℕ} {p : ℚ → ℝ}
  {μ ν : Measure ℝ}

theorem AtomicLimit.gapLimit (h : AtomicLimit s θ X k u p) (hx : Tendsto X atTop atTop) :
    GapLimit s θ (atomLaw u p) := by
  obtain ⟨φ,hφ,hX⟩ := strictMono_subseq_of_tendsto_atTop hx
  exact ⟨h.probability,_,hX,fun f hf hb => (h.integral f hf hb).comp hφ.tendsto_atTop⟩

theorem probability_ext [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let C := ‖f‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have h₁ (x : ℝ) : (f x + C)/(2*C) ∈ Set.Icc (0:ℝ) 1 := by
    have hx := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_le] at hx
    refine ⟨div_nonneg ?_ (by positivity),(div_le_one (by positivity)).mpr ?_⟩ <;>
      unfold C <;> linarith
  have h₂ := h (fun x => (f x + C)/(2*C)) ((f.continuous.add continuous_const).div_const _) h₁
  rw [integral_div,integral_div,integral_add (f.integrable μ) (integrable_const _),
    integral_add (f.integrable ν) (integrable_const _),integral_const,integral_const,
    probReal_univ,probReal_univ] at h₂
  exact add_right_cancel ((div_left_inj₀ (by positivity : 2*C ≠ 0)).mp h₂)

/-- A family with one limit at every phase contains continuum many
pairwise mutually singular measures. -/
theorem continuum_singular (h : ∀ u : ℝ, 0 < u → ∃ p, FullGrid p ∧
    GapLimit s θ (atomLaw u p)) :
    ∃ M : Set (Measure ℝ), Cardinal.mk M = Cardinal.continuum ∧
      (∀ μ ∈ M, GapLimit s θ μ) ∧ M.Pairwise (fun μ ν => μ ⟂ₘ ν) := by
  obtain ⟨S,hs,hcard,hpair⟩ := irrational_phases (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  have hu (u : S) : 0 < (u:ℝ) := lt_trans (by norm_num : (0:ℝ) < 1/2) (hs u.property).1
  choose p hp hl using fun u : S => h u (hu u)
  let f (u : S) := atomLaw u (p u)
  have hm (u v : S) (hne : u ≠ v) : f u ⟂ₘ f v :=
    (atomLaw_singular_iff (hp u) (hp v) (hu u) (hu v)).mpr
      (hpair u.property v.property (fun he => hne (Subtype.ext he)))
  have hi : Function.Injective f := by
    intro u v he
    by_contra hn
    have hv := hm u v hn
    rw [he,Measure.MutuallySingular.self_iff] at hv
    let : IsProbabilityMeasure (f v) := (hl v).1
    exact IsProbabilityMeasure.ne_zero _ hv
  refine ⟨Set.range f,(Cardinal.mk_range_eq f hi).trans hcard,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact hl u
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ hne
  exact hm u v (fun he => hne (congrArg f he))

end NumberTheory.Distribution.DyadicGaps
