module

public import NumberTheory.Distribution.DyadicGaps.Laws
public import NumberTheory.Distribution.DyadicGaps.Averaging
public import NumberTheory.Distribution.Means
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical gap laws as probability measures

The analytic estimates use tests with values in [0,1]. Here we pass to
weak convergence in the topology on probability measures and use a point
mass at zero for a sample with no gaps.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset MeasureTheory Filter Topology
open scoped ENNReal

/-- Convergence on continuous [0,1]-valued tests suffices. -/
theorem weak_iff {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} :
    Tendsto μ atTop (𝓝 ν) ↔ ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(ν : Measure ℝ))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f hf hb
    exact h (BoundedContinuousFunction.ofNormedAddCommGroup f hf 1 fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
      exact (hb x).2)
  intro h f
  let C := ‖f‖+1
  have hc : 0 < C := by unfold C; positivity
  let g (x : ℝ) := (f x+C)/(2*C)
  have hg (x : ℝ) : g x ∈ Set.Icc (0:ℝ) 1 := by
    have hx := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_le] at hx
    exact ⟨div_nonneg (by unfold C; linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by unfold C; linarith)⟩
  have hid (p : ProbabilityMeasure ℝ) :
      (∫ x, g x ∂(p : Measure ℝ)) * (2*C) - C = ∫ x, f x ∂(p : Measure ℝ) := by
    unfold g
    rw [integral_div,integral_add (f.integrable _) (integrable_const _),
      integral_const,probReal_univ,one_smul,div_mul_cancel₀ _ (by positivity),add_sub_cancel_right]
  have ht :=
    ((h g ((f.continuous.add continuous_const).div_const _) hg).mul_const (2*C)).sub_const C
  rw [hid] at ht
  exact ht.congr (fun n => hid (μ n))

/-- A mixture on a finite set. The zero-weight case is the atom at zero. -/
def mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (μ : ι → ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨if 0 < ∑ i ∈ s, w i then
      (ENNReal.ofReal (∑ i ∈ s, w i))⁻¹ •
        ∑ i ∈ s, ENNReal.ofReal (w i) • (μ i : Measure ℝ)
    else Measure.dirac 0, by
    split
    · rename_i h
      constructor
      rw [smul_apply,sum_apply]
      simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg hw]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top
    · infer_instance⟩

theorem mix_integral {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (μ : ι → ProbabilityMeasure ℝ) (h : 0 < ∑ i ∈ s, w i)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂(mix s w hw μ : Measure ℝ)) =
      (∑ i ∈ s, w i * ∫ x, f x ∂(μ i : Measure ℝ)) / ∑ i ∈ s, w i := by
  have hi (i) : Integrable f (μ i : Measure ℝ) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
      exact (hb x).2)
  simp only [mix,ite_eq_left h,ProbabilityMeasure.coe_mk]
  rw [integral_smul_measure,integral_finsetSum_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal h.le,smul_eq_mul,div_eq_inv_mul]
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw i hi),smul_eq_mul]
  intro i _
  exact (hi i).smul_measure ENNReal.ofReal_ne_top


/-- Uniform mixture, indexed by the observations (repetitions count). -/
def uniform {ι : Type*} (s : Finset ι) (μ : ι → ProbabilityMeasure ℝ) :=
  mix s (fun _ => 1) (fun _ _ => zero_le_one) μ

theorem uniform_integral {ι : Type*} {s : Finset ι} (hs : 0 < s.card)
    (μ : ι → ProbabilityMeasure ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂(uniform s μ : Measure ℝ)) =
      (∑ i ∈ s, ∫ x, f x ∂(μ i : Measure ℝ)) / s.card := by
  have ht : (0:ℝ) < ∑ _ ∈ s, (1:ℝ) := by simpa using hs
  simpa [uniform] using mix_integral s _ (fun _ _ => zero_le_one) μ ht hf hb

/-- The empirical distribution assigns each successive difference the
same weight. The empty or singleton sample gives the atom at zero. -/
def empirical (s : Finset ℕ) (scale : ℝ) : ProbabilityMeasure ℝ :=
  uniform (starts s) fun i => ⟨Measure.dirac ((gap s i:ℝ)/scale),inferInstance⟩

theorem empirical_empty {s : Finset ℕ} (hs : s.card < 2) (scale : ℝ) :
    (empirical s scale : Measure ℝ) = Measure.dirac 0 := by
  have h : starts s = ∅ := card_eq_zero.mp (by rw [card_starts]; omega)
  simp [empirical,h,uniform,mix]

theorem empirical_integral {s : Finset ℕ} (hs : 2 ≤ s.card) (scale : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂(empirical s scale : Measure ℝ)) = average s scale f := by
  have h : 0 < (starts s).card := by rw [card_starts]; omega
  simpa only [empirical,ProbabilityMeasure.coe_mk,integral_dirac,average] using
    uniform_integral h (fun i => ⟨Measure.dirac ((gap s i:ℝ)/scale),inferInstance⟩) hf hb

/-- Equal weights on the positive integer cutoffs through N. -/
def ordinary (μ : ℕ → ProbabilityMeasure ℝ) (N : ℕ) := uniform (Ioc 0 N) μ

/-- Weights proportional to 1/X on the same cutoffs. -/
def logarithmic (μ : ℕ → ProbabilityMeasure ℝ) (N : ℕ) :=
  mix (Ioc 0 N) (fun X => (X:ℝ)⁻¹) (fun _ _ => by positivity) μ

theorem ordinary_integral (μ : ℕ → ProbabilityMeasure ℝ) {N : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂(ordinary μ N : Measure ℝ)) = mean (fun X => ∫ x, f x ∂(μ X : Measure ℝ)) N := by
  have hs : 0 < (Ioc 0 N).card := by simpa using hN
  rw [ordinary,uniform_integral hs _ hf hb]
  simp [mean,total]

theorem logarithmic_integral (μ : ℕ → ProbabilityMeasure ℝ) {N : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂(logarithmic μ N : Measure ℝ)) =
      logMean (fun X => ∫ x, f x ∂(μ X : Measure ℝ)) N := by
  rw [logarithmic,mix_integral _ _ _ _ (H_pos hN) hf hb]
  simp only [logMean,weighted,H,div_eq_inv_mul]


variable {f g : ℕ → ℝ} {a : ℝ}

private theorem shift_mean (f : ℕ → ℝ) (N : ℕ) :
    mean f N = Moving.cesaro (fun k => f (k+1)) N := by
  rw [mean,total,Moving.cesaro,show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

/-- The two conventions 1,…,N and 0,…,N-1 give equivalent convergence. -/
theorem mean_iff_cesaro :
    Tendsto (mean f) atTop (𝓝 a) ↔ Tendsto (Moving.cesaro f) atTop (𝓝 a) := by
  refine ⟨fun h => ?_,fun h => (Moving.cesaro_succ h).congr fun n => (shift_mean f n).symm⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hs : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht := (h.mul (tendsto_natCast_div_add_atTop (1:ℝ))).add
    (tendsto_const_nhds (x := f 0) |>.div_atTop
      hs)
  rw [mul_one,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [shift_mean,Moving.cesaro,Moving.cesaro,sum_range_succ',Nat.cast_add,Nat.cast_one,
    div_mul_div_cancel₀ (by positivity),add_div]

theorem mean_congr (h : f =ᶠ[atTop] g) (hf : Tendsto (mean f) atTop (𝓝 a)) :
    Tendsto (mean g) atTop (𝓝 a) := by
  have h₀ : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun n hn => (sub_eq_zero.mpr hn).symm)
  have ht := Moving.cesaro_sub (mean_iff_cesaro.mp hf) (Moving.cesaro_of_limit h₀)
  rw [sub_zero] at ht
  apply mean_iff_cesaro.mpr
  simpa using ht

theorem logMean_congr (h : f =ᶠ[atTop] g) (hf : Tendsto (logMean f) atTop (𝓝 a)) :
    Tendsto (logMean g) atTop (𝓝 a) := by
  have h₀ : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun n hn => (sub_eq_zero.mpr hn).symm)
  have ht := hf.sub (logMean_of_mean (mean_iff_cesaro.mpr (Moving.cesaro_of_limit h₀)))
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  simp only [logMean,weighted,sub_div,sum_sub_distrib,sub_sub_cancel]


variable {s : ℕ → Finset ℕ} {θ u : ℝ} {X k : ℕ → ℕ} {p : ℚ → ℝ}

/-- The law at cutoff N on the power scale N^θ. -/
def sample (s : ℕ → Finset ℕ) (θ : ℝ) (N : ℕ) := empirical (s N) ((N:ℝ)^θ)

/-- A weak subsequential limit in the topology of probability measures. -/
def SubsequenceLaw (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∃ X : ℕ → ℕ, StrictMono X ∧ Tendsto (μ ∘ X) atTop (𝓝 ν)

theorem sample_eventually (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card) (θ : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (fun N => ∫ x, f x ∂(sample s θ N : Measure ℝ)) =ᶠ[atTop]
      fun N => average (s N) ((N:ℝ)^θ) f :=
  hs.mono fun _ hn => empirical_integral hn _ hf hb

theorem sample_limit_iff (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card) {ν : ProbabilityMeasure ℝ} :
    SubsequenceLaw (sample s θ) ν ↔ GapLimit s θ (ν : Measure ℝ) := by
  constructor
  · rintro ⟨X,hX,ht⟩
    exact ⟨ν.property,X,hX,fun f hf hb => (weak_iff.mp ht f hf hb).congr'
      ((sample_eventually hs θ hf hb).comp_tendsto hX.tendsto_atTop)⟩
  rintro ⟨_,X,hX,ht⟩
  exact ⟨X,hX,weak_iff.mpr fun f hf hb => (ht f hf hb).congr'
    ((sample_eventually hs θ hf hb).symm.comp_tendsto hX.tendsto_atTop)⟩

/-- A geometric mean law is a limit of the averaged probability measures. -/
theorem MeanLimit.ordinary (h : MeanLimit s θ X k u p)
    (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card) (hx : Tendsto X atTop atTop) :
    ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = atomLaw u p ∧
      Tendsto (ordinary (sample s θ ∘ X)) atTop (𝓝 ν) := by
  have hp : IsProbabilityMeasure (atomLaw u p) := h.total.isProbabilityMeasure_sum_dirac h.nonneg
  refine ⟨⟨_,hp⟩,rfl,weak_iff.mpr fun f hf hb => ?_⟩
  have hi : Integrable f (atomLaw u p) := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  have he : (∫ x, f x ∂atomLaw u p) = ∑' d, p d * f (u*d) := by
    unfold atomLaw at hi ⊢
    rw [integral_sum_measure hi]
    apply tsum_congr
    intro d
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.nonneg d),smul_eq_mul]
  rw [ProbabilityMeasure.coe_mk,he]
  have ht := mean_congr ((sample_eventually hs θ hf hb).symm.comp_tendsto hx)
    (mean_iff_cesaro.mpr (h.weak f hf hb))
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ hn =>
    (ordinary_integral _ hn hf hb).symm)

/-- The logarithmic mixture converges weakly to the measure with density g. -/
theorem logarithmic_limit (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card)
    {g : ℝ → ℝ} (hi : Integrable g volume) (hm : (∫ x, g x) = 1) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (logMean fun N => average (s N) ((N:ℝ)^θ) f) atTop (𝓝 (∫ x, g x * f x))) :
    ∃ ν : ProbabilityMeasure ℝ,
      (ν : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      Tendsto (logarithmic (sample s θ)) atTop (𝓝 ν) := by
  have hp : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (g x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),hm,ENNReal.ofReal_one]
  refine ⟨⟨_,hp⟩,rfl,weak_iff.mpr fun f hf hb => ?_⟩
  rw [ProbabilityMeasure.coe_mk,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  have ht := logMean_congr (sample_eventually hs θ hf hb).symm (h f hf hb)
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ hN =>
    (logarithmic_integral _ hN hf hb).symm)


/-- Every subsequential probability obtained by the test averages is
attained by the empirical measures, and conversely. -/
theorem empirical_iff (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card) {ν : Measure ℝ} :
    (∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) = ν ∧ SubsequenceLaw (sample s θ) μ) ↔
      GapLimit s θ ν := by
  constructor
  · rintro ⟨μ,rfl,h⟩
    exact (sample_limit_iff hs).mp h
  exact fun h => ⟨⟨_,h.1⟩,rfl,(sample_limit_iff hs).mpr h⟩

theorem no_sample_limit (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card) (hx : Tendsto X atTop atTop)
    (h : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ c : ℝ,
      ¬ Tendsto (fun n => average (s (X n)) ((X n:ℝ)^θ) f) atTop (𝓝 c)) :
    ∀ ν : ProbabilityMeasure ℝ, ¬ Tendsto (sample s θ ∘ X) atTop (𝓝 ν) := by
  obtain ⟨f,hf,hb,h⟩ := h
  intro ν ht
  exact h _ ((weak_iff.mp ht f hf hb).congr' ((sample_eventually hs θ hf hb).comp_tendsto hx))

theorem no_ordinary_limit (hs : ∀ᶠ N in atTop, 2 ≤ (s N).card)
    (h : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ c : ℝ,
      ¬ Tendsto (Moving.cesaro fun N => average (s N) ((N:ℝ)^θ) f) atTop (𝓝 c)) :
    ∀ ν : ProbabilityMeasure ℝ, ¬Tendsto (ordinary (sample s θ)) atTop (𝓝 ν) := by
  obtain ⟨f,hf,hb,h⟩ := h
  intro ν ht
  have hm := (weak_iff.mp ht f hf hb).congr'
    ((eventually_gt_atTop 0).mono fun _ hN => ordinary_integral _ hN hf hb)
  exact h _ (mean_iff_cesaro.mp (mean_congr (sample_eventually hs θ hf hb) hm))

end NumberTheory.Distribution.DyadicGaps
