module

public import ArithmeticDerivative.Concentration.Windows.LogarithmicLaw
public import ArithmeticDerivative.Concentration.Windows.MeasureLimits
public import ArithmeticDerivative.Concentration.Windows.WindowMeans
public import NumberTheory.Distribution.DyadicGaps.Empirical

/-!
# Weak limits of the empirical gap measures

This is the measure formulation of Theorem 1.3 of the counting manuscript.
The finite congruence arguments used here do not require identifying the
local process with the manuscript's model of random p-adic digits.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Real Filter Topology Phase NumberTheory.Distribution.DyadicGaps MeasureTheory

/-- Equal weights on consecutive gaps in (X,2X], scaled by X^(H/a).
If there are no gaps, the law is the point mass at zero. -/
def gapMeasure (m K : ℕ) (a : ℝ) := sample (block m K a) (topRate/a)

/-- The unbundled measure ν occurs as a subsequential weak limit. -/
def Occurs (μ : ℕ → ProbabilityMeasure ℝ) (ν : Measure ℝ) : Prop :=
  ∃ p : ProbabilityMeasure ℝ, (p : Measure ℝ) = ν ∧ SubsequenceLaw μ p

/-- Three kinds of averaging. In each case the cutoff is sampled first,
then a consecutive gap is chosen uniformly within that window. -/
structure GapLaws (μ : ℕ → ProbabilityMeasure ℝ) (B : ℝ) : Prop where
  phase : ∀ ν, Occurs μ ν →
    ∃! r : ℝ, r ∈ Set.Ioc (1/2:ℝ) 1 ∧ ∃ p, FullGrid p ∧ ν = atomLaw r p
  distinct : ∀ r : ℝ, 0 < r → ∃ p q, FullGrid p ∧ FullGrid q ∧
    Occurs μ (atomLaw r p) ∧ Occurs μ (atomLaw r q) ∧ atomLaw r p ≠ atomLaw r q
  singular : ∃ M : Set (Measure ℝ), Cardinal.mk M = Cardinal.continuum ∧
    (∀ ν ∈ M, Occurs μ ν) ∧ M.Pairwise (fun ν ρ => ν ⟂ₘ ρ)
  geometric : ∀ t : ℝ, 0 < t →
    let seq := fun k : ℕ => μ ⌊t * B^k⌋₊
    (∀ ν, ¬Tendsto seq atTop (𝓝 ν)) ∧
      ∃ (ν : ProbabilityMeasure ℝ) (r : ℝ) (p : ℚ → ℝ), 0 < r ∧ FullGrid p ∧
        (ν : Measure ℝ) = atomLaw r p ∧ Tendsto (ordinary seq) atTop (𝓝 ν)
  cesaro : ∀ ν, ¬Tendsto (ordinary μ) atTop (𝓝 ν)
  log_mean : ∃ (ν : ProbabilityMeasure ℝ) (g : ℝ → ℝ),
    Integrable g volume ∧ (∫ x, g x) = 1 ∧ (∀ x ≤ 0, g x = 0) ∧
    ContDiffOn ℝ 1 g (Set.Ioi 0) ∧ (∀ x > 0, 0 < g x) ∧
    (ν : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
    Tendsto (logarithmic μ) atTop (𝓝 ν)

variable {m : ℕ} {a : ℝ}

theorem gap_laws (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    GapLaws (gapMeasure m K a) (base a) := by
  have hs : ∀ᶠ N in atTop, 2 ≤ (block m K a N).card := by
    have ht := (concentrated hm K ha).card_top ((div_lt_one (topRate_pos.trans ha)).mpr ha)
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with N hN
    exact_mod_cast (show (2:ℝ) ≤ (block m K a N).card from hN)
  have he (ν : Measure ℝ) : Occurs (gapMeasure m K a) ν ↔ GapLimit (block m K a) (topRate/a) ν :=
    empirical_iff hs
  refine ⟨fun _ h => unique_grid hm ha ((he _).mp h),?_,?_,?_,
    no_ordinary_limit hs (no_cesaro_gap_limit hm K ha),?_⟩
  · intro r hr
    obtain ⟨p,q,hp,hq,hl,hl',hne⟩ := prescribed_grid_pair hm K ha hr
    exact ⟨p,q,hp,hq,(he _).mpr hl,(he _).mpr hl',hne⟩
  · obtain ⟨M,hM,hν,hsing⟩ := singular_limits hm K ha
    exact ⟨M,hM,fun ν h => (he ν).mpr (hν ν h),hsing⟩
  · intro t ht
    have hx : Tendsto (fun k : ℕ => ⌊t * base a^k⌋₊) atTop atTop :=
      phase_top ha (k := id) tendsto_id (div_pos ht (unit_pos m)) (floor_phase m ha tendsto_id ht)
    obtain ⟨p,hp,hat⟩ := geometric_mean_atoms hm K ha ht
    obtain ⟨ν,hν,ht'⟩ := hp.ordinary hs hx
    exact ⟨no_sample_limit hs hx (no_geometric_gap_limit hm K ha ht),
      ν,_,p,inv_pos.mpr (rpow_pos_of_pos ht _),hat,hν,ht'⟩
  · obtain ⟨g,hi,hmass,h₀,hc,hp,hl⟩ := logarithmic_gap_law hm K ha
    have hn (x : ℝ) : 0 ≤ g x :=
      (le_or_gt x 0).elim (fun h => (h₀ x h).ge) (fun h => (hp x h).le)
    obtain ⟨ν,hν,ht⟩ := logarithmic_limit hs hi hmass hn hl
    exact ⟨ν,g,hi,hmass,h₀,hc,hp,hν,ht⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
