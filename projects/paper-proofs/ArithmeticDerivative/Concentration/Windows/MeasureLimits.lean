module

public import ArithmeticDerivative.Concentration.Windows.Subsequences
public import ArithmeticDerivative.Concentration.Windows.Geometric
public import NumberTheory.Distribution.DyadicGaps.Laws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real phase and the measure class of a subsequential gap law
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


open MeasureTheory
variable {m : ℕ} {a u t : ℝ} {X k : ℕ → ℕ} {μ : Measure ℝ}

/-- Every real phase carries at least two distinct probability measures
with exactly the same atoms. Factorial offsets suffice for both. -/
theorem prescribed_grid_pair (hm : 0 < m) (K : ℕ) (ha : topRate < a) (hu : 0 < u) :
    ∃ p q, FullGrid p ∧ FullGrid q ∧
      GapLimit (block m K a) (topRate/a) (atomLaw u p) ∧
      GapLimit (block m K a) (topRate/a) (atomLaw u q) ∧ atomLaw u p ≠ atomLaw u q := by
  let t := (u⁻¹) ^ (topRate/a)⁻¹
  have ht : 0 < t := rpow_pos_of_pos (inv_pos.mpr hu) _
  have he : (t ^ (topRate/a))⁻¹ = u := by
    unfold t
    rw [rpow_inv_rpow (inv_pos.mpr hu).le
      (div_pos topRate_pos (topRate_pos.trans ha)).ne',inv_inv]
  obtain ⟨b,_,_,h₁,h₂,h₃⟩ := (geometric_atoms hm K ha ht).exists
  obtain ⟨f,hf,hg,x,y,hxy,h₄,h₅⟩ := h₁.distinguish h₂ (by positivity) h₃
  have hx (j : ℕ) : Tendsto (fun n : ℕ => ⌊t*base a^(n.factorial+j)⌋₊) atTop atTop :=
    phase_top ha (factorial_top j) (div_pos ht (unit_pos m))
      (X := fun n => ⌊t*base a^(n.factorial+j)⌋₊) (floor_phase m ha (factorial_top j) ht)
  obtain ⟨p,hp,hp'⟩ := geometric_gap_atoms hm K ha (factorial_top b) (factorial_stable b) ht
  obtain ⟨q,hq,hq'⟩ := geometric_gap_atoms hm K ha (factorial_top (b+1)) (factorial_stable (b+1)) ht
  rw [he] at hp hq
  refine ⟨p,q,hp',hq',hp.gapLimit (hx b),hq.gapLimit (hx (b+1)),?_⟩
  intro heq
  have h := hp.integral f hf hg
  rw [heq] at h
  exact hxy.ne ((tendsto_nhds_unique h₄ h).trans (tendsto_nhds_unique (hq.integral f hf hg) h₅))

theorem prescribed_grid (hm : 0 < m) (K : ℕ) (ha : topRate < a) (hu : 0 < u) :
    ∃ p, FullGrid p ∧ GapLimit (block m K a) (topRate/a) (atomLaw u p) := by
  obtain ⟨p,_,hp,_,hl,_⟩ := prescribed_grid_pair hm K ha hu
  exact ⟨p,hp,hl⟩

theorem singular_limits (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ M : Set (Measure ℝ), Cardinal.mk M = Cardinal.continuum ∧
      (∀ μ ∈ M, GapLimit (block m K a) (topRate/a) μ) ∧
      M.Pairwise (fun μ ν => μ ⟂ₘ ν) :=
  continuum_singular (fun _ => prescribed_grid hm K ha)

private theorem half_open (ha : topRate < a) (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      StablePowers k ∧ ∃ t ∈ Set.Ico 1 (base a),
        Tendsto (fun n => (X (φ n):ℝ)/base a^(k n)) atTop (𝓝 t) := by
  obtain ⟨φ,hφ,k,hk,hr,t,ht,h⟩ := stable_subsequence 1 ha hx
  have hu : unitScale 1 = 1 := by simp [unitScale,logPenalty,required_one,stableMod]
  simp only [size_eq,hu,one_mul] at h
  refine ⟨φ,hφ,?_⟩
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    refine ⟨fun n => k n+1,tendsto_atTop_mono (fun _ => Nat.le_succ _) hk,
      hr.succ,1,⟨le_rfl,base_gt ha⟩,?_⟩
    simpa only [div_div,pow_succ,div_self (base_pos a).ne'] using h.div_const (base a)
  exact ⟨k,hk,hr,t,⟨ht.1,h'⟩,h⟩

/-- Every weak subsequential limit has exactly the positive dyadic
atoms in a canonical unit. The right endpoint of the geometric phase
is folded onto the left before passing to gap frequencies. -/
theorem canonical_grid (hm : 0 < m) {K : ℕ} (ha : topRate < a)
    (h : GapLimit (block m K a) (topRate/a) μ) :
    ∃ u ∈ Set.Ioc (1/2:ℝ) 1, ∃ p, FullGrid p ∧ μ = atomLaw u p := by
  obtain ⟨hμ,X,hX,h⟩ := h
  obtain ⟨φ,hφ,k,hk,hr,t,ht,h₁⟩ := half_open ha hX.tendsto_atTop
  have ht' := zero_lt_one.trans_le ht.1
  have hu := unit_pos m
  have h₂ : Tendsto (fun n => (X (φ n):ℝ)/size m a (k n)) atTop (𝓝 (t/unitScale m)) := by
    refine (h₁.div_const (unitScale m)).congr fun n => ?_
    rw [div_div,size_eq,mul_comm]
  have hpos := div_pos ht' hu
  obtain ⟨p,hp⟩ := gap_law hm K ha hk hr hpos (X := X ∘ φ) h₂
  have hf := atoms_iff hm ha hk hpos (X := X ∘ φ) h₂ hp
  rw [div_mul_cancel₀ _ hu.ne'] at hp
  let u := (t ^ (topRate/a))⁻¹
  have hθ := div_pos topRate_pos (topRate_pos.trans ha)
  have h₃ : t ^ (topRate/a) < 2 :=
    (rpow_lt_rpow ht'.le ht.2 hθ).trans_eq (base_theta ha)
  have hun : u ∈ Set.Ioc (1/2:ℝ) 1 :=
    ⟨by rw [one_div]; exact (inv_lt_inv₀ zero_lt_two (rpow_pos_of_pos ht' _)).mpr h₃,
      inv_le_one_of_one_le₀ (one_le_rpow ht.1 hθ.le)⟩
  refine ⟨u,hun,p,hf,?_⟩
  let : IsProbabilityMeasure (atomLaw u p) := hp.probability
  apply probability_ext
  intro f hc hb
  exact tendsto_nhds_unique ((h f hc hb).comp hφ.tendsto_atTop) (hp.integral f hc hb)

/-- The real phase, taken modulo doubling, is recoverable even if
the numerical values of the atom weights are forgotten. -/
theorem unique_grid (hm : 0 < m) {K : ℕ} (ha : topRate < a)
    (h : GapLimit (block m K a) (topRate/a) μ) :
    ∃! u : ℝ, u ∈ Set.Ioc (1/2:ℝ) 1 ∧ ∃ p, FullGrid p ∧ μ = atomLaw u p := by
  obtain ⟨u,hu,p,hp,he⟩ := canonical_grid hm ha h
  refine ⟨u,⟨hu,p,hp,he⟩,?_⟩
  rintro v ⟨hv,q,hq,hv'⟩
  apply (atomLaw_equivalent_iff hq hp hv hu).mp
  rw [← he,← hv']
  exact ⟨Measure.AbsolutelyContinuous.rfl,Measure.AbsolutelyContinuous.rfl⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
