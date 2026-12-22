module

public import ArithmeticDerivative.Concentration.Windows.Populations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct laws in two adjacent factorial sequences

The same real phase gives the same normalizing denominator. But the
numerators at a single gap length differ according to whether the odd
multiplier has settled at one or two.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Finset Real Filter Topology NumberTheory.Distribution
open NumberTheory.Distribution.Moving NumberTheory.Distribution.DyadicGaps
open NumberTheory.Distribution.PrimeArcs.Pair (factor)
open Phase

variable {m K : ℕ} {a t c ε v : ℝ} {k : ℕ → ℕ} {u : Bool} {p : ℚ → ℝ}

private theorem atom_estimate (hm : 0 < m) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hmod : ∀ R, ∀ᶠ n in atTop, 2^k n ≡ factor u [MOD period R])
    (ht : 0 < t) (hc : 0 < c)
    (hs : Tendsto (fun i => ((starts (block m K a (window m a t i))).card:ℝ) /
      scale m a i) atTop (𝓝 c))
    (hp : AtomicLimit (block m K a) (topRate/a) (fun n => window m a t (k n)) k v p)
    (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ R : ℕ in atTop, |p 1*c - meshPopulation a t R j u| ≤ ε := by
  let S n := block m K a (window m a t (k n))
  let C n := ((starts (S n)).card:ℝ) / scale m a (k n)
  have hC : Tendsto C atTop (𝓝 c) := hs.comp hk
  have hpc := (hp.pointwise 1).mul hC
  have h := (window_phase m ha ht).comp hk
  have h' : Tendsto (fun n => (window m a t (k n):ℝ)/size m a (k n)) atTop (𝓝 t) := h
  have hu := unit_pos m
  have hg := (concentrated hm K ha).link_approx ((div_lt_one (topRate_pos.trans ha)).mpr ha)
    (phase_top ha hk ht h') hk (by positivity) (phase_ratio ha ht h')
    (show 0 < ε/3/(c+1) by positivity)
  filter_upwards [hg] with j hj
  filter_upwards [population_estimate hm K ha hk hmod ht (show 0 < ε/3 by positivity) j] with R hR
  obtain ⟨n,hn,hs',hc',h₁,h₂⟩ := (hj.and (hR.and
    ((Metric.tendsto_nhds.mp hpc (ε/3) (by positivity)).and
      ((hC.eventually (lt_mem_nhds hc)).and
        (hC.eventually (gt_mem_nhds (show c < c+1 by linarith))))))).exists
  have hy : |frequency (S n) (k n) 1 - (meshCount m K a t j (k n):ℝ) / (starts (S n)).card| ≤
      ε/3/(c+1) := by
    simpa only [S,meshCount,Nat.cast_pow,Nat.cast_ofNat,div_self (show (2:ℚ)^j ≠ 0 by positivity)] using
      hn (2^j)
  have hd : 0 < ((starts (S n)).card:ℝ) :=
    (mul_pos h₁ (scale_pos m a (k n))).trans_eq (div_mul_cancel₀ _ (scale_pos ..).ne')
  have hb : |frequency (S n) (k n) 1 * C n -
      (meshCount m K a t j (k n):ℝ)/scale m a (k n)| ≤ ε/3 := by
    have hz := mul_le_mul hy h₂.le h₁.le (by positivity)
    rw [← abs_of_pos h₁,← abs_mul,sub_mul,div_mul_cancel₀ _ (by positivity : c+1 ≠ 0)] at hz
    have ht' : (meshCount m K a t j (k n):ℝ) / (starts (S n)).card * C n =
        (meshCount m K a t j (k n):ℝ)/scale m a (k n) := by
      unfold C
      field_simp
    rw [ht'] at hz
    exact hz
  rw [Real.dist_eq] at hc'
  change |frequency (S n) (k n) 1 * C n - p 1*c| < ε/3 at hc'
  rw [abs_sub_comm] at hc'
  exact (abs_sub_le _ _ _).trans ((add_le_add hc'.le
    ((abs_sub_le _ _ _).trans (add_le_add hb hs'))).trans (by linarith))


/-- The limiting atom at one coarse step has strictly higher mass
for the odd multiplier two than for one, at every sufficiently large
real phase. The denominator of the empirical distribution has the
same asymptotic for both samples. -/
theorem factorial_separation (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∀ᶠ t : ℝ in atTop, ∃ p₀ p₁ : ℚ → ℝ,
      AtomicLimit (block m K a) (topRate/a) (fun n => window m a t n.factorial)
        Nat.factorial ((t * unitScale m) ^ (topRate/a))⁻¹ p₀ ∧
      AtomicLimit (block m K a) (topRate/a) (fun n => window m a t (n.factorial+1))
        (fun n => n.factorial+1) ((t * unitScale m) ^ (topRate/a))⁻¹ p₁ ∧ p₀ 1 < p₁ 1 := by
  filter_upwards [population_separation ha,eventually_gt_atTop 0] with t h ht
  obtain ⟨δ,hδ,hsep⟩ := h
  obtain ⟨c,hc,hs⟩ := start_phase hm K ha (k := id) tendsto_id ht (X := window m a t)
    (window_phase m ha ht)
  have hf := factorial_top 0
  have h₁ := factorial_top 1
  have hw (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hr : StablePowers k) :=
    gap_law hm K ha hk hr ht (X := fun n => window m a t (k n)) ((window_phase m ha ht).comp hk)
  obtain ⟨p₀,h₀⟩ := hw _ hf (factorial_stable 0)
  obtain ⟨p₁,h₁'⟩ := hw _ h₁ (factorial_stable 1)
  refine ⟨p₀,p₁,h₀,h₁',?_⟩
  have he : 0 < δ/3 := by positivity
  have hA := atom_estimate hm ha hf (u := false) (fun R => by
    simpa [factor] using factorial_residues 0 (period_pos R) (period_odd R))
    ht hc hs h₀ he
  have hB := atom_estimate hm ha h₁ (u := true) (fun R => by
    simpa [factor] using factorial_residues 1 (period_pos R) (period_odd R))
    ht hc hs h₁' he
  obtain ⟨j,hj,hj'⟩ := (hA.and hB).exists
  obtain ⟨R,hR,hR',hS⟩ := (hj.and (hj'.and hsep)).exists
  apply (mul_lt_mul_iff_left₀ hc).mp
  linarith only [hδ,(abs_le.mp hR).2,(abs_le.mp hR').1,hS j]

end ArithmeticDerivative.Collision.Ordinary.Windows
