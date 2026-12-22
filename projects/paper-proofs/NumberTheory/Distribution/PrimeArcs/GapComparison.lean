module

public import NumberTheory.Distribution.PrimeArcs.RefinedGrid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict separation of two finite gap experiments

Uniformity in the grid mesh and in the valuation cutoffs lets us
pass the same positive margin through both limiting operations.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Real Finset Filter Topology

theorem blocks_sum (D M : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (D*M), f i = ∑ n ∈ range M, ∑ i ∈ range D, f (D*n+i) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem grid_avg (s : Finset ℕ) (E : ℕ → ℕ) (N j : ℕ) (β T : ℝ) (u : Bool) :
    (2:ℝ)^j * avg (2^j*modulus N s) (link β s E N j T u) =
      avg (modulus N s) (cells β s E N j T u) := by
  unfold avg cells
  rw [blocks_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_div,
    ← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]

theorem link_mod {s : Finset ℕ} {E : ℕ → ℕ} {N j : ℕ}
    (he : ∀ p ∈ s, E p ≤ N) (β T : ℝ) (u : Bool) {i k : ℕ}
    (h : i ≡ k [MOD 2^j*modulus N s]) :
    link β s E N j T u i = link β s E N j T u k := by
  unfold link Moving.word
  simp only [value_mod he β j u h, fun l => value_mod he β j u (h.add_right l)]

private theorem dominate {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ L : ℕ in atTop, 0 < c/108^L - 2*C/256^L := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 108/256)
    (by norm_num : (108:ℝ)/256 < 1)
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < c/(2*C)))] with L hl
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hl
  rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm _ ((108:ℝ)^L)]
  exact hl

/-- For every sufficiently high band of thresholds, the normalized
frequency of consecutive pairs one unit apart increases by a fixed
positive amount when the odd multiplier changes from one to two. -/
theorem gap_comparison {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∀ᶠ L : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ,
      ∀ {s : Finset ℕ} {E : ℕ → ℕ} {N : ℕ} {T : ℝ}, 3 ∈ s →
      (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, E p ≤ N) →
      J ≤ E 3 → (L:ℝ) ≤ T → T ≤ L+2 → ∀ j : ℕ,
      δ ≤ (2:ℝ)^j * avg (2^j*modulus N s) (link β s E N j T true) -
          (2:ℝ)^j * avg (2^j*modulus N s) (link β s E N j T false) := by
  obtain ⟨C,hC,hp⟩ := penalty_bound
  obtain ⟨c,hc,h⟩ := gain_uniform hβ hβ'
  filter_upwards [h,dominate hc hC] with L hL hpos
  obtain ⟨J,hJ⟩ := hL
  refine ⟨_,hpos,J,?_⟩
  intro s E N T h₃ hs he hj ht hu j
  have h₁ := avg_mono (P := modulus N s)
    (fun n => (cells_bounds (E := E) (N := N) (j := j) hs hβ.le ht true n).1)
  have h₂ := avg_mono (P := modulus N s)
    (fun n => (cells_bounds (E := E) (N := N) (j := j) hs hβ.le ht false n).2)
  rw [avg_add] at h₁ h₂
  rw [grid_avg,grid_avg]
  have hg := hJ h₃ hs he hj ht hu
  have hx := hp hs he L j
  linarith only [hg,h₁,h₂,hx,show 2*C/256^L = 2*(C/256^L) by ring]

end NumberTheory.Distribution.PrimeArcs.Pair
