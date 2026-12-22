module

public import ArithmeticDerivative.Concentration.Windows.Frequencies
public import NumberTheory.Distribution.Moving.Coherence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous dependence of the mean atom weights on the phase
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical

open NumberTheory.Distribution.Moving

variable {a : ℝ} {m K : ℕ}

def sampleX (a y : ℝ) (k : ℕ) := ⌊base a^y * base a^k⌋₊

theorem variable_floor (m : ℕ) (ha : topRate < a) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {s : ℕ → ℝ} {u : ℝ} (hs : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun n => (sampleX a (s n) (k n):ℝ)/size m a (k n)) atTop
      (𝓝 (base a^u / unitScale m)) := by
  have hb := base_pos a
  have hr := unit_pos m
  have ht := (tendsto_const_nhds (x := base a)).rpow hs (Or.inl hb.ne')
  have h := ht.pos_mul_atTop (rpow_pos_of_pos hb _)
    ((tendsto_pow_atTop_atTop_of_one_lt (base_gt ha)).comp hk)
  have H := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h).mul (ht.div_const (unitScale m))
  rw [one_mul] at H
  refine H.congr fun n => ?_
  simp only [Function.comp_apply,sampleX,size_eq]
  have hp := rpow_pos_of_pos hb (s n)
  field_simp

def phaseFreq (m K : ℕ) (a : ℝ) (d : ℚ) (y : ℝ) (k : ℕ) :=
  frequency (block m K a (sampleX a y k)) k d

theorem frequency_coherent (hm : 0 < m) (K : ℕ) (ha : topRate < a) (d : ℚ) :
    Coherent (phaseFreq m K a d) := by
  intro k hk hres s u hs
  obtain ⟨p,hp⟩ := gap_law hm K ha hk (stable_of_settles hres)
    (div_pos (rpow_pos_of_pos (base_pos a) u) (unit_pos m))
    (X := fun n => sampleX a (s n) (k n)) (variable_floor m ha hk hs)
  exact ⟨_,hp.pointwise d⟩

/-- The phase runs on the whole real line. Adding one to it advances
the cutoff by one geometric step. Locations in natural units contract
by two. -/
def PhaseWeights (m K : ℕ) (a : ℝ) (p : ℝ → ℚ → ℝ) : Prop :=
  ∀ y : ℝ, MeanLimit (block m K a) (topRate/a) (sampleX a y) id
    ((base a ^ y) ^ (topRate/a))⁻¹ (p y) ∧
    ∀ d, 0 < p y d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j

theorem weights_exist (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ p, PhaseWeights m K a p := by
  choose p h using fun y : ℝ => geometric_mean_atoms hm K ha (rpow_pos_of_pos (base_pos a) y)
  exact ⟨p,h⟩

variable {p : ℝ → ℚ → ℝ}

theorem PhaseWeights.continuous (hp : PhaseWeights m K a p)
    (hm : 0 < m) (ha : topRate < a) (d : ℚ) : Continuous fun y => p y d :=
  Coherent.continuous (f := phaseFreq m K a d) (frequency_coherent hm K ha d)
    fun y => (hp y).1.pointwise d

theorem PhaseWeights.scale (hp : PhaseWeights m K a p) (y : ℝ) (d : ℚ) :
    p (y+1) (2*d) = p y d := by
  have h := cesaro_succ ((hp y).1.pointwise d)
  apply tendsto_nhds_unique ((hp (y+1)).1.pointwise (2*d))
  refine h.congr fun N => ?_
  have hs (k : ℕ) : sampleX a (y+1) k = sampleX a y (k+1) := by
    rw [sampleX,sampleX,rpow_add_one (base_pos a).ne',pow_succ',mul_assoc]
  unfold cesaro
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [id_eq,hs,frequency,pow_succ,← div_div,
    div_eq_iff (show (2:ℚ) ≠ 0 by norm_num),mul_comm d 2]

end ArithmeticDerivative.Collision.Ordinary.Windows
