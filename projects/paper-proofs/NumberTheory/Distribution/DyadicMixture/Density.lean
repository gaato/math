module

public import NumberTheory.Distribution.DyadicMixture.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive continuous density from moving dyadic atoms
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicMixture

open Real Filter Topology MeasureTheory
open scoped Classical


/-- The phase weights form a probability vector on the positive
dyadics. The envelope bounds them on the two periods we integrate. -/
structure Weights (p : ℝ → ℚ → ℝ) : Prop where
  nonneg : ∀ s d, 0 ≤ p s d
  total : ∀ s, HasSum (p s) 1
  atoms : ∀ s d, 0 < p s d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j
  continuous : ∀ d, Continuous (fun s => p s d)
  envelope : ∃ v : ℚ → ℝ, Summable v ∧ ∀ s ∈ Set.Icc (-1:ℝ) 1, ∀ d, p s d ≤ v d

variable {p : ℝ → ℚ → ℝ} {v : ℚ → ℝ} {x : ℝ}

theorem Weights.zero (hp : Weights p) {d : ℚ} (hd : d ≤ 0) (s : ℝ) : p s d = 0 := by
  apply le_antisymm _ (hp.nonneg s d)
  by_contra! h
  obtain ⟨j,l,hl,rfl⟩ := (hp.atoms s d).mp h
  exact hd.not_gt (by positivity)

theorem Weights.band_le_weight (hp : Weights p) (s : ℝ) (d : ℚ)
    (hv : ∀ y ∈ Set.Icc (-1:ℝ) 1, ∀ z, p y z ≤ v z) : band s * p s d ≤ v d := by
  by_cases h : |s| ≤ 1
  · exact (mul_le_of_le_one_left (hp.nonneg s d) (band_le s)).trans (hv s (abs_le.mp h) d)
  rw [band_zero (le_of_not_ge h),zero_mul]
  exact (hp.nonneg 0 d).trans (hv 0 (by norm_num) d)

def numerator (p : ℝ → ℚ → ℝ) (d : ℚ) (x : ℝ) :=
  band (coordinate d x) * p (coordinate d x) d

def density (p : ℝ → ℚ → ℝ) (x : ℝ) :=
  if 0 < x then (∑' d, numerator p d x)/(log 2*x) else 0

theorem density_eq (p : ℝ → ℚ → ℝ) (x : ℝ) :
    density p x = ∑' d : ℚ, contribution d (fun s => p s d) x := by
  by_cases hx : 0 < x
  · simp only [density,numerator,contribution,ite_eq_left hx,tsum_div_const]
  simp [density,contribution,hx]

theorem Weights.density_continuous (hp : Weights p) :
    ContinuousOn (density p) (Set.Ioi 0) := by
  obtain ⟨v,hv,h⟩ := hp.envelope
  have hc (d : ℚ) : ContinuousOn (numerator p d) (Set.Ioi 0) := by
    have he : ContinuousOn (coordinate d) (Set.Ioi 0) :=
      (continuousOn_const.sub (continuousOn_id.log fun _ hx => ne_of_gt hx)).div_const _
    exact (band_continuous.comp_continuousOn he).mul ((hp.continuous d).comp_continuousOn he)
  have ht := continuousOn_tsum hc hv (fun d x _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ numerator p d x from
      mul_nonneg (band_nonneg _) (hp.nonneg _ _))]
    exact hp.band_le_weight _ d h)
  refine (ht.div (continuousOn_const.mul continuousOn_id)
    (fun x hx => (mul_pos log_two_pos hx).ne')).congr ?_
  exact fun _ hx => ite_eq_left hx

private theorem two_power (n : ℤ) :
    ∃ j l : ℕ, 0 < l ∧ (2:ℚ)^n = (l:ℚ)/2^j := by
  cases n with
  | ofNat n => exact ⟨0,2^n,by positivity,by simp⟩
  | negSucc n => exact ⟨n+1,1,one_pos,by simp [zpow_negSucc]⟩

theorem Weights.density_pos (hp : Weights p) (hx : 0 < x) : 0 < density p x := by
  obtain ⟨v,hv,h⟩ := hp.envelope
  have hn (d : ℚ) : 0 ≤ numerator p d x := mul_nonneg (band_nonneg _) (hp.nonneg _ _)
  have hs := Summable.of_nonneg_of_le hn (fun d => hp.band_le_weight _ d h) hv
  rw [density,ite_eq_left hx]
  let n := ⌊log x / log 2⌋
  have hc : |coordinate (↑((2:ℚ)^n)) x| < 1 := by
    rw [coordinate,Rat.cast_zpow,Rat.cast_ofNat,log_zpow,sub_div,
      mul_div_cancel_right₀ _ log_two_pos.ne',abs_lt]
    have h₁ : (n:ℝ) ≤ log x/log 2 := Int.floor_le _
    have h₂ : log x/log 2 < n+1 := Int.lt_floor_add_one _
    constructor <;> linarith
  exact div_pos (hs.tsum_pos hn ((2:ℚ)^n)
    (mul_pos (band_pos hc) ((hp.atoms _ _).mpr (two_power n)))) (mul_pos log_two_pos hx)

end NumberTheory.Distribution.DyadicMixture
