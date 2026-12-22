module

public import NumberTheory.Distribution.DyadicGaps.Escape
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The only limiting law of rescaled gaps is the point mass at zero
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Real Filter Topology Finset

variable {s : ℕ → Finset ℕ} {w : ℕ → ℝ} {θ : ℝ}

private theorem small_mean {t : Finset ℕ} {u δ ε : ℝ}
    (ht : 0 < (starts t).card) (hu : 0 < u) (hd : 0 < δ) (he : 0 < ε)
    {f : ℝ → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ x : ℝ, 0 ≤ x → x < δ → |f x - f 0| < ε) :
    |average t u f - f 0| ≤ ε + meanGap t / u / δ := by
  have h₁ (x : ℝ) (hx : 0 ≤ x) : |f x - f 0| ≤ ε + x / δ := by
    rcases lt_or_ge x δ with h|h
    · exact (hh x hx h).le.trans (le_add_of_nonneg_right (by positivity))
    have h₂ := (one_le_div hd).mpr h
    have h₃ := hf x
    have h₄ := hf 0
    rw [abs_le]
    constructor <;> linarith only [he,h₂,h₃.1,h₃.2,h₄.1,h₄.2]
  have hp : (0:ℝ) < (starts t).card := by positivity
  have hn := hp.ne'
  have h₂ := sum_le_sum (s := starts t) fun i _ => h₁ ((gap t i:ℝ)/u) (by positivity)
  have h₃ := (abs_sum_le_sum_abs ..).trans h₂
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← sum_div,← sum_div] at h₃
  simp only [average,meanGap,id_eq,div_one]
  rw [div_sub' hn,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h₃.trans_eq (by field_simp)

theorem Concentrated.collapse (h : Concentrated s θ) (h₀ : 0 < θ) (h₁ : θ < 1)
    (hw : ∀ᶠ X : ℕ in atTop, 0 < w X)
    (hr : Tendsto (fun X : ℕ => (X:ℝ)^θ / w X) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) (hu : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun X : ℕ => average (s X) (w X) f) atTop (𝓝 (f 0)) := by
  obtain ⟨_,B,_,_,hb⟩ := h.mean_scale h₀ h₁
  obtain ⟨a,b,_,_,hi⟩ := h.band_bound h₀ h₁ (power_scale θ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) _ (half_pos hε)
  have hh (x : ℝ) (hx : 0 ≤ x) (hu : x < δ) : |f x - f 0| < ε/2 := by
    simpa only [Real.dist_eq] using hd (x := x) (by simpa [Real.dist_eq,abs_of_nonneg hx] using hu)
  have hl := (hr.const_mul B).div_const δ
  rw [mul_zero,zero_div] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε)),hb,hi,hw] with X hx hy hz hp
  have hn : (band (s X) ((X:ℝ)^θ) a b).card ≤ (starts (s X)).card :=
    card_le_card (filter_subset ..)
  have ht : 0 < (starts (s X)).card := by omega
  rw [Real.dist_eq]
  apply (small_mean ht hp hδ (half_pos hε) hu hh).trans_lt
  have hv := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hy.2 hp.le) hδ.le
  rw [mul_div_assoc] at hv
  exact (add_lt_add_of_le_of_lt le_rfl (hv.trans_lt hx)).trans_eq (add_halves ε)

/-- Characterization for arbitrary positive divisors, with no regularity
assumption. In the convergent case the limit is given by collapse. -/
theorem Concentrated.converges_iff (h : Concentrated s θ) (hs : Sliding s) (h₀ : 0 < θ)
    (h₁ : θ < 1) (hw : ∀ᶠ X : ℕ in atTop, 0 < w X) :
    Converges s w ↔ Tendsto (fun X : ℕ => (X:ℝ)^θ / w X) atTop (𝓝 0) :=
  ⟨h.vanishing hs h₀ h₁ hw,fun hr f hf hu => ⟨_,h.collapse h₀ h₁ hw hr f hf hu⟩⟩

end NumberTheory.Distribution.DyadicGaps
