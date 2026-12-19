module

public import NumberTheory.Distribution.DyadicGaps.Scale
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The empirical mean of consecutive gaps

Concentration on grids puts most gaps between two fixed multiples
of the natural scale. Their total length is at most the length of
the ambient interval. Together these estimates bound the mean.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Real Filter Topology Finset Classical

variable {s : ℕ → Finset ℕ} {w : ℕ → ℝ} {θ : ℝ}

/-- Starts of consecutive gaps whose normalized lengths are in [a,b]. -/
def band (t : Finset ℕ) (v a b : ℝ) :=
  (starts t).filter fun i => (gap t i:ℝ)/v ∈ Set.Icc a b

theorem Concentrated.band_bound (h : Concentrated s θ) (h₀ : 0 < θ) (h₁ : θ < 1)
    (hw : ComparableScale w θ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ X : ℕ in atTop,
      0 < (s X).card ∧ 3*(s X).card ≤ 4*(band (s X) (w X) a b).card := by
  obtain ⟨u,hu,M,hM,hh⟩ := h.grids h₁ hw
  have ht := hw.tendsto h₀
  refine ⟨u,4*u*M,hu,by positivity,?_⟩
  filter_upwards [hh,ht.eventually (eventually_gt_atTop 0),
    (ht.const_mul_atTop (by positivity : (0:ℝ)<2*u)).eventually (eventually_ge_atTop 1)]
    with X hX hp hx
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  rw [pow_succ] at hl
  have ha : u < (2:ℝ)^k / w X := (lt_div_iff₀ hp).mpr (by linarith only [hl])
  have hb : (2:ℝ)^k / w X < 4*u :=
    ((div_le_iff₀ hp).mpr hk).trans_lt (by linarith only [hu])
  obtain ⟨hn,hr⟩ := hX k ⟨ha,hb⟩
  refine ⟨hn,hr.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  obtain ⟨hs,d,hd,he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hs,?_⟩
  obtain ⟨hl,hr⟩ := mem_Icc.mp hd
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_right_comm]
  have hq := hu.trans ha
  exact ⟨ha.le.trans (le_mul_of_one_le_right hq.le (by exact_mod_cast hl)),
    mul_le_mul hb.le (by exact_mod_cast hr) (by positivity) (by positivity)⟩

theorem Concentrated.card_top (h : Concentrated s θ) (ht : θ < 1) :
    Tendsto (fun X => ((s X).card:ℝ)) atTop atTop := by
  obtain ⟨C,hc,hs⟩ := h
  have hX := (tendsto_rpow_atTop (sub_pos.mpr ht)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop_mono' _ _ (hX.atTop_div_const hc)
  filter_upwards [hs,eventually_gt_atTop 0] with X hh hx
  change (X:ℝ)^(1-θ) / C ≤ _
  rw [div_le_iff₀' hc,← mul_le_mul_iff_left₀ (rpow_pos_of_pos (by positivity : (0:ℝ)<X) θ),
    ← rpow_add (by positivity),sub_add_cancel,rpow_one]
  exact hh.2.1

/-- Average of all consecutive differences, with no boundary gaps. -/
def meanGap (t : Finset ℕ) := average t 1 id

theorem sum_gap_le {t : Finset ℕ} {N : ℕ} (ht : ∀ i ∈ t, i ≤ N) :
    (∑ i ∈ starts t, (gap t i:ℝ)) ≤ N := by
  rcases t.eq_empty_or_nonempty with h|h
  · simp [h,starts]
  have hs : (∑ i ∈ starts t, (following t i:ℝ)) ≤ ∑ i ∈ t, (i:ℝ) := by
    apply sum_le_sum_of_injOn (following t) following_injective _ (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (following_spec hj).1
  have hv (i : ℕ) (hi : i ∈ starts t) :
      (gap t i:ℝ) = (following t i:ℝ) - i := Nat.cast_sub (following_spec hi).2.1.le
  rw [sum_congr rfl hv,sum_sub_distrib]
  have hh := sum_erase_add t (fun i : ℕ => (i:ℝ)) (max'_mem _ h)
  rw [← starts_eq_erase h] at hh
  exact (sub_le_iff_le_add'.mpr (hs.trans_eq hh.symm)).trans
    (Nat.cast_le.mpr (ht _ (max'_mem _ h)))

/-- In particular the actual arithmetic mean, using only gaps
with both endpoints sampled, is comparable to X^θ. -/
theorem Concentrated.mean_scale (h : Concentrated s θ) (h₀ : 0 < θ) (h₁ : θ < 1) :
    ComparableScale (fun X => meanGap (s X)) θ := by
  obtain ⟨a,b,ha,_,hb⟩ := h.band_bound h₀ h₁ (power_scale θ)
  obtain ⟨C,hc,hs⟩ := h
  refine ⟨a/2,4*C,by positivity,by positivity,?_⟩
  filter_upwards [hs,hb,eventually_gt_atTop 0] with X hX hx hx'
  have hp := rpow_pos_of_pos (show 0 < (X:ℝ) by positivity) θ
  obtain ⟨hn,hr⟩ := hx
  let t := band (s X) ((X:ℝ)^θ) a b
  change 3*(s X).card ≤ 4*t.card at hr
  have ht : t ⊆ starts (s X) := filter_subset ..
  have h₂ := card_le_card ht
  have h₃ : (starts (s X)).card ≤ (s X).card := card_le_card (filter_subset ..)
  have h₄ : (0:ℝ) < (starts (s X)).card := by
    exact_mod_cast (show 0 < (starts (s X)).card by omega)
  simp only [meanGap,average,id_eq,div_one,le_div_iff₀ h₄,div_le_iff₀ h₄]
  constructor
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (f := fun i => (gap (s X) i:ℝ))
      (fun _ _ _ => by positivity))
    have hl : (t.card:ℝ) * (a*(X:ℝ)^θ) ≤ ∑ i ∈ t, (gap (s X) i:ℝ) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi => (le_div_iff₀ hp).mp (mem_filter.mp hi).2.1
    have hi : ((starts (s X)).card:ℝ) ≤ 2*t.card := by
      exact_mod_cast (show (starts (s X)).card ≤ 2*t.card by omega)
    linarith only [hl,mul_le_mul_of_nonneg_right hi (mul_pos ha hp).le]
  apply (sum_gap_le hX.1).trans
  have hi : ((s X).card:ℝ) ≤ 2*(starts (s X)).card := by
    exact_mod_cast (show (s X).card ≤ 2*(starts (s X)).card by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hX.2.1,mul_le_mul_of_nonneg_right hi (mul_pos hc hp).le]

end NumberTheory.Distribution.DyadicGaps
