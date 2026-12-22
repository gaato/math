module

public import NumberTheory.Distribution.DyadicGaps.Mean
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness on the discrete set of positive dyadic rationals

If 2^k is comparable to the spacing, then a finite list of exact
multiples of 2^k captures arbitrarily close to all the gaps. The
list can contain fractions with a bounded power of two as denominator.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset Real Filter Topology

/-- Empirical frequency of a gap of length 2^k d. -/
def frequency (s : Finset ℕ) (k : ℕ) (d : ℚ) : ℝ :=
  ((starts s).filter fun i => (gap s i : ℚ) / 2^k = d).card / ((starts s).card : ℝ)

theorem frequency_mem (s : Finset ℕ) (k : ℕ) (d : ℚ) :
    frequency s k d ∈ Set.Icc (0 : ℝ) 1 := by
  unfold frequency
  refine ⟨by positivity, ?_⟩
  rcases (starts s).card.eq_zero_or_pos with h|h
  · simp [h]
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast card_le_card (filter_subset ..)

theorem frequency_sum (s : Finset ℕ) (k : ℕ) (D : Finset ℚ) :
    ∑ d ∈ D, frequency s k d =
      ((starts s).filter fun i => (gap s i : ℚ) / 2^k ∈ D).card / ((starts s).card : ℝ) := by
  unfold frequency
  simp_rw [div_eq_mul_inv (b := ((starts s).card:ℝ))]
  rw [← sum_mul]
  simp_rw [← sum_boole]
  rw [sum_comm]
  simp

theorem frequency_sum_le (s : Finset ℕ) (k : ℕ) (D : Finset ℚ) :
    ∑ d ∈ D, frequency s k d ≤ 1 := by
  rw [frequency_sum]
  rcases (starts s).card.eq_zero_or_pos with h|h
  · simp [h]
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast card_le_card (filter_subset ..)

private theorem proportion {s : Finset ℕ} {C v ε : ℝ} {q X M : ℕ}
    (hq : 0 < q) (hM : 0 < M) (hv : 0 < v) (he : 0 < ε) (ht : 2 ≤ s.card)
    (hs : ∀ i ∈ s, i ≤ 2*X) (hl : (X:ℝ) ≤ C*s.card*v)
    (hb : ((offGrid s q).card:ℝ)*v ≤ C*q*s.card)
    (hi : 8*C ≤ (q:ℝ)/v*M*ε) (hj : 8*C*((q:ℝ)/v) ≤ ε) :
    (1-ε)*((starts s).card:ℝ) ≤ (regular s q M).card := by
  have h₁ : 8*((offGrid s q).card:ℝ) ≤ ε*s.card := by
    rw [← mul_div_assoc, div_le_iff₀ hv] at hj
    apply (mul_le_mul_iff_left₀ hv).mp
    linarith only [hb,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) s.card)]
  have h₂ : 4*((2*X/(q*M):ℕ):ℝ) ≤ ε*s.card := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hv] at hi
    have hx : ((2*X/(q*M):ℕ):ℝ)*((q:ℝ)*M) ≤ 2*X := by
      exact_mod_cast Nat.div_mul_le_self (2*X) (q*M)
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < q*M by positivity)).mp
    linarith only [hx,hl,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) s.card)]
  have := exceptional hs hq hM
  have h₃ : ((starts s).card:ℝ) ≤
      (regular s q M).card + 2*((offGrid s q).card:ℝ) + ((2*X/(q*M):ℕ):ℝ) := by
    exact_mod_cast (show (starts s).card ≤
      (regular s q M).card + 2*(offGrid s q).card + 2*X/(q*M) by rw [card_starts]; omega)
  have h₄ : (s.card:ℝ) ≤ 2*(starts s).card := by
    exact_mod_cast (show s.card ≤ 2*(starts s).card by rw [card_starts]; omega)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ he.le]

variable {s : ℕ → Finset ℕ} {θ u : ℝ} {X k : ℕ → ℕ}

/-- A fixed grid in units of 2^k suffices along a whole sequence
approaching a positive phase. -/
theorem Concentrated.tight (h : Concentrated s θ) (ht : θ < 1)
    (hx : Tendsto X atTop atTop) (hk : Tendsto k atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^θ) atTop (𝓝 u))
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : Finset ℚ, ∀ᶠ n in atTop, 1-ε ≤ ∑ d ∈ D, frequency (s (X n)) (k n) d := by
  classical
  have ht' := (h.card_top ht).comp hx
  obtain ⟨C,hc,hs⟩ := h
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (16*C*u/ε) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ he] at hj
  obtain ⟨M,hM⟩ := exists_nat_gt (16*C*2^j/(u*ε))
  rw [div_lt_iff₀ (mul_pos hu he)] at hM
  have hm : 0 < M := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at hM
    exact hM.not_ge (by positivity)
  refine ⟨(Icc 1 M).image fun d : ℕ => (d:ℚ)/2^j, ?_⟩
  filter_upwards [hx.eventually hs,hx.eventually (eventually_gt_atTop 0),
    hk.eventually (eventually_ge_atTop j), ht'.eventually (eventually_ge_atTop 2),
    hr.eventually (Ioo_mem_nhds (show u/2 < u by linarith) (show u < 2*u by linarith))]
    with n hn hX hjn hn' hrn
  have hn'' : (2:ℝ) ≤ (s (X n)).card := hn'
  have ht : 2 ≤ (s (X n)).card := by exact_mod_cast hn''
  have hp : 0 < ((starts (s (X n))).card:ℝ) := by
    exact_mod_cast (show 0 < (starts (s (X n))).card by rw [card_starts]; omega)
  have hv := rpow_pos_of_pos (show (0:ℝ)<X n by positivity) θ
  let q := 2^(k n-j)
  have hq : 0 < q := by unfold q; positivity
  have hpow : q * 2^j = 2^(k n) := by rw [← pow_add,Nat.sub_add_cancel hjn]
  have H : (q:ℝ)/(X n:ℝ)^θ * 2^j = (2:ℝ)^(k n)/(X n:ℝ)^θ := by
    rw [div_mul_eq_mul_div]
    congr 1
    exact_mod_cast hpow
  have H₁ : 8*C ≤ (q:ℝ)/(X n:ℝ)^θ*M*ε := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^j by positivity)).mp
    have ht := hrn.1
    rw [← H] at ht
    linarith only [hM,mul_le_mul_of_nonneg_right ht.le
      (show (0:ℝ) ≤ M*ε by positivity)]
  have H₂ : 8*C*((q:ℝ)/(X n:ℝ)^θ) ≤ ε := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^j by positivity)).mp
    have ht := hrn.2
    rw [← H] at ht
    linarith only [hj,mul_le_mul_of_nonneg_left ht.le hc.le]
  rw [frequency_sum,le_div_iff₀ hp]
  apply (proportion hq hm hv he ht hn.1 hn.2.1
    (by simpa only [q,Nat.cast_pow,Nat.cast_ofNat] using hn.2.2 (k n-j)) H₁ H₂).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hit,d,hd,heq⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hit,mem_image.mpr ⟨d,hd,?_⟩⟩
  rw [heq,Nat.cast_mul,div_eq_div_iff (by positivity) (by positivity)]
  have hp : (q:ℚ)*2^j = (2:ℚ)^k n := by exact_mod_cast hpow
  rw [← hp]
  ring

end NumberTheory.Distribution.DyadicGaps
