module

public import ArithmeticDerivative.Conjectures.Collisions.Injective.Slopes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size of a possible collision on a finite grid

The denominator gives an upper bound on the reduced gap. The fixed-prime
case of the Subspace Theorem gives a lower bound. Their combination bounds
the larger input and the two data needed from the common multiplier.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Rational.Construction

open Finset Real Filter Topology NumberTheory.FixedPrimes

structure Candidate (k : ℕ) (w : ℕ → ℚ) (a b c : ℕ) : Prop where
  pos : 0 < a
  lt : a < b
  coprime : a.Coprime b
  smooth : Below k b
  eq : a * (slope w a + slope w c) = b * (slope w b + slope w c)

variable {k a b c Q H : ℕ} {w : ℕ → ℚ}

theorem Candidate.compare (h : Candidate k w a b c) (hw : Assigned k w) :
    slope w b < slope w a := by
  have hb : 1 < b := lt_of_le_of_lt h.pos h.lt
  have hp : 0 < slope w b := (Rat.cast_pos (K := ℝ)).mp
    ((log_pos (by exact_mod_cast hb)).trans_le (hw.smooth h.smooth).1)
  have he := mul_lt_mul_of_pos_right (by exact_mod_cast h.lt : (a:ℚ) < b)
    (add_pos_of_pos_of_nonneg hp (hw.nonneg c))
  rw [← h.eq] at he
  exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_left he (Nat.cast_nonneg _))

/-- If Q clears the slopes, the reduced gap divides Q(L(a) - L(b)). -/
theorem Candidate.gap (h : Candidate k w a b c) (hw : Assigned k w) (hq : Clears Q w)
    (hQ : 0 < Q) : (↑(b-a:ℕ):ℝ) ≤ Q * (slope w a:ℝ) := by
  obtain ⟨x,hx⟩ := hq a
  obtain ⟨y,hy⟩ := hq b
  obtain ⟨z,hz⟩ := hq c
  have hxy : y < x := by
    have hh := mul_lt_mul_of_pos_left (h.compare hw) (by positivity : (0:ℚ) < Q)
    rw [hx,hy] at hh
    exact_mod_cast hh
  have he : a * (x-y) = (b-a) * (y+z) := by
    have he' : (a:ℚ) * ((x:ℚ)-y) = ((b:ℚ)-a) * ((y:ℚ)+z) := by
      rw [← hx,← hy,← hz]
      linear_combination (Q:ℚ) * h.eq
    exact_mod_cast (show (a:ℚ) * ↑(x-y:ℕ) = ↑(b-a:ℕ) * ↑(y+z:ℕ) by
      rwa [Nat.cast_sub hxy.le,Nat.cast_sub h.lt.le,Nat.cast_add])
  have hd := ((Nat.coprime_sub_self_left h.lt.le).mpr h.coprime.symm).dvd_of_dvd_mul_left
    (show b-a ∣ a*(x-y) from ⟨y+z,he⟩)
  have hb := (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd).trans (Nat.sub_le x y)
  have he' : Q * (slope w a:ℝ) = x := by exact_mod_cast hx
  rw [he']
  exact_mod_cast hb

theorem Candidate.parts (h : Candidate k w a b c) (hw : Assigned k w) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ a = u*v ∧ Below k u ∧
      15 * log b ≤ 16 * log u ∧ 16 * log v ≤ log b ∧ (slope w a:ℝ) ≤ 2 * log b := by
  obtain ⟨u,v,hu,hv,he,hs,hl⟩ := hw.split h.pos
  have h₁ := (hw.smooth h.smooth).1.trans (Rat.cast_le.mpr (h.compare hw).le)
  have h₂ := log_le_log (by exact_mod_cast h.pos : (0:ℝ) < a) (Nat.cast_le.mpr h.lt.le)
  rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity)] at h₂
  refine ⟨u,v,hu,hv,he,hs,?_⟩
  have h₃ := log_natCast_nonneg v
  have h₄ := log_natCast_nonneg b
  constructor
  · linarith only [h₁,hl]
  exact ⟨by linarith only [h₁,h₂,hl],by linarith only [h₂,h₃,h₄,hl]⟩

theorem Candidate.multiplier (h : Candidate k w a b c) (hw : Assigned k w) :
    (slope w c:ℝ) ≤ ((b:ℝ) / ↑(b-a:ℕ)) * (2 * log b) := by
  obtain ⟨_,_,_,_,_,_,_,_,hl⟩ := h.parts hw
  have hd : (0:ℝ) < ↑(b-a:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h.lt
  have he := congrArg (Rat.cast : ℚ → ℝ) h.eq
  push_cast at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,Nat.cast_sub h.lt.le]
  have hn := (Rat.cast_nonneg (K := ℝ)).mpr (hw.nonneg b)
  have ha := (Rat.cast_nonneg (K := ℝ)).mpr (hw.nonneg a)
  linarith only [he,mul_nonneg (Nat.cast_nonneg b) hn,
    mul_le_mul (Nat.cast_le.mpr h.lt.le) hl ha (Nat.cast_nonneg b)]

private theorem log_small (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, C * log n < exp (log n * r) := by
  have ht := ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.const_mul C).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds one_pos)] with n hn he
  change C * (log n / (n:ℝ)^r) < 1 at he
  rwa [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,rpow_def_of_pos (by positivity)] at he

private theorem large_gap (h : Bound) (k Q : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ (a c : ℕ) (w : ℕ → ℚ), Assigned k w → Candidate k w a b c →
      7 * log b ≤ 8 * log ↑(b-a:ℕ) ∧ 2 * Q * log b < exp (log b * (3/8)) := by
  filter_upwards [h k (1/16) (by norm_num),log_small (2*Q) (by norm_num : (0:ℝ) < 3/8)]
    with b hb ht
  intro a c w hw he
  obtain ⟨u,v,_,_,hu,hs,hlog,_⟩ := he.parts hw
  have hh := hb a he.pos he.lt he.coprime u b ⟨v,hu⟩ dvd_rfl hs he.smooth
  exact ⟨by linarith only [hh,hlog],ht⟩

/-- Use a grid of H^16 points, absorbing fixed denominators into Q.
For bounded b the two estimates are automatic once H is large. -/
theorem heights (h : Bound) (k : ℕ) (hQ : 0 < Q) :
    ∀ᶠ H : ℕ in atTop, ∀ (a b c : ℕ) (w : ℕ → ℚ),
      Assigned k w → Clears (Q*H^16) w → Candidate k w a b c →
      b ≤ H^32 ∧ (b:ℝ) / ↑(b-a:ℕ) ≤ (H:ℝ)^4 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (large_gap h k Q)
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with H hB' hH
  intro a b c w hw hq he
  have hb := he.pos.trans he.lt
  have hd : (0:ℝ) < ↑(b-a:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt he.lt
  have hl := log_natCast_nonneg H
  suffices log b ≤ 32 * log H ∧ log b - log ↑(b-a:ℕ) ≤ 4 * log H by
    have h₁ : (b:ℝ) ≤ (H:ℝ)^32 := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
      norm_num
      exact this.1
    refine ⟨by exact_mod_cast h₁,?_⟩
    rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) hd.ne',log_pow]
    norm_num
    exact sub_le_iff_le_add.mp this.2
  rcases lt_or_ge b B with hsmall|hbig
  · have h₁ := log_le_log (by positivity : (0:ℝ) < b)
      (Nat.cast_le.mpr (hsmall.le.trans hB'))
    constructor <;> linarith only [h₁,hl,log_natCast_nonneg (b-a)]
  obtain ⟨h₁,h₂⟩ := hB b hbig a c w hw he
  obtain ⟨_,_,_,_,_,_,_,_,ha⟩ := he.parts hw
  have hd' : (↑(b-a:ℕ):ℝ) ≤ exp (log b * (3/8)) * (H:ℝ)^16 := by
    apply (he.gap hw hq (by positivity)).trans
    rw [Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ Q * (H:ℝ)^16 * (2 * log b) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 2 * Q * log b * (H:ℝ)^16 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂.le (by positivity)
  have h₃ := log_le_log hd hd'
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at h₃
  norm_num at h₃
  constructor <;> linarith only [h₁,h₃]

theorem Candidate.cofactor (h : Candidate k w a b c) (hw : Assigned k w) (hH : 0 < H)
    (hb : b ≤ H^32) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ a = u*v ∧ Below k u ∧ v ≤ H^2 := by
  obtain ⟨u,v,hu,hv,he,hs,_,hl,_⟩ := h.parts hw
  have hp := h.pos.trans h.lt
  have h₁ := log_le_log (by positivity : (0:ℝ) < b) (by exact_mod_cast hb : (b:ℝ) ≤ (H:ℝ)^32)
  rw [log_pow] at h₁
  norm_num at h₁
  refine ⟨u,v,hu,hv,he,hs,?_⟩
  have ht : (v:ℝ) ≤ (H:ℝ)^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    norm_num
    linarith only [h₁,hl]
  exact_mod_cast ht

private theorem room (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, C * log H < H := by
  filter_upwards [log_small C (show (0:ℝ) < 1 by norm_num),eventually_gt_atTop 0] with H h hH
  rwa [mul_one,exp_log (by positivity)] at h

/-- Only two integers from the multiplier are needed: its old scaled
slope and its valuation at the new prime. -/
theorem multiplier_bounds (h : Bound) (hk : k.Prime) (hQ : 0 < Q) :
    ∀ᶠ H : ℕ in atTop, ∀ (a b c z : ℕ) (w : ℕ → ℚ) (t : ℚ),
      Assigned k w → log k ≤ (t:ℝ) → Assigned (k+1) (insertSlope w k t) →
      Clears (Q*H^16) (insertSlope w k t) → Candidate (k+1) (insertSlope w k t) a b c →
      (Q:ℚ)*slope w c = z → z < H^5 ∧ c.factorization k < H^5 := by
  filter_upwards [heights h (k+1) hQ,room (64*Q),room (64 / log k),eventually_gt_atTop 0]
    with H hbound h₁ h₂ hH
  intro a b c z w t hw ht hi hq he hz
  obtain ⟨hb,hd⟩ := hbound _ _ _ _ hi hq he
  have hp := he.pos.trans he.lt
  have hl := log_le_log (by positivity : (0:ℝ) < b) (by exact_mod_cast hb : (b:ℝ) ≤ (H:ℝ)^32)
  rw [log_pow] at hl
  norm_num at hl
  have hl' : 2 * log b ≤ 64 * log H := by linarith only [hl]
  have hm := (he.multiplier hi).trans
    (mul_le_mul hd hl' (by have := log_natCast_nonneg b; positivity) (by positivity))
  rw [slope_insert,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at hm
  have hlog := log_pos (by exact_mod_cast hk.one_lt : (1:ℝ) < k)
  have hpos : (0:ℝ) ≤ slope w c := Rat.cast_nonneg.mpr (hw.nonneg _)
  have hz' : (Q:ℝ)*slope w c = z := by exact_mod_cast hz
  have hx := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (c.factorization k))
  have ha : (z:ℝ) < (H:ℝ)^5 := by
    rw [← hz',pow_succ]
    have h₃ := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hlog.le.trans ht))).trans hm
    linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg Q),
      mul_lt_mul_of_pos_left h₁ (show 0 < (H:ℝ)^4 by positivity)]
  have hc : (c.factorization k:ℝ) < (H:ℝ)^5 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hlog] at h₂
    rw [pow_succ,← mul_lt_mul_iff_left₀ hlog]
    linarith only [hx,hm,hpos,mul_lt_mul_of_pos_left h₂ (show 0 < (H:ℝ)^4 by positivity)]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hc⟩

end ArithmeticDerivative.Collision.Rational.Construction
