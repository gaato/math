module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Criteria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overlap of the rate intervals of neighboring gaps

At even gaps the worst possible obstruction is the first jump from
4 to 27. At odd gaps the relative step bound is enough, as the rates
have already decreased. Here the modulus is one.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real

variable {n a c j k K : ℕ} {ε b r : ℝ}

theorem log_pair_lower (hn : 4 ≤ n) : 8 * log 4 ≤ 7 * log ↑(n+1) := by
  have h := log_le_log (by norm_num : (0:ℝ) < 4^8) (by norm_num : (4:ℝ)^8 ≤ 5^7)
  rw [log_pow,log_pow] at h
  have hv := log_le_log (by norm_num : (0:ℝ) < 5)
    (by exact_mod_cast (show 5 ≤ n+1 by omega) : (5:ℝ) ≤ ↑(n+1))
  norm_num at h
  linarith

/-- For the odd case, eliminate the logarithm of the reduced pair
from the lower bound on the tolerance. -/
private theorem relative_room {d x v : ℝ}
    (hd : 0 ≤ d) (hv : 8 * log 4 ≤ 7 * v) (he : 0 < ε)
    (hodd : 4 * topRate * v < 7 * ε * (d * log 4 + v))
    (hx : d * log 27 ≤ x) :
    16 * topRate * (d * log 4 + v) ≤
      ε * (7*d * (2*(x+v) - (d*log 4+v)) + 32*(x+v)) := by
  have hA := log_four_pos
  have hH := topRate_pos
  have hv' : 0 < v := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hv hH.le
  have h₂ : 32 * topRate ≤ 7 * ε * (7*d+16) := by
    apply (mul_le_mul_iff_left₀ (show 0 < d*log 4 + v by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_right h₁ hd,
      mul_le_mul_of_nonneg_right hodd.le (show 0 ≤ 7*d+16 by positivity),mul_pos hH hv']
  have h₃ : 4 * d * log 4 ≤ 3 * (x-d*log 4) := by
    linarith only [hx,mul_le_mul_of_nonneg_left log27_bound hd]
  have h₄ := mul_le_mul h₂ h₃ (by positivity) (by positivity)
  linarith only [h₄,mul_le_mul_of_nonneg_right h₁ hd,
    mul_le_mul_of_nonneg_right hodd.le (show 0 ≤ 7*d+32 by positivity),
    mul_nonneg hd (mul_pos hH hA).le, mul_pos hH hv']

/-- The two alternatives suffice for an overlap. For an even gap, the
first inequality can be tested once at the least possible log gap. -/
theorem overlap (hn : 4 ≤ n) (g : RateHit rule 1 K topRate ε n c)
    (hr : ε ≤ r) (hr' : r ≤ topRate-ε)
    (hj : 0 < j) (hjk : j < k) (hs : slope rule j = decline n)
    (hl : (r+ε) * (log j + log n) ≤ decline n + slope rule n)
    (hstep :
      topRate * (log k - log j) ≤
        ε * (2*(log k + log ↑(n+1)) - (decline n * log 4 + log ↑(n+1))) ∨
      (decline n * log 27 ≤ log j ∧ 7 * decline n * (log k - log j) ≤ 16 * log j)) :
    (r-ε) * (log k + log ↑(n+1)) < decline n + slope rule (n+1) := by
  have he := (abs_nonneg _).trans_lt g.right
  have hv := log_pair_lower hn
  have hv' := log_nonneg (show (1:ℝ) ≤ ↑(n+1) by simp)
  have hd : 0 ≤ decline n := (slope_nonneg j).trans_eq hs
  have ht := topRate_pos
  have hΔ := sub_nonneg.mpr hr
  have hH : r+ε ≤ topRate := by linarith only [hr']
  have h₁ : (r+ε) * (log j + log ↑(n+1)) ≤
      topRate * (decline n * log 4 + log ↑(n+1)) := by
    have h := mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr (log_pair (by omega : 0 < n)))
    linarith only [h,hl,slope_le_log (by omega : 0 < n),congrArg (fun z => decline n * z) topRate_log]
  have h₂ : (r-ε) * (log k - log j) ≤
      ε * (2*(log j + log ↑(n+1)) - (decline n * log 4 + log ↑(n+1))) := by
    rcases hstep with h|⟨hx,h⟩
    · have hdiff : 0 ≤ log k - log j :=
        sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hjk.le))
      linarith only [h,mul_le_mul_of_nonneg_right hH hdiff]
    have hd' : 0 < decline n := by
      have hop := odd_cost g
      have hv₀ : 0 < log ↑(n+1) := by linarith only [hv,log_four_pos]
      apply lt_of_le_of_ne hd
      rintro hzero
      rw [← hzero,zero_mul,zero_add] at hop
      linarith only [hop,mul_pos ht hv₀,mul_le_mul_of_nonneg_right
        (show 2*ε ≤ topRate by linarith) hv₀.le]
    apply (mul_le_mul_iff_right₀ hd').mp
    linarith only [mul_le_mul_of_nonneg_left h hΔ,
      relative_room hd hv he (odd_cost g) hx,h₁,mul_nonneg hΔ hv']
  linarith only [top_test g,h₁,h₂]

theorem jump_pos : 0 < log 27 - log 4 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))

private theorem jump_size : 5 * (log 27 - log 4) ≤ 7 * log 4 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 27^5) (by norm_num : (27:ℝ)^5 ≤ 4^12)
  rw [log_pow,log_pow] at h
  norm_num at h
  linarith

/-- On 10 ≤ n < 28 compare integer powers, avoiding any numerical
assumptions about logarithms in the finite check. -/
private theorem finite_cost (hn : 10 ≤ n) (hn' : n < 28) (hd : D (n+1) ≤ D n) :
    topRate * (log 27 - log 4) ≤ topRate * log ↑(n+1) - slope rule (n+1) := by
  have ht : ∀ i : Fin 28, 10 ≤ i.val → D (i.val+1) ≤ D i.val →
      27^(i.val+1) * 4^D (i.val+1) ≤ (4*(i.val+1))^(i.val+1) := by decide +kernel
  have h : 27^(n+1) * 4^D (n+1) ≤ (4*(n+1))^(n+1) := ht ⟨n,hn'⟩ hn hd
  have he := log_le_log (by positivity : (0:ℝ) < 27^(n+1) * 4^D (n+1))
    (by exact_mod_cast h : (27:ℝ)^(n+1) * 4^D (n+1) ≤ (4*↑(n+1))^(n+1))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by norm_num) (by positivity)] at he
  rw [slope,rule,Int.cast_natCast,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he topRate_pos.le,
    congrArg (fun z => z * (D (n+1):ℝ)) topRate_log]

private theorem full_jump (hn : 10 ≤ n) (g : RateHit rule 1 K topRate ε n c) :
    topRate * (log 27 - log 4) ≤ ε * (decline n * log 4 + log ↑(n+1)) := by
  rcases le_or_gt 28 n with h|h
  · have h₀ := log_le_log (by norm_num : (0:ℝ) < 27^7)
      (by norm_num : (27:ℝ)^7 ≤ 29^4 * 4^7)
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow] at h₀
    norm_num at h₀
    have h₁ := log_le_log (by norm_num : (0:ℝ) < 29)
      (by exact_mod_cast (show 29 ≤ n+1 by omega) : (29:ℝ) ≤ ↑(n+1))
    have h₂ : 7 * (log 27 - log 4) ≤ 4 * log ↑(n+1) := by linarith only [h₀,h₁]
    linarith only [odd_cost g,mul_le_mul_of_nonneg_left h₂ topRate_pos.le]
  have hd := drop_nonneg g.gap (Int.natCast_inj.mp g.equal)
  linarith only [finite_cost hn h hd,top_test g,congrArg (fun z => decline n * z) topRate_log]

private theorem short_jump (hn : n = 4 ∨ n = 6) (g : RateHit rule 1 K topRate ε n c) :
    topRate * (log 27 - log 4) ≤
      ε * (decline n * log 4 + log ↑(n+1) + 2*(log 27 - log 4)) := by
  have hv := log_pair_lower (by omega : 4 ≤ n)
  have hup := log_le_log (by positivity : (0:ℝ) < ↑(n+1))
    (by exact_mod_cast (show n+1 ≤ 8 by omega) : (↑(n+1):ℝ) ≤ 8)
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat] at hup
  have hh : 2*log 2 = log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  have he := (abs_nonneg _).trans_lt g.right
  have ha : decline n ≤ 4 ∧ slope rule (n+1) ≤ 1/5 := by
    rcases hn with rfl|rfl
    · norm_num [decline,slope,rule,show D 4 = 4 by decide +kernel,show D 5 = 1 by decide +kernel]
    norm_num [decline,slope,rule,show D 6 = 5 by decide +kernel,show D 7 = 1 by decide +kernel]
  have h₀ : 33 * topRate * log 4 ≤ 35 * ε * (decline n * log 4 + log ↑(n+1)) := by
    linarith only [top_test g,ha.2,mul_le_mul_of_nonneg_left hv topRate_pos.le,
      congrArg (fun z => decline n * z) topRate_log,topRate_log]
  have h₁ : topRate ≤ 6*ε := by
    apply (mul_le_mul_iff_left₀ log_four_pos).mp
    have h₁' : 2 * (decline n * log 4 + log ↑(n+1)) ≤ 11 * log 4 := by
      linarith only [hup,hh,mul_le_mul_of_nonneg_right ha.1 log_four_pos.le]
    linarith only [h₀,mul_le_mul_of_nonneg_left h₁' he.le,mul_pos he log_four_pos]
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ jump_pos.le,
    mul_le_mul_of_nonneg_left jump_size topRate_pos.le,mul_pos topRate_pos log_four_pos]

theorem decline_eight : decline 8 = 6 := by
  norm_num [decline,show D 8 = 12 by decide +kernel,show D 9 = 6 by decide +kernel]

theorem slope_nine : slope rule (8+1) = 2/3 := by
  norm_num [slope,rule,show D 9 = 6 by decide +kernel]

theorem log_nine : log ↑((8:ℕ)+1) = 2 * log 3 := by
  rw [show (↑((8:ℕ)+1):ℝ) = 3^2 by norm_num,log_pow,Nat.cast_ofNat]

private theorem later_jumps_eight (g : RateHit rule 1 K topRate ε 8 c) :
    topRate * (log 27 - log 4) ≤
      ε * (decline 8 * log 4 + log ↑((8:ℕ)+1) + 4*(log 27 - log 4)) := by
  have he := (abs_nonneg _).trans_lt g.right
  have hv : 14 * log 4 ≤ 9 * log ↑((8:ℕ)+1) := by
    linarith only [log27_bound,log_three_cube,log_nine]
  have hup : log ↑((8:ℕ)+1) ≤ 2*log 4 := by
    rw [log_nine]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num)) (by norm_num)
  have h₀ : 8 * topRate * log 4 ≤ 9 * ε * (decline 8 * log 4 + log ↑((8:ℕ)+1)) := by
    linarith only [top_test g,slope_nine,mul_le_mul_of_nonneg_left hv topRate_pos.le,
      congrArg (fun z => decline 8 * z) topRate_log,topRate_log]
  have h₁ : topRate ≤ 9*ε := by
    apply (mul_le_mul_iff_left₀ log_four_pos).mp
    rw [decline_eight] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_left hup he.le]
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ jump_pos.le,
    mul_le_mul_of_nonneg_left jump_size topRate_pos.le,mul_pos topRate_pos log_four_pos]

/-- At n = 8 the obstruction comes from the jump from c = 4⁶ to
c = 4⁵·27. At every other index the test at the top rate suffices. -/
theorem even_overlap (hn : 4 ≤ n) (g : RateHit rule 1 K topRate ε n c)
    (hj : 0 < j) (hs : slope rule j = decline n)
    (heq : log k = log j + (log 27 - log 4))
    (hexc : n = 8 → log j ≠ decline n * log 4) :
    topRate * (log k - log j) ≤
      ε * (2*(log k + log ↑(n+1)) - (decline n * log 4 + log ↑(n+1))) := by
  have he := (abs_nonneg _).trans_lt g.right
  have hv : decline n * log 4 + log ↑(n+1) + 2*(log 27 - log 4) ≤
      2*(log k + log ↑(n+1)) - (decline n * log 4 + log ↑(n+1)) := by
    linarith only [heq,log_min hj hs]
  rw [show log k - log j = log 27 - log 4 by linarith only [heq]]
  rcases le_or_gt 10 n with h|h
  · exact (full_jump h g).trans (mul_le_mul_of_nonneg_left (by linarith only [hv,jump_pos]) he.le)
  have hd := drop_nonneg g.gap (Int.natCast_inj.mp g.equal)
  have hsmall : ∀ i : Fin 10, 4 ≤ i.val → D (i.val+1) ≤ D i.val →
      i.val = 4 ∨ i.val = 6 ∨ i.val = 8 := by decide +kernel
  rcases (show n = 4 ∨ n = 6 ∨ n = 8 from hsmall ⟨n,h⟩ hn hd) with h₄|h₆|h₈
  · exact (short_jump (Or.inl h₄) g).trans (mul_le_mul_of_nonneg_left hv he.le)
  · exact (short_jump (Or.inr h₆) g).trans (mul_le_mul_of_nonneg_left hv he.le)
  subst n
  refine (later_jumps_eight g).trans (mul_le_mul_of_nonneg_left ?_ he.le)
  have h₆ : decline 8 = ((6:ℕ):ℝ) := by simpa using decline_eight
  have hfirst := first_jump hj (hs.trans h₆)
  rw [← h₆] at hfirst
  linarith only [heq,hfirst.resolve_left (hexc rfl)]

end ArithmeticDerivative.Collision.Ordinary
