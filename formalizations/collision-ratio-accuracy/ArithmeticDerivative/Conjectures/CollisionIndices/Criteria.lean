module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Criteria for approximating an interval at one reduced index

At a fixed drop the rate at each end of the pair decreases with the
gap. This reduces each target to two inequalities in the log gap.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter

variable {n c t m K : ℕ} {ε r b : ℝ}

theorem slope_fall (hn : 0 < n) (hd : 0 ≤ decline n) :
    slope rule (n+1) ≤ slope rule n := by
  simp only [slope,rule,Int.cast_natCast]
  exact div_le_div₀ (by positivity) (by exact_mod_cast decline_nonneg.mp hd)
    (by positivity) (by exact_mod_cast Nat.le_succ n)

theorem log_pair (hn : 0 < n) : log n ≤ log ↑(n+1) :=
  log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)

theorem scaled_rate (hc : 0 < c) (ht : 0 < t) (hs : slope rule c = decline n) :
    rate rule (c*t) = (decline n + slope rule t) / (log c + log t) := by
  change slope rule (c*t) / log ↑(c*t) = _
  rw [ordinary_rule.slope_mul hc ht,hs,Nat.cast_mul,log_mul (by positivity) (by positivity)]

theorem scaled_upper (hc : 0 < c) (ht : 0 < t) (hs : slope rule c = decline n) :
    decline n + slope rule t ≤ topRate * (log c + log t) := by
  rw [← hs,mul_add]
  exact add_le_add (slope_le_log hc) (slope_le_log ht)

theorem log_pair_pos (hc : 0 < c) (hn : 1 < n) : 0 < log c + log n :=
  add_pos_of_nonneg_of_pos (log_nonneg (by exact_mod_cast hc)) (log_pos (by exact_mod_cast hn))

private theorem value_iff (hc : 0 < c) (hs : slope rule c = decline n)
    (he : rule (c*n) = rule (c*(n+1))) :
    (K:ℤ) * ↑(c*(n+1)) < |rule (c*n)| ↔ (K:ℝ) < decline n + slope rule (n+1) := by
  rw [he,abs_of_nonneg (Int.natCast_nonneg _),← hs,← ordinary_rule.slope_mul hc (by omega),
    slope,lt_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- At a collision the right rate is the smaller. Only its lower bound
and the left rate's upper bound need to be checked. -/
theorem hit_iff (hn : 1 < n) :
    RateHit rule m K r ε n c ↔
      K+1 < n ∧ 0 < c ∧ m ∣ c ∧ slope rule c = decline n ∧
      (K:ℝ) < decline n + slope rule (n+1) ∧
      (r-ε) * (log c + log ↑(n+1)) < decline n + slope rule (n+1) ∧
      decline n + slope rule n < (r+ε) * (log c + log n) := by
  have hn' : 0 < n := by omega
  constructor
  · intro g
    have hs : slope rule c = decline n :=
      (scaled_iff g.gap).mp (Int.natCast_inj.mp g.equal)
    have hl := (abs_lt.mp g.left).2
    have hr := (abs_lt.mp g.right).1
    rw [scaled_rate g.gap hn' hs] at hl
    rw [scaled_rate g.gap (by omega : 0 < n+1) hs] at hr
    exact ⟨g.index,g.gap,g.multiple,hs,(value_iff g.gap hs g.equal).mp g.large,
      (lt_div_iff₀ (log_pair_pos g.gap (by omega))).mp (by linarith only [hr]),
      (div_lt_iff₀ (log_pair_pos g.gap hn)).mp (by linarith only [hl])⟩
  rintro ⟨hi,hc,hm,hs,hK,hr,hl⟩
  have he : rule (c*n) = rule (c*(n+1)) :=
    congrArg (Nat.cast : ℕ → ℤ) ((scaled_iff hc).mpr hs)
  have ha := (lt_div_iff₀ (log_pair_pos hc (show 1 < n+1 by omega))).mpr hr
  have hb := (div_lt_iff₀ (log_pair_pos hc hn)).mpr hl
  have hd := (slope_nonneg c).trans_eq hs
  have h := div_le_div₀ (add_nonneg hd (slope_nonneg n))
    (add_le_add_right (slope_fall hn' hd) (decline n)) (log_pair_pos hc hn)
    (add_le_add_right (log_pair hn') (log c))
  refine ⟨hi,hc,hm,⟨_,ordinary_rule.common_value he⟩,he,(value_iff hc hs he).mpr hK,?_,?_⟩
  · rw [scaled_rate hc hn' hs,abs_lt]
    constructor <;> linarith only [ha,hb,h]
  rw [scaled_rate hc (by omega : 0 < n+1) hs,abs_lt]
  constructor <;> linarith only [ha,hb,h]

/-- The smaller slope in a weak fall is bounded by a rate strictly
below half the maximum. One member of the reduced pair is odd. -/
theorem odd_bound_of_le (hn : 0 < n) (hd : slope rule (n+1) ≤ slope rule n) :
    7 * slope rule (n+1) ≤ 3 * topRate * log ↑(n+1) := by
  have h₀ (j : ℕ) (hj : ¬ 2 ∣ j) : 3 * log 3 * slope rule j ≤ log j :=
    odd_slope ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) j hj
  have h₁ : 3 * log 3 * slope rule (n+1) ≤ log ↑(n+1) := by
    by_cases he : 2 ∣ n
    · exact h₀ _ (by omega)
    exact (mul_le_mul_of_nonneg_left hd
      (by have := log_pos (by norm_num : (1:ℝ) < 3); positivity)).trans
      ((h₀ _ he).trans (log_pair hn))
  rw [log_three_cube] at h₁
  apply (mul_le_mul_iff_left₀ log_four_pos).mp
  linarith only [h₁,mul_le_mul_of_nonneg_right log27_bound (slope_nonneg (n+1)),
    congrArg (fun z => z * log ↑(n+1)) topRate_log]

theorem odd_bound (hn : 0 < n) (hd : 0 ≤ decline n) :
    7 * slope rule (n+1) ≤ 3 * topRate * log ↑(n+1) :=
  odd_bound_of_le hn (slope_fall hn hd)

theorem log_min (hc : 0 < c) (hs : slope rule c = decline n) :
    decline n * log 4 ≤ log c := by
  apply (mul_le_mul_iff_right₀ topRate_pos).mp
  rw [mul_left_comm,topRate_log,mul_one,← hs]
  exact slope_le_log hc

theorem hit_zero (hn : K+1 < n) (hc : 0 < c) (hm : m ∣ c) (hs : slope rule c = decline n)
    (hk : (K:ℝ) < decline n + slope rule (n+1)) (he : 0 < ε)
    (h : decline n + slope rule n < ε * (log c + log n)) :
    RateHit rule m K 0 ε n c := by
  refine (hit_iff (by omega)).mpr ⟨hn,hc,hm,hs,hk,?_,by rwa [zero_add]⟩
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr he) (log_pair_pos hc (by omega))).trans
    ((Nat.cast_nonneg K).trans_lt hk)

theorem hit_top (hn : K+1 < n) (hc : 0 < c) (hm : m ∣ c) (hs : slope rule c = decline n)
    (hk : (K:ℝ) < decline n + slope rule (n+1)) (he : 0 < ε)
    (h : (topRate-ε) * (log c + log ↑(n+1)) < decline n + slope rule (n+1)) :
    RateHit rule m K topRate ε n c := by
  refine (hit_iff (by omega)).mpr ⟨hn,hc,hm,hs,hk,h,?_⟩
  exact (scaled_upper hc (by omega) hs).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ he) (log_pair_pos hc (by omega)))

theorem top_test (g : RateHit rule m K topRate ε n c) :
    (topRate-ε) * (decline n * log 4 + log ↑(n+1)) < decline n + slope rule (n+1) := by
  have hn : 1 < n := by have := g.index; omega
  obtain ⟨_,hc,_,hs,hK,hu,_⟩ := (hit_iff hn).mp g
  rcases le_total ε topRate with h|h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left (log_min hc hs) _)
      (sub_nonneg.mpr h)) hu
  have hd := (slope_nonneg c).trans_eq hs
  have hl := log_nonneg (show (1:ℝ) ≤ ↑(n+1) by simp)
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (add_nonneg (mul_nonneg hd log_four_pos.le) hl)) ((Nat.cast_nonneg K).trans_lt hK)

/-- Lower bound on the error caused by the odd member of the pair.
This still applies at indices where both slopes grow like log n. -/
theorem odd_cost (g : RateHit rule m K topRate ε n c) :
    4 * topRate * log ↑(n+1) < 7 * ε * (decline n * log 4 + log ↑(n+1)) := by
  have hn : 0 < n := by have := g.index; omega
  have hd := decline_nonneg.mpr (drop_nonneg g.gap (Int.natCast_inj.mp g.equal))
  linarith only [top_test g,odd_bound hn hd,
    congrArg (fun z => z * decline n) topRate_log]

/-- If no two successive available choices can skip a whole target
window, coverage of the endpoints suffices. The first choice satisfying
the upper rate bound can be capped by the witness for zero. -/
theorem sweep {a : ℕ} (ga : RateHit rule m K 0 ε n a) (ha : log a ≤ b)
    (gc : RateHit rule m K topRate ε n c) (hc : log c ≤ b)
    (next : ∀ (r : ℝ), ε ≤ r → r ≤ topRate-ε → ∀ j : ℕ, 0 < j → m ∣ j →
      slope rule j = decline n → (r+ε) * (log j + log n) ≤ decline n + slope rule n →
      ∃ k : ℕ, j < k ∧ m ∣ k ∧ slope rule k = decline n ∧
        (r-ε) * (log k + log ↑(n+1)) < decline n + slope rule (n+1)) :
    CoversWithin m K ε b n := by
  classical
  have hn : 1 < n := by have := gc.index; omega
  obtain ⟨hi,h,hmc,hs,hk,h₁,_⟩ := (hit_iff hn).mp gc
  obtain ⟨_,h₀,hma,hs₀,_,_,h₂⟩ := (hit_iff hn).mp ga
  intro r hr
  have hl : decline n + slope rule n < (r+ε) * (log a + log n) :=
    h₂.trans_le (mul_le_mul_of_nonneg_right (add_le_add_left hr.1 ε) (log_pair_pos h₀ hn).le)
  have hu : (r-ε) * (log c + log ↑(n+1)) < decline n + slope rule (n+1) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub hr.2 le_rfl)
      (log_pair_pos h (by omega : 1 < n+1)).le) h₁
  rcases le_or_gt ε r with hr₁|hr₁
  case inr =>
    refine ⟨a,(hit_iff hn).mpr ⟨hi,h₀,hma,hs₀,hk,?_,hl⟩,ha⟩
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hr₁) (log_pair_pos h₀ (by omega))).trans
      ((Nat.cast_nonneg K).trans_lt hk)
  rcases le_or_gt r (topRate-ε) with hr₂|hr₂
  case inr =>
    refine ⟨c,(hit_iff hn).mpr ⟨hi,h,hmc,hs,hk,hu,?_⟩,hc⟩
    exact (scaled_upper h (by omega) hs).trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [hr₂]) (log_pair_pos h hn))
  rcases le_or_gt a c with hac|hac
  · have hlc := log_le_log (by positivity : (0:ℝ) < a) (by exact_mod_cast hac : (a:ℝ) ≤ c)
    refine ⟨a,(hit_iff hn).mpr ⟨hi,h₀,hma,hs₀,hk,?_,hl⟩,ha⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left hlc _) (sub_nonneg.mpr hr₁)) hu
  let P (j : ℕ) := 0 < j ∧ m ∣ j ∧ slope rule j = decline n ∧
    (r+ε) * (log j + log n) ≤ decline n + slope rule n
  by_cases hp : (r+ε) * (log c + log n) ≤ decline n + slope rule n
  case neg => exact ⟨c,(hit_iff hn).mpr ⟨hi,h,hmc,hs,hk,hu,lt_of_not_ge hp⟩,hc⟩
  let j := Nat.findGreatest P a
  obtain ⟨hj,hmj,hsj,hj'⟩ := Nat.findGreatest_spec (P := P) hac.le ⟨h,hmc,hs,hp⟩
  obtain ⟨k,hjk,hmk,hsk,hk'⟩ := next r hr₁ hr₂ j hj hmj hsj hj'
  have hk₀ := hj.trans hjk
  rcases le_or_gt k a with hka|hka
  · have hlk := log_le_log (by positivity : (0:ℝ) < k) (by exact_mod_cast hka : (k:ℝ) ≤ a)
    refine ⟨k,(hit_iff hn).mpr ⟨hi,hk₀,hmk,hsk,hk,hk',?_⟩,hlk.trans ha⟩
    exact lt_of_not_ge fun hh => Nat.findGreatest_is_greatest hjk hka ⟨hk₀,hmk,hsk,hh⟩
  have hak := log_le_log (by positivity : (0:ℝ) < a) (by exact_mod_cast hka.le : (a:ℝ) ≤ k)
  refine ⟨a,(hit_iff hn).mpr ⟨hi,h₀,hma,hs₀,hk,?_,hl⟩,ha⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_left hak _) (sub_nonneg.mpr hr₁)) hk'

end ArithmeticDerivative.Collision.Ordinary
