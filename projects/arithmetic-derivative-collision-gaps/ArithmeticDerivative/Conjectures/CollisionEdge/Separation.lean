module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Approach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The distance between the inputs on the logarithmic scale

At a collision, L(a) - L(b) is exactly (b-a)L(b)/a. If the gap is the gcd,
this is also L(n) - L(n+1) for n = a/(b-a). The two expressions give a
pointwise bound with a sharp constant and no error term.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology

/-- Relative gap in units of log log b / log b. -/
def relativeScale (a b : ℕ) : ℝ :=
  ((↑(b-a : ℕ) : ℝ) / a) * log b / log (log b)

namespace Edge

variable {a b n c : ℕ}

theorem separation (ha : 0 < a) (hab : a < b) (he : D a = D b) :
    (↑(b-a : ℕ) : ℝ) / a * slope rule b = slope rule a - slope rule b := by
  have hb := ha.trans hab
  simp only [slope,rule,Int.cast_natCast,he,Nat.cast_sub hab.le]
  field_simp

/-- The reduced index limits the common output, independently of the multiplier. -/
theorem index_bound (hc : 0 < c) (hn : 0 < n) (he : D (c*n) = D (c*(n+1))) :
    slope rule (c*(n+1)) / n ≤ topRate * log n := by
  have h := separation (mul_pos hc hn) (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hc) he
  have hgap : c*(n+1)-c*n = c := by rw [mul_add,mul_one,Nat.add_sub_cancel_left]
  rw [hgap,Nat.cast_mul] at h
  have he' : (c:ℝ) / ((c:ℝ) * n) = 1 / (n:ℝ) := by field_simp
  rw [he',one_div,inv_mul_eq_div] at h
  rw [h,ordinary_rule.slope_mul hc hn,ordinary_rule.slope_mul hc (Nat.succ_pos _)]
  linarith only [slope_le_log hn,slope_nonneg (n+1)]

theorem product (hb : 1 < b) :
    rate rule b * relativeScale a b =
      (↑(b-a : ℕ) : ℝ) / a * slope rule b / log (log b) := by
  rw [relativeScale,← rate_mul_log rule hb]
  ring

/-- A sharp finite upper bound. The split at log b is independent of the rate. -/
theorem product_le (ha : 0 < a) (hab : a < b) (hg : a.gcd b = b-a) (he : D a = D b)
    (hl : 1 ≤ log (log b)) : rate rule b * relativeScale a b ≤ topRate := by
  let c := b-a
  have hc : 0 < c := Nat.sub_pos_of_lt hab
  have hd : c ∣ a := (show a.gcd b = c from hg) ▸ Nat.gcd_dvd_left a b
  obtain ⟨n,hn⟩ := hd
  have hb : b = c*(n+1) := by rw [mul_add,mul_one,← hn]; unfold c; omega
  have hp := Nat.pos_of_mul_pos_left (show 0 < c*n by rwa [← hn])
  have he' := index_bound hc hp (by rwa [← hn,← hb])
  rw [← hb] at he'
  rw [product (by omega), div_le_iff₀ (by linarith : 0 < log (log b))]
  have hu : (↑(b-a : ℕ) : ℝ) / a = 1 / (n:ℝ) := by
    change (c:ℝ) / a = _
    rw [hn,Nat.cast_mul]
    field_simp
  rw [hu,one_div,inv_mul_eq_div]
  rcases le_or_gt (n:ℝ) (log b) with hs | hs
  · exact he'.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hs) topRate_pos.le)
  refine le_trans (b := topRate) ?_ (le_mul_of_one_le_right topRate_pos.le hl)
  rw [div_le_iff₀ (by positivity)]
  exact (slope_le_log (ha.trans hab)).trans (mul_le_mul_of_nonneg_left hs.le topRate_pos.le)


section Limits

variable {u v : ℕ → ℕ} {x y : ℝ}

/-- Only the unscaled log ratio separates the deficit difference from
the product of the right rate and the scaled gap. -/
theorem product_limit (hu : Tendsto u atTop atTop)
    (hp : ∀ i, 1 < u i ∧ u i < v i ∧ D (u i) = D (v i))
    (hc : Tendsto (fun i => (v i:ℝ) / u i) atTop (𝓝 1))
    (hx : Tendsto (fun i => secondRate (u i)) atTop (𝓝 x))
    (hy : Tendsto (fun i => secondRate (v i)) atTop (𝓝 y)) :
    Tendsto (fun i => rate rule (v i) * relativeScale (u i) (v i)) atTop (𝓝 (y-x)) := by
  have hv := tendsto_atTop_mono (fun i => (hp i).2.1.le) hu
  have ht := change_loglog hu (fun i => ⟨(hp i).1,(hp i).2.1⟩) hc hx
  have h := (hy.sub ht).sub (((hc.log one_ne_zero).const_mul topRate).div_atTop (loglog_top hv))
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  obtain ⟨ha,hb,he⟩ := hp i
  have ha' := zero_lt_one.trans ha
  have hb' := ha'.trans hb
  rw [product (ha.trans hb),separation ha' hb he,secondRate,deficit,deficit,
    log_div (by positivity) (by positivity)]
  ring

/-- For the two endpoint deficits, the difference determines the
relative gap. No height inequality or divisibility is used here. -/
theorem scale_of_second (hu : Tendsto u atTop atTop)
    (hp : ∀ i, 1 < u i ∧ u i < v i ∧ D (u i) = D (v i))
    (hc : Tendsto (fun i => (v i:ℝ) / u i) atTop (𝓝 1))
    (hx : Tendsto (fun i => secondRate (u i)) atTop (𝓝 x))
    (hy : Tendsto (fun i => secondRate (v i)) atTop (𝓝 y)) :
    Tendsto (fun i => relativeScale (u i) (v i)) atTop (𝓝 ((y-x)/topRate)) := by
  have hv := tendsto_atTop_mono (fun i => (hp i).2.1.le) hu
  have hr := rate_of_second hv hy
  refine ((product_limit hu hp hc hx hy).div hr topRate_pos.ne').congr' ?_
  filter_upwards [hr.eventually_const_lt topRate_pos] with i hi
  exact mul_div_cancel_left₀ _ hi.ne'

end Limits
end Edge
end ArithmeticDerivative.Collision.Ordinary
