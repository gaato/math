module

public import ArithmeticDerivative.Conjectures.CollisionGaps.Joint
public import ArithmeticDerivative.Conjectures.CollisionRates.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full gap exponent at every rate

The existing good drops give an additional estimate on the *relative*
logarithmic size of the gap. It holds even for targets tending to zero.
One drop suffices for an entire compact set of nonnegative rates.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision

open Real Filter Topology

variable {d : ℕ → ℤ} {m K n c T p : ℕ} {r ε : ℝ}

/-- The defect from exponent one is log(n+1) / log(c(n+1)).
A good drop makes the numerator small relative to the slope at cn. -/
theorem full_gap_of_drop (g : GoodDrop d n T) (h : LeibnizZ d)
    (u : RateHit d m K r ε n c) (hε : 0 < ε) (hT : r + ε < T * ε) :
    |log c / log ↑(c*(n+1) : ℕ) - 1| < ε := by
  have hc := u.gap
  have hn : 1 < n := by have := u.index; omega
  have hn' : 0 < n := by omega
  have hab : c*n < c*(n+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hc
  have ha := hn.trans_le (Nat.le_mul_of_pos_left n hc)
  have hb := ha.trans hab
  have ha' := log_pos (show (1:ℝ) < ↑(c*n : ℕ) by exact_mod_cast ha)
  have hb' := log_pos (show (1:ℝ) < ↑(c*(n+1) : ℕ) by exact_mod_cast hb)
  have hlog := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hc hn')) (Nat.cast_le.mpr hab.le)
  have hs : slope d c = dropAt d n := by
    rw [slope, (h.gap_iff n c).mp u.equal, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (by positivity)]
  have hstart : 0 < slope d n :=
    div_pos (Int.cast_pos.mpr g.start) (Nat.cast_pos.mpr hn')
  have hrate : rate d (c*n) < T * ε := (lt_add_of_sub_left_lt (abs_lt.mp u.left).2).trans
    (by linarith only [hT])
  have hx := (mul_lt_mul_of_pos_right hrate ha').trans_le
    (mul_le_mul_of_nonneg_left hlog (by positivity))
  rw [rate_mul_log _ ha, h.slope_mul hc hn', hs] at hx
  have hl : log ↑(n+1 : ℕ) < ε * log ↑(c*(n+1) : ℕ) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) T)
    linarith only [g.log, hx, hstart]
  rw [abs_of_nonpos (sub_nonpos.mpr (by rw [← gapExponent_scaled]; exact gapExponent_le_one hab))]
  have hsum : log ↑(c*(n+1) : ℕ) = log c + log ↑(n+1 : ℕ) := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  rw [neg_sub, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hb']
  linarith only [hsum, hl]

/-- The uniform window theorem with control of the gap exponent added. -/
theorem LeibnizZ.compact_full_gap (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hm : 0 < m) (K S : ℕ) (hε : 0 < ε)
    {I : Set ℝ} (hI : IsCompact I) (hs : I ⊆ spectrum d) (h0 : ∀ r ∈ I, 0 ≤ r) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ n : ℕ, X < n ∧ S * (n-X) < X ∧
      ∀ r ∈ I, ∃ c : ℕ, RateHit d m K r ε n c ∧
        |log c / log ↑(c*(n+1) : ℕ) - 1| < ε := by
  obtain ⟨M, hM⟩ := hI.bddAbove
  obtain ⟨U, hU⟩ := exists_nat_gt ((M + ε) / ε)
  obtain ⟨T, hT⟩ := h.compact_same_drop hp ha hm K hε hI hs h0
  obtain ⟨X₀, hX₀⟩ := h.dense_drops hp ha S (max T U)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨n, hn, hn', g⟩ := hX₀ X hX
  refine ⟨n, hn, hn', fun r hr => ?_⟩
  have gt := g.mono (le_max_left _ _)
  obtain ⟨c, hgap⟩ := hT n gt r hr
  have hit := (hgap n gt rfl).1
  have hr' : r ≤ M := hM hr
  exact ⟨c, hit, full_gap_of_drop (g.mono (le_max_right _ _)) h hit hε
    (lt_of_le_of_lt (by gcongr) ((div_lt_iff₀ hε).mp hU))⟩

private theorem positive_full (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hr : r ∈ spectrum d) (h0 : 0 ≤ r) (hm : 0 < m) (K : ℕ) (hε : 0 < ε) :
    ∃ n c, RateHit d m K r ε n c ∧ |log c / log ↑(c*(n+1) : ℕ) - 1| < ε := by
  obtain ⟨X₀,hX⟩ := h.compact_full_gap hp ha hm K 1 hε
    (isCompact_singleton (x := r)) (Set.singleton_subset_iff.mpr hr) (by simpa using h0)
  obtain ⟨n, _, _, hn⟩ := hX X₀ le_rfl
  exact ⟨n, hn r rfl⟩

/-- Keep the whole spectrum while imposing exponent one, even with a
different prescribed positive divisor at every step. -/
theorem LeibnizZ.full_gap_iff {m : ℕ → ℕ} (h : LeibnizZ d) (hne : d ≠ 0)
    (hm : ∀ i, 0 < m i) (r : ℝ) : JointLimit d m r 1 ↔ r ∈ spectrum d := by
  refine ⟨fun j => (h.variable_gap_iff hne hm r).mp j.variable, fun hr => ?_⟩
  apply JointLimit.of_hits
  intro i ε hε
  rcases h.choose_sign hne hr with ⟨h0,p,hp,ha⟩ | ⟨h0,p,hp,ha⟩
  · exact positive_full h hp ha hr h0 (hm i) i hε
  obtain ⟨n,c,g,hg⟩ := positive_full h.negate hp ha (spectrum_neg hr) h0 (hm i) i hε
  exact ⟨n,c,g.of_neg,hg⟩

end ArithmeticDerivative.Collision
