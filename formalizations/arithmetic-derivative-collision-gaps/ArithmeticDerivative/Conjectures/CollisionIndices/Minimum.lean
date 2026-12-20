module

public import ArithmeticDerivative.Conjectures.CollisionRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least scaling factor for the ordinary derivative

At the fixed input ratio (n+1)/n, the slope of the gap must be
D(n) - D(n+1). The upper endpoint of the rate interval gives a sharp
lower bound on the gap, attained by a power of four.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology

/-- The ordinary arithmetic derivative in the signed codomain. -/
abbrev rule (n : ℕ) : ℤ := D n

/-- Largest possible rate, attained at all positive powers of two. -/
def topRate : ℝ := 1 / (2 * log 2)

theorem topRate_pos : 0 < topRate := by
  unfold topRate
  have := log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem topRate_log : topRate * log 4 = 1 := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  rw [topRate, show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat,
    one_div_mul_cancel (by positivity)]

theorem spectrum_eq : spectrum rule = Set.Icc 0 topRate := by
  exact ordinary_spectrum fun p hp => by rw [rule, D_prime hp]; rfl

variable {c n t : ℕ}

/-- Signed difference, before dividing by the reduced index. -/
def decline (n : ℕ) : ℝ := (D n : ℝ) - D (n+1)

theorem decline_eq (n : ℕ) : decline n = dropAt rule n := by
  simp [decline,dropAt,rule]

theorem decline_nonneg : 0 ≤ decline n ↔ D (n+1) ≤ D n := by
  rw [decline,sub_nonneg,Nat.cast_le]

theorem slope_nonneg (n : ℕ) : 0 ≤ slope rule n := by
  simp only [slope, rule, Int.cast_natCast]
  positivity

theorem slope_le_log (hn : 0 < n) : slope rule n ≤ topRate * log n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
  · subst n
    simp [slope, rule]
  have he : rate rule n ∈ spectrum rule := ordinary_rule.rate_mem h
  rw [spectrum_eq] at he
  rw [← rate_mul_log rule h]
  exact mul_le_mul_of_nonneg_right he.2 (log_nonneg (by exact_mod_cast hn))

theorem scaled_iff (hc : 0 < c) :
    D (c*n) = D (c*(n+1)) ↔ slope rule c = (D n : ℝ) - D (n+1) := by
  rw [slope, div_eq_iff (by positivity), mul_comm _ (c:ℝ)]
  have h := ordinary_rule.gap_iff n c
  simp only [dropAt] at h
  unfold rule
  constructor
  · intro he
    exact_mod_cast h.mp (by exact_mod_cast he)
  · intro he
    exact_mod_cast h.mpr (by exact_mod_cast he)

theorem slope_four (t : ℕ) : slope rule (4^t) = t := by
  rw [ordinary_rule.slope_pow (by decide : 0 < 4)]
  have h : slope rule 4 = 1 := by
    rw [slope, rule, show D 4 = 4 by decide +kernel]
    norm_num
  rw [h, mul_one]

theorem log_four_pow (t : ℕ) : log (↑(4^t : ℕ) : ℝ) = t * log 4 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem scaled_of_drop (ht : D n = D (n+1) + t) :
    D (4^t*n) = D (4^t*(n+1)) := by
  rw [scaled_iff (by positivity), slope_four, ht, Nat.cast_add, add_sub_cancel_left]

theorem drop_nonneg (hc : 0 < c) (he : D (c*n) = D (c*(n+1))) :
    D (n+1) ≤ D n := by
  have hs := slope_nonneg c
  rw [(scaled_iff hc).mp he] at hs
  exact_mod_cast sub_nonneg.mp hs

theorem scalable_iff (n : ℕ) :
    (∃ c : ℕ, 0 < c ∧ D (c*n) = D (c*(n+1))) ↔ D (n+1) ≤ D n := by
  refine ⟨fun ⟨_,hc,he⟩ => drop_nonneg hc he,fun hn => ?_⟩
  exact ⟨4^(D n - D (n+1)), by positivity, scaled_of_drop (by omega)⟩

/-- A gap at this ratio exists exactly at a weak fall, with the sharp
minimum 4^t for a drop of t. In particular a tie has minimum gap one. -/
theorem minimum_gap (ht : D n = D (n+1) + t) :
    IsLeast {c : ℕ | 0 < c ∧ D (c*n) = D (c*(n+1))} (4^t) := by
  refine ⟨⟨by positivity, scaled_of_drop ht⟩, ?_⟩
  intro c h
  obtain ⟨hc,he⟩ := h
  have hs := slope_le_log hc
  rw [(scaled_iff hc).mp he, ht, Nat.cast_add, add_sub_cancel_left] at hs
  have hb : log (↑(4^t : ℕ) : ℝ) ≤ log c := by
    apply (mul_le_mul_iff_right₀ topRate_pos).mp
    rw [log_four_pow, mul_left_comm, topRate_log, mul_one]
    exact hs
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hb

variable {m K : ℕ} {ε b : ℝ}

/-- One n must work for the full interval. The gap may depend on the target. -/
def Covers (m K : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ r ∈ Set.Icc 0 topRate, ∃ c : ℕ, RateHit rule m K r ε n c

theorem Covers.nonneg (h : Covers m K ε n) : 0 ≤ decline n := by
  obtain ⟨c,g⟩ := h 0 ⟨le_rfl,topRate_pos.le⟩
  exact decline_nonneg.mpr (drop_nonneg g.gap (Int.natCast_inj.mp g.equal))

theorem Covers.mono {δ : ℝ} (h : Covers m K ε n) (he : ε ≤ δ) : Covers m K δ n := by
  intro r hr
  obtain ⟨c,g⟩ := h r hr
  exact ⟨c,{ g with left := g.left.trans_le he, right := g.right.trans_le he }⟩

/-- Coverage of the entire rate interval with an upper bound on log c. -/
def CoversWithin (m K : ℕ) (ε b : ℝ) (n : ℕ) : Prop :=
  ∀ r ∈ Set.Icc 0 topRate, ∃ c : ℕ, RateHit rule m K r ε n c ∧ log c ≤ b

theorem CoversWithin.covers (h : CoversWithin m K ε b n) : Covers m K ε n :=
  fun r hr => (h r hr).imp fun _ g => g.1

theorem CoversWithin.mono (h : CoversWithin m K ε b n) {b' : ℝ} (hb : b ≤ b') :
    CoversWithin m K ε b' n := by
  intro r hr
  obtain ⟨c,g,hc⟩ := h r hr
  exact ⟨c,g,hc.trans hb⟩

theorem slope_identity (hn : 0 < n) :
    n * slope rule n = decline n + ((n:ℝ)+1) * slope rule (n+1) := by
  simp only [decline,slope,rule,Int.cast_natCast,Nat.cast_succ]
  rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  ring

theorem log_successor_le (hn : 0 < n) : log ↑(n+1) ≤ log n + log 2 := by
  have hl := log_le_log (by positivity : (0:ℝ) < ↑(n+1))
    (show (↑(n+1):ℝ) ≤ (n:ℝ)*2 by exact_mod_cast (show n+1 ≤ n*2 by omega))
  rwa [log_mul (by positivity) (by norm_num)] at hl

theorem log_over_index :
    Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

end ArithmeticDerivative.Collision.Ordinary
