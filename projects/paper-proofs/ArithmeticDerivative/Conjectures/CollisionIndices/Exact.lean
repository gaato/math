module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Overlap
public import ArithmeticDerivative.Conjectures.CollisionIndices.Modulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact accuracy at every reduced index for the ordinary derivative

With no modulus restriction, the upper endpoint fixes the optimal
accuracy. There is exactly one correction, at n = 8. The endpoint
test, with this correction, works under arbitrary log budgets as well.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter

variable {n a c d K : ℕ} {ε b : ℝ}

/-- Half the separation between the left rate at 4⁶ and the right
rate at 4⁵·27 for the reduced pair (8,9). -/
def exception : ℝ := (topRate - 4 / (3 * log 12)) / 2

theorem exception_gt : topRate/8 < exception := by
  have h' := log_lt_log (by norm_num : (0:ℝ) < 4^7) (by norm_num : (4:ℝ)^7 < 3^9)
  rw [log_pow,log_pow] at h'
  norm_num at h'
  have h₁ : 4 / (3 * log 12) < 3 * topRate / 4 := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) (log_pos (by norm_num))),
      show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [topRate_log,mul_lt_mul_of_pos_left h' topRate_pos]
  unfold exception
  linarith

private theorem second_rate :
    (decline 8 + slope rule (8+1)) /
      (decline 8 * log 4 + (log 27 - log 4) + log ↑((8:ℕ)+1)) = 4 / (3 * log 12) := by
  rw [decline_eight,slope_nine,log_nine,← log_three_cube,
    show (12:ℝ) = 4*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  have h₄ := log_four_pos
  have h₃ := log_pos (by norm_num : (1:ℝ) < 3)
  rw [div_eq_div_iff (by linarith) (by positivity)]
  ring

private theorem second_log_pos :
    0 < decline 8 * log 4 + (log 27 - log 4) + log ↑((8:ℕ)+1) := by
  rw [decline_eight]
  exact add_pos (add_pos (mul_pos (by norm_num) log_four_pos) jump_pos)
    (log_pos (by norm_num))

/-- At eight no target between the highest reachable value for the
second gap and the lowest for the first can be approximated. -/
theorem eight_gap {m : ℕ} {r : ℝ} (g : RateHit rule m K r ε 8 c)
    (hr : r + ε ≤ topRate) : r - ε < 4 / (3 * log 12) := by
  obtain ⟨_,hc,_,hs,_,hu,hl⟩ := (hit_iff (by decide)).mp g
  have hfirst := first_jump hc (hs.trans (by simpa using decline_eight : decline 8 = ((6:ℕ):ℝ)))
  rw [show ((6:ℕ):ℝ) = decline 8 by simpa using decline_eight.symm] at hfirst
  have hne : log c ≠ decline 8 * log 4 := by
    intro hx
    have h8 : slope rule 8 = 3/2 := by norm_num [slope,rule,show D 8 = 12 by decide +kernel]
    have hlog : log ↑(8:ℕ) = 3*log 2 := by
      rw [show (↑(8:ℕ):ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]
    have h2 : topRate * log 2 = 1/2 := by
      have ht := topRate_log
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at ht
      linarith
    have hl' := hl.trans_le (mul_le_mul_of_nonneg_right hr (log_pair_pos hc (by decide)).le)
    rw [hx,hlog,h8] at hl'
    linarith only [hl',h2,congrArg (fun z => decline 8 * z) topRate_log]
  have hle := hfirst.resolve_left hne
  have hu' := (lt_div_iff₀ (log_pair_pos hc (by decide : 1 < 8+1))).mpr hu
  have hh := div_le_div_of_nonneg_left
    (add_nonneg (by rw [decline_eight]; norm_num : 0 ≤ decline 8) (slope_nonneg (8+1)))
    second_log_pos (add_le_add_left hle (log ↑((8:ℕ)+1)))
  rw [second_rate] at hh
  exact hu'.trans_le hh

theorem Covers.exception_lt (h : Covers 1 K ε 8) : exception < ε := by
  have hp := log_pos (by norm_num : (1:ℝ) < 12)
  rcases le_or_gt ε topRate with hε|hε
  case inr =>
    unfold exception
    linarith only [hε,topRate_pos,show 0 < 4 / (3 * log 12) by positivity]
  have he := (abs_nonneg _).trans_lt (h 0 ⟨le_rfl,topRate_pos.le⟩).choose_spec.left
  obtain ⟨c,g⟩ := h (topRate-ε) ⟨sub_nonneg.mpr hε,sub_le_self _ he.le⟩
  have hgap := eight_gap g (by linarith)
  unfold exception
  linarith only [hgap]

/-- There are no untested small indices. The implication at eight
accounts for the only failure of the two-endpoint test. -/
theorem exact_within (n K : ℕ) (ε b : ℝ) :
    CoversWithin 1 K ε b n ↔
      (∃ c : ℕ, RateHit rule 1 K 0 ε n c ∧ log c ≤ b) ∧
      (∃ c : ℕ, RateHit rule 1 K topRate ε n c ∧ log c ≤ b) ∧
      (n = 8 → exception < ε) := by
  constructor
  · exact fun h => ⟨h 0 ⟨le_rfl,topRate_pos.le⟩,h topRate ⟨topRate_pos.le,le_rfl⟩,
      fun hn => hn ▸ h.covers |>.exception_lt⟩
  rintro ⟨⟨a,ga,ha⟩,⟨c,gc,hc⟩,h8⟩
  apply sweep ga ha gc hc
  intro r hr hr' j hj _ hs hl
  have hn : 1 < n := by have := gc.index; omega
  have hd : 0 < decline n := by
    have hop := odd_cost gc
    have hv := log_pos (show (1:ℝ) < ↑(n+1) by exact_mod_cast (show 1 < n+1 by omega))
    apply lt_of_le_of_ne ((slope_nonneg j).trans_eq hs)
    rintro hz
    rw [← hz,zero_mul,zero_add] at hop
    linarith only [hop,mul_pos topRate_pos hv,mul_le_mul_of_nonneg_right
      (show 2*ε ≤ topRate by linarith) hv.le]
  have hn₄ : 4 ≤ n := by
    have he : D (n+1) < D n := by exact_mod_cast sub_pos.mp hd
    by_contra! h
    rcases (show n = 2 ∨ n = 3 by omega) with rfl|rfl <;> revert he <;> decide +kernel
  obtain ⟨d,hed⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp hd.le)
  have hde : decline n = d := by rw [decline,hed,Nat.cast_add,add_sub_cancel_left]
  obtain ⟨k,hjk,hsk,hstep⟩ := next_gap hj (by exact_mod_cast (hd.trans_eq hde)) (hs.trans hde)
  refine ⟨k,hjk,one_dvd _,hsk.trans hde.symm,?_⟩
  rw [← hde] at hstep
  rcases hstep with heq|ho
  · by_cases he : n = 8 ∧ log j = decline n * log 4
    · obtain ⟨rfl,hlog⟩ := he
      rw [heq,hlog,← lt_div_iff₀ second_log_pos,second_rate]
      have h := h8 rfl
      unfold exception at h
      linarith
    exact overlap hn₄ gc hr hr' hj hjk hs hl
      (Or.inl (even_overlap hn₄ gc hj hs heq (fun h h' => he ⟨h,h'⟩)))
  exact overlap hn₄ gc hr hr' hj hjk hs hl (Or.inr ho)

theorem exact_endpoints (n K : ℕ) (ε : ℝ) :
    Covers 1 K ε n ↔ (∃ c : ℕ, RateHit rule 1 K 0 ε n c) ∧
      (∃ c : ℕ, RateHit rule 1 K topRate ε n c) ∧ (n = 8 → exception < ε) := by
  constructor
  · intro h
    refine ⟨h 0 ⟨le_rfl,topRate_pos.le⟩,h topRate ⟨topRate_pos.le,le_rfl⟩,?_⟩
    rintro rfl
    exact h.exception_lt
  rintro ⟨⟨a,ga⟩,⟨c,gc⟩,he⟩
  exact ((exact_within n K ε (max (log a) (log c))).mpr
    ⟨⟨a,ga,le_max_left _ _⟩,⟨c,gc,le_max_right _ _⟩,he⟩).covers

/-- The loss at the upper endpoint when the least gap is used. -/
def loss (n : ℕ) : ℝ :=
  topRate - (decline n + slope rule (n+1)) / (decline n * log 4 + log ↑(n+1))

theorem least_rate (hd : decline n = (d:ℝ)) :
    loss n = topRate - rate rule (4^d * (n+1)) := by
  rw [loss,scaled_rate (by positivity) (by omega) ((slope_four d).trans hd.symm),log_four_pow,hd]

theorem loss_lt {m : ℕ} (g : RateHit rule m K topRate ε n c) : loss n < ε := by
  have hd := decline_nonneg.mpr (drop_nonneg g.gap (Int.natCast_inj.mp g.equal))
  have hn : 1 < n := by have := g.index; omega
  have hl := log_pos (show 1 < (↑(n+1):ℝ) by exact_mod_cast (show 1 < n+1 by omega))
  have hv := add_pos_of_nonneg_of_pos (mul_nonneg hd log_four_pos.le) hl
  rw [loss,sub_lt_comm,lt_div_iff₀ hv]
  exact top_test g

theorem loss_nonneg (hn : 1 < n) (hd : 0 ≤ decline n) : 0 ≤ loss n := by
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp hd)
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  have hv : 1 < 4^d * (n+1) :=
    (show 1 < n+1 by omega).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have he : rate rule (4^d * (n+1)) ∈ spectrum rule := ordinary_rule.rate_mem hv
  rw [spectrum_eq] at he
  rw [least_rate hde]
  exact sub_nonneg.mpr he.2

theorem least_hits_top (hn : K+1 < n) (hd : decline n = (d:ℝ))
    (hk : (K:ℝ) < decline n + slope rule (n+1)) (hl : loss n < ε) :
    RateHit rule 1 K topRate ε n (4^d) := by
  have hd' := (Nat.cast_nonneg _).trans_eq hd.symm
  have he := (loss_nonneg (by omega) hd').trans_lt hl
  have hv := log_pos (show 1 < (↑(n+1):ℝ) by exact_mod_cast (show 1 < n+1 by omega))
  have hl' := add_pos_of_nonneg_of_pos (mul_nonneg hd' log_four_pos.le) hv
  rw [loss,sub_lt_comm,lt_div_iff₀ hl'] at hl
  refine hit_top hn (by positivity) (one_dvd _) ((slope_four d).trans hd.symm) hk he ?_
  rwa [log_four_pow,← hd]

/-- Exact answer at every strict drop. With strict error bounds the
threshold is an infimum, and equality does not suffice. -/
theorem optimal (hd : 0 < decline n) :
    Covers 1 K ε n ↔ K+1 < n ∧ (K:ℝ) < decline n + slope rule (n+1) ∧
      loss n < ε ∧ (n = 8 → exception < ε) := by
  rw [exact_endpoints]
  constructor
  · rintro ⟨_,⟨c,g⟩,he⟩
    have hn := g.index
    exact ⟨hn,((hit_iff (by omega)).mp g).2.2.2.2.1,loss_lt g,he⟩
  rintro ⟨hn,hk,hl,h8⟩
  have he := (loss_nonneg (by omega) hd.le).trans_lt hl
  obtain ⟨d,hh⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp hd.le)
  have hde : decline n = d := by rw [decline,hh,Nat.cast_add,add_sub_cancel_left]
  exact ⟨zero_of_free one_pos hn he hk (by simpa [required_one] using hd),
    ⟨_,least_hits_top hn hde hk hl⟩,h8⟩

/-- At a tie the only possible gap is one. -/
theorem tie_iff (hd : decline n = 0) :
    Covers 1 K ε n ↔ RateHit rule 1 K 0 ε n 1 ∧ RateHit rule 1 K topRate ε n 1 := by
  have hne : n ≠ 8 := by rintro rfl; linarith only [hd,decline_eight]
  have hu {c : ℕ} {r : ℝ} (g : RateHit rule 1 K r ε n c) : c = 1 :=
    slope_zero g.gap (((scaled_iff g.gap).mp (Int.natCast_inj.mp g.equal)).trans hd)
  rw [exact_endpoints]
  constructor
  · rintro ⟨⟨a,ga⟩,⟨c,gc⟩,_⟩
    exact ⟨hu ga ▸ ga,hu gc ▸ gc⟩
  exact fun h => ⟨⟨_,h.1⟩,⟨_,h.2⟩,fun h => (hne h).elim⟩

end ArithmeticDerivative.Collision.Ordinary
