module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Definitions
public import ArithmeticDerivative.Conjectures.CollisionGaps.Isolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite lower and upper bound for the same collision gap

Remove the largest common power of two. At least one quotient is odd
and so its prime rates are bounded by the rate at three. Near the
maximum rate a large power of two must divide the difference.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Edge

variable {a b x : ℕ}

theorem odd_margin : 0 < topRate - 1/log 27 :=
  sub_pos.mpr ((div_lt_iff₀' pos27).mpr one_lt_cost)

/-- The ordinary derivative has a unique largest prime rate at two.
All other prime rates are at most the rate at three. -/
theorem two_isolated : IsolatedRate rule 2 topRate (1/log 27) := by
  refine ⟨Nat.prime_two,div_nonneg zero_le_one pos27.le,sub_pos.mp odd_margin,?_,?_⟩
  · simpa [topRate] using ordinary_two_power_rate ordinary_rule
      (show rule 2 = 1 by rw [rule,D_prime Nat.prime_two]; rfl) (by decide : 0 < 1)
  intro q hq hn
  have ho : ¬ 2 ∣ q := fun h => hn ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hs := odd_slope ordinary_rule (fun p hp => by rw [D_prime hp]; rfl) q ho
  apply (mul_le_mul_iff_left₀ (log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt))).mp
  rw [rate_mul_log rule hq.one_lt,one_div,inv_mul_eq_div,le_div_iff₀' pos27,
    Height.log_twenty_seven]
  exact hs

/-- The upper bound on the gap follows by bounding the rate at a. -/
theorem Edge.gap_loss (ha : 0 < a) (hab : a < b) (he : D a = D b) :
    topRate * log b * ↑(b-a : ℕ) ≤ deficit b * b :=
  two_isolated.gap_loss ordinary_rule ha hab (congrArg Nat.cast he)

/-- A finite inequality at every input, measuring the contribution
of the odd part to the loss. -/
theorem odd_loss (hx : 0 < x) :
    (topRate-1/log 27)*(log x-log ↑(ordProj[2] x : ℕ)) ≤ deficit x := by
  simpa [deficit] using two_isolated.prime_loss ordinary_rule hx le_rfl rfl

/-- One of the two reduced inputs is odd even if we remove only
the common power of two. -/
theorem parity_loss (ha : 0 < a) (hab : a < b) (he : D a = D b) :
    (topRate-1/log 27)*(log b-log ↑(ordProj[2] (a.gcd b) : ℕ)) ≤ deficit b :=
  two_isolated.prime_loss ordinary_rule ha hab.le (congrArg Nat.cast he)

/-- As the right rate approaches H, the exponent on the left tends
to one and the coefficient of b on the right tends to zero. -/
theorem gap_sandwich (ha : 0 < a) (hab : a < b) (he : D a = D b) :
    (b:ℝ)^(1-(topRate-rate rule b)/(topRate-1/log 27)) ≤ ↑(ordProj[2] (a.gcd b) : ℕ) ∧
    ordProj[2] (a.gcd b) ≤ a.gcd b ∧
    a.gcd b ≤ b-a ∧
    (↑(b-a : ℕ):ℝ) ≤ (topRate-rate rule b)/topRate*b :=
  two_isolated.gap_sandwich ordinary_rule ha hab (congrArg Nat.cast he)

/-- In particular, already at 99 percent of the maximum rate the
gap lies between b^0.98 and b/100. -/
theorem gap_near_max {ε : ℝ} (ha : 0 < a) (hab : a < b) (he : D a = D b)
    (hε : 0 ≤ ε) (hr : (1-ε)*topRate ≤ rate rule b) :
    (b:ℝ)^(1-2*ε) ≤ ↑(ordProj[2] (a.gcd b) : ℕ) ∧
    ordProj[2] (a.gcd b) ≤ a.gcd b ∧ a.gcd b ≤ b-a ∧ (↑(b-a : ℕ):ℝ) ≤ ε*b := by
  obtain ⟨hl,hp,hm,hu⟩ := gap_sandwich ha hab he
  have hd : topRate ≤ 2*(topRate-1/log 27) := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 4^2) (by norm_num : (4:ℝ)^2 ≤ 27)
    rw [log_pow] at hh
    push_cast at hh
    have ht : 2/log 27 ≤ topRate := by
      rw [div_le_iff₀' pos27]
      linarith only [mul_le_mul_of_nonneg_right hh topRate_pos.le,top_four]
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  refine ⟨le_trans ?_ hl,hp,hm,hu.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  · refine rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
      (sub_le_sub_left ?_ _)
    rw [div_le_iff₀ odd_margin]
    linarith only [hr,mul_le_mul_of_nonneg_left hd hε]
  rw [div_le_iff₀ topRate_pos]
  linarith only [hr]

end ArithmeticDerivative.Collision.Ordinary
