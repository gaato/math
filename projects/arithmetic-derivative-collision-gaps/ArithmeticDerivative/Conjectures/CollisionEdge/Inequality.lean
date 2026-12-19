module

public import ArithmeticDerivative.Conjectures.CollisionGaps.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite estimates for the second-order boundary

The difference need not equal the gcd. Write a = cx, b = cy with
x and y coprime. We retain the cost of the odd part of c and the
term log(y-x). This controls the common power of two along the boundary.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter

variable {a b c x y : ℕ} {ε : ℝ}

private theorem reduced_bound (hc : 0 < c) (hx : 0 < x) (hy : x < y) (hs : y ≤ 2*x)
    (he : 0 < ε)
    (h : log 4 * slope rule x + log 27 * slope rule y ≤
      (1+ε) * log y + log ↑(y-x : ℕ)) :
    log ↑(c*y : ℕ) - log ↑(c*y - c*x : ℕ) +
      (log 27 * topRate - ε - 1) * (log ↑(c*y : ℕ) - log ↑(ordProj[2] c : ℕ)) ≤
      log 4 * deficit (c*x) + log 27 * deficit (c*y) + log 2 := by
  have hp := hx.trans hy
  have hv := Nat.sub_pos_of_lt hy
  have hxy := log_le_log (Nat.cast_pos.mpr hp) (show (y:ℝ) ≤ 2*x by exact_mod_cast hs)
  rw [log_mul (by norm_num) (by positivity)] at hxy
  have hw := mul_nonneg he.le (sub_nonneg.mpr (log_le_log
    (Nat.cast_pos.mpr (Nat.ordProj_pos c 2)) (Nat.cast_le.mpr (Nat.ordProj_le 2 hc.ne'))))
  have hg := mul_nonneg pos4.le (nonneg hc)
  have ho := mul_le_mul_of_nonneg_left (odd_loss hc) pos27.le
  rw [← mul_assoc,mul_sub (log 27) topRate,mul_one_div_cancel pos27.ne'] at ho
  rw [additive hc hx,additive hc hp, ← Nat.mul_sub,
    Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  unfold deficit at hg ho ⊢
  linarith only [hxy,hw,h,hg,ho,congrArg (· * log x) top_four]

/-- Keep the slack between the actual gap and the common power of two. -/
theorem dyadic_bound (h : Height.PairBudget) (he : 0 < ε) :
    ∃ N : ℕ, ∀ a b : ℕ, 0 < a → a < b → b ≤ 2*a → N * (b-a) ≤ b → D a = D b →
      log b - log ↑(b-a : ℕ) +
        (log 27 * topRate - ε - 1) * (log b - log ↑(ordProj[2] (a.gcd b) : ℕ)) ≤
        log 4 * deficit a + log 27 * deficit b + log 2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε he)
  refine ⟨N,?_⟩
  intro a b ha hab hs hd heq
  let c := a.gcd b
  let x := a/c
  let y := b/c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left b ha
  have hx' : c*x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy' : c*y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hx : 0 < x := Nat.pos_of_mul_pos_left (hx' ▸ ha)
  have hy : x < y := Nat.lt_of_mul_lt_mul_left (by rwa [hx',hy'])
  have hy₀ := hx.trans hy
  have hs' : y ≤ 2*x := le_of_mul_le_mul_left (a := c) (by rwa [mul_left_comm c,hx',hy']) hc
  have hle : c ≤ b-a := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  have hi : N ≤ y := (Nat.le_div_iff_mul_le hc).mpr ((Nat.mul_le_mul_left _ hle).trans hd)
  have hsl : (D y:ℝ)/y ≤ (D x:ℝ)/x := by
    have hle : slope rule (c*y) ≤ slope rule (c*x) := by
      rw [hx',hy']
      simp only [slope,rule,Int.cast_natCast,heq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hab.le)
    rw [ordinary_rule.slope_mul hc hy₀,ordinary_rule.slope_mul hc hx] at hle
    simpa [slope,rule] using le_of_add_le_add_left hle
  have hu := hN y hi x hx hy (Nat.coprime_div_gcd_div_gcd hc) hsl
  have hb := reduced_bound hc hx hy hs' he (by simpa [slope,rule] using hu)
  rwa [hx',hy'] at hb

theorem relative_bound (h : Height.PairBudget) (he : 0 < ε)
    (ht : 1 ≤ log 27 * topRate - ε) :
    ∃ N : ℕ, ∀ a b : ℕ, 0 < a → a < b → b ≤ 2*a → N * (b-a) ≤ b → D a = D b →
      (log 27 * topRate - ε) * (log b - log ↑(b-a : ℕ)) ≤
        log 4 * deficit a + log 27 * deficit b + log 2 := by
  obtain ⟨N,hN⟩ := dyadic_bound h he
  refine ⟨N,?_⟩
  intro a b ha hab hs hd heq
  obtain ⟨_,hp,hg,_⟩ := gap_sandwich ha hab heq
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.ordProj_pos (a.gcd b) 2))
    (Nat.cast_le.mpr (hp.trans hg))
  have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht)
  linarith only [hN a b ha hab hs hd heq,hm]

/-- Transfer the relative-gap estimate to a log log estimate. The
arbitrary slack ε absorbs log of the deficit with a constant error. -/
theorem transfer (ha : 0 < a) (hab : a < b) (he : D a = D b) (hε : 0 < ε) :
    log (log b) + log topRate + log ε - ε * deficit b ≤ log b - log ↑(b-a : ℕ) := by
  have hb := ha.trans hab
  have hl := log_pos (show (1:ℝ) < b by exact_mod_cast (show 1 < b by omega))
  have hp := topRate_pos
  have hd := Nat.sub_pos_of_lt hab
  have h₁ := gap_loss ha hab he
  have h₂ : 0 < deficit b := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h₁)
    (Nat.cast_nonneg _)
  have h₃ := log_le_log (by positivity) h₁
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h₃
  have h₄ := log_le_sub_one_of_pos (mul_pos hε h₂)
  rw [log_mul hε.ne' h₂.ne'] at h₄
  linarith only [h₃,h₄]

end ArithmeticDerivative.Collision.Ordinary.Edge
