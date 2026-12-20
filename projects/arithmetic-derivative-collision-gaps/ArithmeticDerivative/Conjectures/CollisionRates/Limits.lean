module

public import ArithmeticDerivative.Conjectures.CollisionRates.Gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limiting rates at collisions

A single sufficiently good drop for each tolerance suffices. We approximate
one target by a rate at a positive integer, then choose the gap along a
geometric progression. A change of sign handles negative target rates.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ} {m n c K p : ℕ} {r s ε : ℝ}

theorem RateHit.move (g : RateHit d m K r (ε/2) n c) (hs : |s-r| < ε/2) :
    RateHit d m K s ε n c := by
  have shift (x : ℝ) (hx : |x - r| < ε/2) : |x - s| < ε := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hx
    obtain ⟨h₃, h₄⟩ := abs_lt.mp hs
    exact abs_lt.mpr (by constructor <;> linarith)
  exact ⟨g.index, g.gap, g.multiple, g.divides, g.equal, g.large,
    shift _ g.left, shift _ g.right⟩

theorem rate_neg (d : ℕ → ℤ) (n : ℕ) : rate (-d) n = -rate d n := by
  simp only [rate, Pi.neg_apply, Int.cast_neg, neg_div]

theorem spectrum_neg (hr : r ∈ spectrum d) : -r ∈ spectrum (-d) := by
  constructor
  · intro a ha
    apply le_neg.mpr
    refine hr.2 (-a) ?_
    intro p hp
    have e := ha p hp
    rwa [rate_neg, le_neg] at e
  · intro b hb
    apply neg_le.mp
    refine hr.1 (-b) ?_
    intro p hp
    have e := hb p hp
    rwa [rate_neg, neg_le] at e

theorem RateHit.of_neg (g : RateHit (-d) m K (-r) ε n c) : RateHit d m K r ε n c := by
  have he (x : ℕ) : |rate (-d) x - -r| = |rate d x - r| := by
    rw [rate_neg, ← neg_sub_neg, neg_neg, neg_neg, abs_sub_comm]
  exact ⟨g.index, g.gap, g.multiple, by simpa using g.divides, by simpa using g.equal,
    by simpa using g.large, by simpa only [he] using g.left, by simpa only [he] using g.right⟩

/-- Choose a sign for which the target is nonnegative and a positive
derivative value is available. At zero the second condition decides. -/
theorem LeibnizZ.choose_sign (h : LeibnizZ d) (hne : d ≠ 0) (hr : r ∈ spectrum d) :
    (0 ≤ r ∧ ∃ p : ℕ, 0 < p ∧ 0 < d p) ∨
    (0 ≤ -r ∧ ∃ p : ℕ, 0 < p ∧ 0 < (-d) p) := by
  by_cases hs : 0 ≤ r ∧ ∃ x : ℕ, 0 < x ∧ 0 < d x
  · exact Or.inl hs
  have hr' : r ≤ 0 := by
    by_contra! hpos
    apply hpos.not_ge
    refine hr.2 0 ?_
    intro x hx
    have hd : d x ≤ 0 := le_of_not_gt (fun e => hs ⟨hpos.le, x, hx.pos, e⟩)
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd) (by positivity))
      (Real.log_nonneg (by exact_mod_cast hx.one_lt.le))
  have hex : ∃ x : ℕ, 0 < x ∧ d x < 0 := by
    by_contra! hn
    have h0 : 0 ≤ r := by
      refine hr.1 0 ?_
      intro x hx
      exact div_nonneg (div_nonneg (by exact_mod_cast hn x hx.pos) (by positivity))
        (Real.log_nonneg (by exact_mod_cast hx.one_lt.le))
    apply hne
    funext x
    rcases x.eq_zero_or_pos with e | e
    · exact e ▸ h.zero
    · exact le_antisymm (le_of_not_gt (fun hgt => hs ⟨h0, x, e, hgt⟩)) (hn x e)
  obtain ⟨x, hx, hd⟩ := hex
  exact Or.inr ⟨neg_nonneg.mpr hr', x, hx, neg_pos.mpr hd⟩

private theorem positive_hit (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hr : r ∈ spectrum d) (h0 : 0 ≤ r) (hm : 0 < m) (K : ℕ) (hε : 0 < ε) :
    ∃ n c, RateHit d m K r ε n c := by
  -- Spend half the tolerance on the anchor and half on the collision.
  have hhalf := half_pos hε
  obtain ⟨x, hx, hd, he⟩ := h.approx_positive hp ha hr h0 hhalf
  obtain ⟨w, _, H⟩ := h.geometric_collisions (Nat.zero_lt_one.trans hx) hd
  obtain ⟨n, j, _, g, _⟩ := H m K 0 hm _ hhalf
  exact ⟨n, _, g.move (by rwa [abs_sub_comm])⟩

open Filter Topology

/-- A common limit along pairs of distinct inputs with equal outputs.
At stage i the gap is the gcd, is divisible by m i and divides the common value. -/
def RateSequence (d : ℕ → ℤ) (m : ℕ → ℕ) (r : ℝ) (a b : ℕ → ℕ) : Prop :=
  (∀ i, 1 < a i ∧ a i < b i ∧ m i ∣ b i - a i ∧
    Nat.gcd (a i) (b i) = b i - a i ∧ (↑(b i - a i) : ℤ) ∣ d (a i) ∧ d (a i) = d (b i)) ∧
  Tendsto a atTop atTop ∧
  Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1) ∧
  Tendsto (fun i => |(d (a i) : ℝ)| / b i) atTop atTop ∧
  Tendsto (fun i => rate d (a i)) atTop (𝓝 r) ∧
  Tendsto (fun i => rate d (b i)) atTop (𝓝 r)

/-- Existence with a prescribed divisor at each step. -/
def VariableGapLimit (d : ℕ → ℤ) (m : ℕ → ℕ) (r : ℝ) : Prop :=
  ∃ a b : ℕ → ℕ, RateSequence d m r a b

/-- Pass from approximations to a sequence without losing the individual inputs.
This also lets us keep track of the sizes of the chosen gaps. -/
theorem rateSequence_of_hits {m n c : ℕ → ℕ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (g : ∀ i, RateHit d (m i) i r (e i) (n i) (c i)) :
    RateSequence d m r (fun i => c i * n i) (fun i => c i * (n i + 1)) := by
  let a (i : ℕ) := c i * n i
  let b (i : ℕ) := c i * (n i + 1)
  have hn (i : ℕ) : i + 1 < n i := (g i).index
  have hc (i : ℕ) : 0 < c i := (g i).gap
  have hna (i : ℕ) : n i ≤ a i := Nat.le_mul_of_pos_left _ (hc i)
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun i => le_trans (Nat.le_succ i) (hn i).le) tendsto_id
  change RateSequence d m r a b
  refine ⟨?_, tendsto_atTop_mono hna ht, ?_, ?_, ?_, ?_⟩
  · intro i
    have hab : b i = a i + c i := by unfold a b; rw [mul_add, mul_one]
    have diff : b i - a i = c i := by rw [hab, Nat.add_sub_cancel_left]
    refine ⟨lt_of_le_of_lt (by omega : 1 ≤ i + 1) ((hn i).trans_le (hna i)),
      by rw [hab]; exact Nat.lt_add_of_pos_right (hc i), ?_, ?_, ?_, (g i).equal⟩
    · rw [diff]; exact (g i).multiple
    · rw [diff]; unfold a b; simp [Nat.gcd_mul_left]
    · rw [diff]; exact (g i).divides
  · have eqn : (fun i => (b i : ℝ) / a i) = fun i => 1 + (n i : ℝ)⁻¹ := by
      funext i
      have hpos : 0 < n i := by have := hn i; omega
      unfold a b
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, mul_div_mul_left _ _
        (show (c i : ℝ) ≠ 0 by exact_mod_cast (hc i).ne'), add_div, div_self (by positivity), one_div]
    rw [eqn]
    have hl := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
    simpa only [Function.comp_def, add_zero] using hl.const_add 1
  · refine tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    have hb : 0 < b i := Nat.mul_pos (hc i) (Nat.succ_pos _)
    apply le_of_lt
    rw [lt_div_iff₀ (by positivity)]
    exact_mod_cast (g i).large
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact (g i).left.le) he)
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact (g i).right.le) he)

/-- The limiting rates at collisions form the closed interval spanned by the prime rates. -/
theorem LeibnizZ.variable_gap_iff {m : ℕ → ℕ} (h : LeibnizZ d) (hne : d ≠ 0)
    (hm : ∀ i, 0 < m i) (r : ℝ) :
    VariableGapLimit d m r ↔ r ∈ spectrum d := by
  constructor
  · rintro ⟨a, _, ha, _, _, _, hleft, _⟩
    exact (spectrum_closed d).mem_of_tendsto hleft
      (Eventually.of_forall fun i => h.rate_mem (ha i).1)
  intro hr
  let e (i : ℕ) := ((i : ℝ) + 1)⁻¹
  have he : Tendsto e atTop (𝓝 0) := by
    have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp ht
  -- Use the prescribed m i and ask for error below 1/(i+1) at stage i. Taking K = i
  -- in RateHit gives n > i+1 and |d(a)|/b > i, so b/a = 1 + 1/n tends
  -- to one even as |d(a)|/b tends to infinity.
  have hits (i : ℕ) : ∃ n c, RateHit d (m i) i r (e i) n c := by
    rcases h.choose_sign hne hr with ⟨h0, p, hp, ha⟩ | ⟨h0, p, hp, ha⟩
    · exact positive_hit h hp ha hr h0 (hm i) i (by unfold e; positivity)
    obtain ⟨n, c, g⟩ := positive_hit h.negate hp ha (spectrum_neg hr) h0 (hm i) i
      (show 0 < e i by unfold e; positivity)
    exact ⟨n, c, g.of_neg⟩
  choose n c g using hits
  exact ⟨_, _, rateSequence_of_hits he g⟩

end ArithmeticDerivative.Collision
