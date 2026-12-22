module

public import ArithmeticDerivative.Conjectures.Collisions.Positive
public import ArithmeticDerivative.Conjectures.Collisions.RationalLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound in terms of the relative gap

A large drop may start at a large negative value. Track the first time
the derivative falls below a negative quadratic to obtain a drop that
controls both the residue threshold and the final value. No hypothesis
on the prime values is required for integer-valued derivatives.
-/

public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ}

private theorem start (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) (N : ℕ) :
    ∃ x : ℕ, N < x ∧ 0 ≤ d x := by
  have h₁ : 1 < p := by
    by_contra! hn
    have he : p = 1 := by omega
    rw [he,h.one] at ha
    omega
  have h₂ : 1 < p ^ p := one_lt_pow₀ h₁ hp.ne'
  refine ⟨(p^p)^N, (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left h₂ N),?_⟩
  rw [h.pow (h.self_pow p) N]
  positivity

private theorem useful_drop (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      κ*n < (dropAt d n:ℝ) ∧ κ*n*(n+1) < (d n:ℝ) + n * (dropAt d n:ℝ) := by
  have hr : Rational.ProductRule (fun n => d n) := by
    intro x y _ _
    simp only [h x y,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_comm]
  obtain ⟨δ,hδ,hlarge⟩ := hr.drops ⟨p,hp,by exact_mod_cast ha.ne'⟩
  let κ := δ/4
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,?_⟩
  intro N
  obtain ⟨x,hx,hdx⟩ := start h hp ha N
  obtain ⟨y,hy,hdy⟩ := hlarge x
  simp only [Rat.cast_intCast] at hdy
  by_contra! hn
  have hb (n : ℕ) (hx' : x ≤ n) : -κ*n^2 ≤ (d n:ℝ) := by
    induction n,hx' using Nat.le_induction with
    | base =>
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _))
        (by exact_mod_cast hdx)
    | succ i hi ih =>
      by_contra! hc
      push_cast at hc
      have hki := mul_nonneg hk.le (Nat.cast_nonneg i : (0:ℝ) ≤ i)
      have hdrop : κ*i < (d i:ℝ) - d (i+1) := by linarith only [ih,hc,hki,hk]
      have he := hn i (hx.trans_le hi) (by simpa [dropAt] using hdrop)
      rw [dropAt,Int.cast_sub] at he
      have hi' : (0:ℝ) < i := by exact_mod_cast (Nat.zero_lt_of_lt (hx.trans_le hi))
      linarith only [he,mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ i+1),
        mul_lt_mul_of_pos_left hc hi']
  have ht := hb y hy.le
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast (Nat.zero_lt_of_lt hy)
  have hky : 0 < κ*y := mul_pos hk (by linarith only [hy'])
  have hdrop : κ*y < (d y:ℝ) - d (y+1) := by unfold κ at *; linarith only [hdy,hky]
  have he := hn y (hx.trans hy) (by simpa [dropAt] using hdrop)
  rw [dropAt,Int.cast_sub] at he
  have hpos : (0:ℝ) < y := by linarith only [hy']
  have hl := mul_lt_mul_of_pos_left hdy hpos
  have hkk := mul_le_mul_of_nonneg_left hy' hky.le
  unfold κ at ht he hkk hky
  linarith only [he,ht,hl,hkk,hky]

/-- A positive value anywhere suffices for the positive sign in the bound.
The gap divides the common value. -/
theorem LeibnizZ.linear_positive (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ m N : ℕ, 0 < m →
      ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ (c:ℤ) ∣ d (c*n) ∧
        κ*n*(↑(c*(n+1)):ℝ) < (d (c*n):ℝ) ∧ d (c*n) = d (c*(n+1)) := by
  obtain ⟨κ,hκ,hu⟩ := useful_drop h hp ha
  refine ⟨κ,hκ,?_⟩
  intro m N hm
  obtain ⟨T,hT⟩ := h.realize_drops hp ha hm
  obtain ⟨B,hB⟩ := exists_nat_gt ((T:ℝ) / κ)
  obtain ⟨n,hn,ht,hd⟩ := hu (max N B)
  have htn := (div_lt_iff₀ hκ).mp (hB.trans (Nat.cast_lt.mpr ((le_max_right N B).trans_lt hn)))
  rw [mul_comm] at htn
  have he : T < dropAt d n := by exact_mod_cast htn.trans ht
  obtain ⟨c,hc,hmc,hc'⟩ := hT n (Nat.zero_lt_of_lt hn) he.le
  have hcol := (h.gap_iff n c).mpr hc'
  refine ⟨n,c,(le_max_left _ _).trans_lt hn,hc,hmc,⟨_,h.common_value hcol⟩,?_,hcol⟩
  rw [h.common_value hcol]
  push_cast
  linarith only [mul_lt_mul_of_pos_left hd (by positivity : (0:ℝ) < c)]

/-- Every nonzero integer-valued product rule has arbitrarily close
collisions x < y with |d(x)| > κxy/(y-x), uniformly in the divisor m. -/
theorem PositiveRule.linear_close (h : PositiveRule d) (hne : ∃ r, 0 < r ∧ d r ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ m N : ℕ, 0 < m →
      ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ (c:ℤ) ∣ d (c*n) ∧
        κ*n*(↑(c*(n+1)):ℝ) < |(d (c*n):ℝ)| ∧ d (c*n) = d (c*(n+1)) := by
  obtain ⟨p,hp,hne⟩ := hne
  let f (n : ℕ) := oddExtension d n
  have hf : LeibnizZ f := by
    intro x y
    unfold f
    rw [Nat.cast_mul,h.extend]
  have hb (i : ℕ) (hi : 0 < i) : f i = d i := oddExtension_positive hi
  rw [← hb _ hp] at hne
  rcases hne.lt_or_gt with ha|ha
  · obtain ⟨κ,hκ,hc⟩ := hf.negate.linear_positive hp (show 0 < (-f) p by simpa)
    refine ⟨κ,hκ,?_⟩
    intro m N hm
    obtain ⟨n,c,hn,hc,hmc,hd,hv,he⟩ := hc m N hm
    have hn' := Nat.zero_lt_of_lt hn
    simp only [Pi.neg_apply,neg_inj,Int.cast_neg,dvd_neg,hb _ (Nat.mul_pos hc hn'),
      hb _ (Nat.mul_pos hc (Nat.succ_pos n))] at hd hv he
    exact ⟨n,c,hn,hc,hmc,hd,hv.trans_le (neg_le_abs _),he⟩
  obtain ⟨κ,hκ,hc⟩ := hf.linear_positive hp ha
  refine ⟨κ,hκ,?_⟩
  intro m N hm
  obtain ⟨n,c,hn,hc,hmc,hd,hv,he⟩ := hc m N hm
  have hn' := Nat.zero_lt_of_lt hn
  simp only [hb _ (Nat.mul_pos hc hn'),hb _ (Nat.mul_pos hc (Nat.succ_pos n))] at hd hv he
  exact ⟨n,c,hn,hc,hmc,hd,hv.trans_le (le_abs_self _),he⟩

end ArithmeticDerivative.Collision
