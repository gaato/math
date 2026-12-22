module

public import ArithmeticDerivative.Partial.Rational.QuotientSharp
public import NumberTheory.RationalHeight.Bounds
import ArithmeticDerivative.Partial.Rational.QuotientParity
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The exceptional degree difference one

The negative valuations are -pt. At the reciprocal of an input, the
equation gives a p-adic approximation to the ratio of leading coefficients.
The indices t obey the same spacing as the first affine coefficients.
If the last index cancels that ratio, the previous step is strictly
larger than the usual spacing, which settles the height endpoint.
In degree at least two the last level cannot be full at that endpoint.
Two distinct reciprocal roots would force twice the valuation cost.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Polynomial NumberTheory.RationalHeight

variable {p t u k : ℕ} {P Q : ℚ[X]} {x y z : ℚ}

/-- Indices for the negative valuations -pt of actual solutions. -/
def negativeLevels (p : ℕ) (P Q : ℚ[X]) : Set ℕ :=
  {t | 0 < t ∧ ∃ x ∈ quotientFiber p P Q, padicValRat p x = -((p*t : ℕ) : ℤ)}

private def revAt (P Q : ℚ[X]) (t : ℕ) : ℚ[X] := P.reverse + C (t : ℚ) * Q.reverse

section
variable [hp : Fact p.Prime]

private theorem revAt_of_solution (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (ht : 0 < t)
    (he : x ∈ quotientFiber p P Q) (hx : padicValRat p x = -((p*t : ℕ) : ℤ)) :
    padicValRat p x⁻¹ = (p*t : ℕ) ∧ (revAt P Q t).eval x⁻¹ = 0 := by
  have hx' : padicValRat p x < 0 := by
    rw [hx]
    exact neg_neg_of_pos (by exact_mod_cast Nat.mul_pos hp.out.pos ht)
  obtain ⟨u,_,hu,heq⟩ := quotient_negative hP hQ hd hx' he
  have : t = u := Nat.eq_of_mul_eq_mul_left hp.out.pos
    (Int.ofNat_inj.mp (neg_injective (hx.symm.trans hu)))
  subst u
  exact ⟨by rw [padicValRat.inv,hx,neg_neg],by simpa [revAt] using heq⟩

private theorem revAt_root (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (ht : t ∈ negativeLevels p P Q) :
    ∃ z : ℚ, padicValRat p z = (p*t : ℕ) ∧ (revAt P Q t).eval z = 0 := by
  obtain ⟨ht,x,he,hx⟩ := ht
  exact ⟨x⁻¹,revAt_of_solution hP hQ hd ht he hx⟩

private theorem revAt_bound (hP : UnitEnds p P) (hQ : UnitEnds p Q) (t i : ℕ) :
    padicNorm p ((revAt P Q t).coeff i) ≤ 1 := by
  rw [revAt,coeff_add,coeff_C_mul]
  refine padicNorm.nonarchimedean.trans (max_le (hP.reverse.integral i) ?_)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat t)).trans
    (hQ.reverse.integral i)

private theorem eval_bound (hP : ∀ i, padicNorm p (P.coeff i) ≤ 1) (hx : padicNorm p x ≤ 1) :
    padicNorm p (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine padicNorm.sum_le' (F := fun i => P.coeff i * x^i) (fun i _ => ?_) zero_le_one
  rw [padicNorm.mul,IsAbsoluteValue.abv_pow (padicNorm p)]
  exact (mul_le_of_le_one_left (pow_nonneg (padicNorm.nonneg x) i) (hP i)).trans
    (pow_le_one₀ (padicNorm.nonneg x) hx)

private theorem split_eval (P : ℚ[X]) (x : ℚ) :
    P.eval x = x * P.divX.eval x + P.coeff 0 := by
  simpa only [eval_add,eval_mul,eval_X,eval_C] using
    congrArg (eval x) (X_mul_divX_add P).symm

private theorem root_bound (hP : ∀ i, padicNorm p (P.coeff i) ≤ 1)
    (hx : padicNorm p x ≤ 1) (hr : P.eval x = 0) :
    padicNorm p (P.coeff 0) ≤ padicNorm p x := by
  rw [split_eval,add_eq_zero_iff_neg_eq] at hr
  rw [← hr,padicNorm.neg,padicNorm.mul]
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (eval_bound
    (fun i => by rw [coeff_divX]; exact hP _) hx)

/-- Two distinct roots in the unit ball force the constant term to be
divisible by their product. The divided difference of the tail is integral. -/
private theorem root_product_bound (hP : ∀ i, padicNorm p (P.coeff i) ≤ 1)
    (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) (hne : x ≠ y)
    (hr : P.eval x = 0) (hs : P.eval y = 0) :
    padicNorm p (P.coeff 0) ≤ padicNorm p (x*y) := by
  rw [split_eval] at hr hs
  have he : (y-x) * P.divX.eval x = y * (P.divX.eval x - P.divX.eval y) := by
    linear_combination hs - hr
  have hb : padicNorm p (P.divX.eval x) ≤ padicNorm p y := by
    have h := integral_nonexpansive (P := P.divX)
      (fun i => by rw [coeff_divX]; exact hP _) hx hy
    have hpos := (padicNorm.nonneg _).lt_of_ne
      (padicNorm.ne_zero (p := p) (sub_ne_zero.mpr hne.symm)).symm
    apply le_of_mul_le_mul_left _ hpos
    rw [← padicNorm.mul,he,padicNorm.mul,mul_comm _ (padicNorm p y)]
    rw [← neg_sub y x,padicNorm.neg] at h
    exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  rw [add_eq_zero_iff_neg_eq] at hr
  rw [← hr,padicNorm.neg,padicNorm.mul,padicNorm.mul]
  exact mul_le_mul_of_nonneg_left hb (padicNorm.nonneg _)

private theorem small_level (ht : 0 < t) (hz : padicValRat p z = (p*t : ℕ)) :
    padicNorm p z < 1 := by
  have hv : 0 < padicValRat p z := hz.symm ▸ (by exact_mod_cast Nat.mul_pos hp.out.pos ht)
  rw [padicNorm.eq_zpow_of_ne_zero (show z ≠ 0 from fun h => by simp [h] at hv)]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (neg_lt_zero.mpr hv)

/-- A second root at zero forces strict contraction on the open ball. -/
private theorem two_roots (hP : ∀ i, padicNorm p (P.coeff i) ≤ 1)
    (h0 : P.coeff 0 = 0) (hy : padicNorm p y < 1) (hy0 : y ≠ 0) (hr : P.eval y = 0)
    (hx : padicNorm p x < 1) (hx0 : x ≠ 0) :
    padicNorm p (P.eval x) < padicNorm p x := by
  have hb (i) : padicNorm p (P.divX.coeff i) ≤ 1 := by rw [coeff_divX]; exact hP _
  rw [split_eval,h0,add_zero,mul_eq_zero] at hr
  have hc := (root_bound hb hy.le (hr.resolve_left hy0)).trans_lt hy
  rw [split_eval,h0,add_zero,padicNorm.mul]
  refine mul_lt_of_lt_one_right ((padicNorm.nonneg x).lt_of_ne (padicNorm.ne_zero hx0).symm) ?_
  rw [split_eval]
  refine padicNorm.nonarchimedean.trans_lt (max_lt ?_ hc)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) (eval_bound
    (fun i => by rw [coeff_divX]; exact hb _) hx.le)).trans_lt hx

private theorem level_cost (hz : padicValRat p z = (p*t : ℕ)) (ht : 0 < t)
    (hx : x ≠ 0) (h : padicNorm p x ≤ padicNorm p z) : p^(p*t) ≤ height x := by
  have ht' : 0 < padicValRat p z := by rw [hz]; exact_mod_cast Nat.mul_pos hp.out.pos ht
  have hz0 : z ≠ 0 := fun e => by simp [e] at ht'
  rw [padicNorm.eq_zpow_of_ne_zero hx,padicNorm.eq_zpow_of_ne_zero hz0,hz,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)] at h
  exact (Nat.pow_le_pow_right hp.out.pos (by omega)).trans (val_height hp.out x)

private theorem shifted_height (a : ℚ) (t : ℕ) : height (a+t) ≤ (t+1)*height a := by
  obtain ⟨hn,hd⟩ := height_iff.mp (le_refl (height a))
  rw [height,Rat.num_add,Rat.den_add,Rat.num_natCast,Rat.den_natCast,mul_one,
    Nat.cast_one,mul_one,add_mul,one_mul]
  refine max_le ((Int.natAbs_ediv_le_natAbs ..).trans ?_) ((Nat.div_le_self ..).trans ?_)
  · refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left t hd) hn
  · omega

private theorem exp_gt_square (ht : 0 < t) : (t+1)*t < p^(p*t) := by
  have h₁ : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have h₂ : 2^(2*t) ≤ p^(p*t) :=
    (Nat.pow_le_pow_left hp.out.two_le _).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_right t hp.out.two_le))
  apply lt_of_lt_of_le _ h₂
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt h₁ Nat.lt_two_pow_self (by omega)

private theorem constant_at (hQ : UnitEnds p Q) (P : ℚ[X]) (t : ℕ) :
    (revAt P Q t).coeff 0 = (P.leadingCoeff / Q.leadingCoeff + t) * Q.leadingCoeff := by
  rw [revAt,coeff_add,coeff_C_mul,coeff_zero_reverse,coeff_zero_reverse,add_mul,
    div_mul_cancel₀ _ (val_unit hQ.leading).1]

/-- Equality in the height cutoff is possible only when the leading
terms of the equation at level t cancel exactly. -/
private theorem level_height (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (ht : t ∈ negativeLevels p P Q) :
    t ≤ height (P.leadingCoeff / Q.leadingCoeff) ∧
    (height (P.leadingCoeff / Q.leadingCoeff) ≤ t → P.leadingCoeff / Q.leadingCoeff + t = 0) := by
  obtain ⟨z,hz,hr⟩ := revAt_root hP hQ hd ht
  have hb := root_bound (revAt_bound hP hQ t) (small_level ht.1 hz).le hr
  rw [constant_at hQ,padicNorm.mul,hQ.leading,mul_one] at hb
  by_cases he : P.leadingCoeff / Q.leadingCoeff + t = 0
  · have he' := eq_neg_of_add_eq_zero_left he
    rw [he',height_neg,height_nat ht.1]
    simp
  have hi := (exp_gt_square (p := p) ht.1).trans_le ((level_cost hz ht.1 he hb).trans
    (shifted_height _ _))
  have hh := Nat.lt_of_mul_lt_mul_left hi
  exact ⟨hh.le,fun h => False.elim (hh.not_ge h)⟩

private theorem gap_norm (hQ : UnitEnds p Q) (ht : 0 < t)
    (hz : padicValRat p z = (p*t : ℕ)) (hr : (revAt P Q t).eval z = 0) (u : ℕ) :
    padicNorm p ((u:ℚ)-t) = padicNorm p ((revAt P Q u).eval z) := by
  have hv : 0 < padicValRat p z := by rw [hz]; exact_mod_cast Nat.mul_pos hp.out.pos ht
  have he : (revAt P Q u).eval z = (u - (t:ℚ))*Q.reverse.eval z := by
    simp only [revAt,eval_add,eval_mul,eval_C,add_eq_zero_iff_eq_neg] at hr ⊢
    rw [hr,sub_mul,add_comm,sub_eq_add_neg]
  rw [he,padicNorm.mul,hQ.reverse.unit_eval hv,mul_one]

/-- Increasing negative-level indices obey the affine record spacing.
The last step is strict if its leading coefficient cancels. -/
theorem quotient_level_step (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1)
    (ht : t ∈ negativeLevels p P Q) (hu : u ∈ negativeLevels p P Q) (hlt : t < u) :
    t + p^(p*t) ≤ u ∧
      (P.leadingCoeff / Q.leadingCoeff + u = 0 → t + p^(p*t) < u) := by
  obtain ⟨z,hz,hr⟩ := revAt_root hP hQ hd ht
  obtain ⟨y,hy,hs⟩ := revAt_root hP hQ hd hu
  have ht' := small_level ht.1 hz
  have hu' := small_level hu.1 hy
  have hz0 : z ≠ 0 := by
    have h : 0 < padicValRat p z := by rw [hz]; exact_mod_cast Nat.mul_pos hp.out.pos ht.1
    exact fun e => by simp [e] at h
  have hy0 : y ≠ 0 := by
    have h : 0 < padicValRat p y := by rw [hy]; exact_mod_cast Nat.mul_pos hp.out.pos hu.1
    exact fun e => by simp [e] at h
  have hl : padicNorm p y < padicNorm p z := by
    rw [padicNorm.eq_zpow_of_ne_zero hy0,padicNorm.eq_zpow_of_ne_zero hz0,hz,hy,
      zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt),neg_lt_neg_iff]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hlt hp.out.pos
  have he : padicNorm p ((u-t : ℕ) : ℚ) = padicNorm p ((revAt P Q u).eval z) := by
    rw [Nat.cast_sub hlt.le,gap_norm hQ ht.1 hz hr]
  have hv := revAt_bound hP hQ u
  have bound : padicNorm p ((u-t : ℕ) : ℚ) ≤ padicNorm p z := by
    rw [he,split_eval]
    refine padicNorm.nonarchimedean.trans (max_le ?_ ((root_bound hv hu'.le hs).trans hl.le))
    rw [padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (eval_bound
      (fun i => by rw [coeff_divX]; exact hv _) ht'.le)
  have hdif := Nat.sub_pos_of_lt hlt
  have h := level_cost hz ht.1 (Nat.cast_ne_zero.mpr hdif.ne') bound
  rw [height_nat hdif] at h
  refine ⟨by omega,fun h0 => ?_⟩
  have hz' : (revAt P Q u).coeff 0 = 0 := by rw [constant_at hQ,h0,zero_mul]
  have hlt' := he.trans_lt (two_roots hv hz' hu' hy0 hs ht' hz0)
  by_contra! hl'
  rw [show u-t = p^(p*t) by omega,Nat.cast_pow,padicNorm.eq_zpow_of_ne_zero hz0,hz,
    zpow_neg,zpow_natCast,IsAbsoluteValue.abv_pow (padicNorm p)] at hlt'
  rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    padicValRat.self hp.out.one_lt,zpow_neg_one,inv_pow] at hlt'
  exact lt_irrefl _ hlt'

private theorem level_record (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1)
    (s : Finset ℕ) (hs : ∀ u ∈ s, u ∈ negativeLevels p P Q) (hk : k < s.card) :
    ∃ u ∈ s, affineRecord p k ≤ u ∧
      (0 < k → P.leadingCoeff / Q.leadingCoeff + u = 0 → affineRecord p k < u) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hk
    exact ⟨u,hu,(hs u hu).1,by simp⟩
  | succ k ih =>
    have hne := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
    let u := s.max' hne
    have hu := s.max'_mem hne
    obtain ⟨t,ht,hl,_⟩ := ih (s.erase u)
      (fun v hv => hs v (Finset.mem_erase.mp hv).2)
      (by rw [Finset.card_erase_of_mem hu]; omega)
    obtain ⟨ht',ht⟩ := Finset.mem_erase.mp ht
    have htu : t < u := lt_of_le_of_ne (s.le_max' _ ht) ht'
    obtain ⟨h₁,h₂⟩ := quotient_level_step hP hQ hd (hs t ht) (hs u hu) htu
    have h : affineRecord p (k+1) ≤ t + p^(p*t) := Nat.add_le_add hl
      (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left p hl))
    exact ⟨u,hu,h.trans h₁,fun _ he => h.trans_lt (h₂ he)⟩

private theorem finite_levels (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) : (negativeLevels p P Q).Finite :=
  (Set.finite_Icc 1 (height (P.leadingCoeff / Q.leadingCoeff))).subset
    (fun _ ht => ⟨ht.1,(level_height hP hQ hd ht).1⟩)

/-- A height at most the kth affine record allows at most k distinct
negative valuations. The restriction k ≥ 1 matters at height one. -/
theorem quotient_level_bound (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (hk : 0 < k)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p k) :
    (negativeLevels p P Q).Finite ∧ (negativeLevels p P Q).ncard ≤ k := by
  have hf := finite_levels hP hQ hd
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  by_contra! hc
  obtain ⟨u,hu,hl,he⟩ := level_record hP hQ hd hf.toFinset (fun _ => hf.mem_toFinset.mp) hc
  obtain ⟨hb,h⟩ := level_height hP hQ hd (hf.mem_toFinset.mp hu)
  exact (he hk (h (hh.trans hl))).not_ge (hb.trans hh)

private def branch (P Q : ℚ[X]) (t : ℕ) : ℚ[X] := P + C (t:ℚ) * (X * Q)

private theorem branch_degree (hd : P.natDegree = Q.natDegree + 1) (t : ℕ) :
    (branch P Q t).natDegree ≤ P.natDegree := by
  refine natDegree_add_le .. |>.trans (max_le le_rfl ((natDegree_C_mul_le ..).trans ?_))
  exact natDegree_mul_le.trans (by rw [natDegree_X,hd,add_comm])

private theorem final_height (ht : 0 < t) (hl : affineRecord p k ≤ t) :
    (t+1)*affineRecord p (k+1) < p^(p*(t+t)) := by
  let U := p^(p*t)
  have h : 2*(t+1) ≤ U := calc
    2*(t+1) ≤ 2^t * 2^t := Nat.mul_le_mul (by
      exact (show 2 = 2^1 by rfl).le.trans (Nat.pow_le_pow_right (by decide) ht))
      Nat.lt_two_pow_self
    _ = 2^(2*t) := by rw [two_mul,pow_add]
    _ ≤ U := (Nat.pow_le_pow_left hp.out.two_le _).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_right t hp.out.two_le))
  have h' : affineRecord p (k+1) ≤ t + U := Nat.add_le_add hl
    (Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_left p hl))
  calc
    _ < (t+1)*(U+U) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ = 2*(t+1)*U := by ring
    _ ≤ U*U := Nat.mul_le_mul_right _ h
    _ = _ := by rw [mul_add,pow_add]

/-- Near the final possible record, two solutions on the same negative
level require exact cancellation of the leading coefficients. -/
private theorem final_cancel (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p (k+1))
    (ht : 0 < t) (hl : affineRecord p k ≤ t)
    (ex : x ∈ quotientFiber p P Q) (hx : padicValRat p x = -((p*t : ℕ) : ℤ))
    (ey : y ∈ quotientFiber p P Q) (hy : padicValRat p y = -((p*t : ℕ) : ℤ))
    (hne : x ≠ y) : P.leadingCoeff / Q.leadingCoeff + t = 0 := by
  obtain ⟨vx,rx⟩ := revAt_of_solution hP hQ hd ht ex hx
  obtain ⟨vy,ry⟩ := revAt_of_solution hP hQ hd ht ey hy
  have h := root_product_bound (revAt_bound hP hQ t) (small_level ht vx).le
    (small_level ht vy).le (inv_injective.ne hne) rx ry
  rw [constant_at hQ,padicNorm.mul,hQ.leading,mul_one] at h
  have nz {z : ℚ} (hv : padicValRat p z = (p*t : ℕ)) : z ≠ 0 := by
    have hpos : 0 < padicValRat p z := by rw [hv]; exact_mod_cast Nat.mul_pos hp.out.pos ht
    exact fun e => by simp [e] at hpos
  have hv : padicValRat p (x⁻¹*y⁻¹) = (p*(t+t) : ℕ) := by
    rw [padicValRat.mul (nz vx) (nz vy),vx,vy,mul_add,Nat.cast_add]
  by_contra he
  exact (final_height ht hl).not_ge ((level_cost hv (by omega) he h).trans
    ((shifted_height _ _).trans (Nat.mul_le_mul_left _ hh)))

omit hp in
private theorem branch_ne_zero (hP : UnitEnds p P) (Q : ℚ[X]) (t : ℕ) :
    branch P Q t ≠ 0 := by
  intro h
  have ha := congrArg (eval 0) h
  simp [branch,← coeff_zero_eq_eval_zero] at ha
  have := hP.constant
  simp [ha] at this

private theorem branch_root (hP : UnitEnds p P) (he : x ∈ quotientFiber p P Q)
    (hs : padicValRat p x = -((p*t : ℕ) : ℤ)) :
    x ∈ (branch P Q t).roots.toFinset := by
  have hb := branch_ne_zero hP Q t
  rw [Multiset.mem_toFinset,mem_roots hb,IsRoot.def,branch,eval_add,eval_mul,eval_mul,eval_C,eval_X]
  have h := he.2
  rw [dp_eq hp.out,hs,div_eq_div_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero) he.1] at h
  push_cast at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℚ) ≠ 0)
  linear_combination -h

open scoped Classical

/-- Count only the roots with the specified valuation, even if the
branch polynomial happens to have other rational roots. -/
private def rootsAt (p : ℕ) (P Q : ℚ[X]) (t : ℕ) : Finset ℚ :=
  (branch P Q t).roots.toFinset.filter
    (fun x => x ∈ quotientFiber p P Q ∧ padicValRat p x = -((p*t : ℕ) : ℤ))

private theorem mem_rootsAt (hP : UnitEnds p P) (he : x ∈ quotientFiber p P Q)
    (hs : padicValRat p x = -((p*t : ℕ) : ℤ)) : x ∈ rootsAt p P Q t :=
  Finset.mem_filter.mpr ⟨branch_root hP he hs,he,hs⟩

omit hp in
private theorem rootsAt_bound (p : ℕ) (P Q : ℚ[X]) (t : ℕ) :
    (rootsAt p P Q t).card ≤ (branch P Q t).natDegree :=
  Finset.card_filter_le .. |>.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

private theorem degree_of_cancel (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (he : P.leadingCoeff / Q.leadingCoeff + t = 0) :
    padicNorm p (t : ℚ) = 1 ∧ (branch P Q t).natDegree < P.natDegree := by
  refine ⟨?_,lt_of_le_of_ne (branch_degree hd t) ?_⟩
  · rw [eq_neg_of_add_eq_zero_right he,padicNorm.neg,padicNorm.div,
      hP.leading,hQ.leading,div_one]
  intro heq
  apply (leadingCoeff_ne_zero.mpr (branch_ne_zero hP Q t))
  rw [← coeff_natDegree,heq,branch,coeff_add,coeff_C_mul,coeff_natDegree,hd,
    coeff_X_mul,coeff_natDegree]
  rw [← div_mul_cancel₀ P.leadingCoeff (val_unit hQ.leading).1,← add_mul,he,zero_mul]

private theorem final_degree (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p (k+1))
    (ht : 0 < t) (hl : affineRecord p k ≤ t) (hc : 1 < (rootsAt p P Q t).card) :
    padicNorm p (t : ℚ) = 1 ∧ (branch P Q t).natDegree < P.natDegree := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨_,ex,vx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,ey,vy⟩ := Finset.mem_filter.mp hy
  have he := final_cancel hP hQ hd hh ht hl ex vx ey vy hne
  exact degree_of_cancel hP hQ hd he

private theorem final_lt (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (hn : 2 ≤ P.natDegree)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p (k+1))
    (ht : 0 < t) (hl : affineRecord p k ≤ t) :
    (rootsAt p P Q t).card < P.natDegree := by
  by_cases hc : (rootsAt p P Q t).card ≤ 1
  · omega
  exact (rootsAt_bound ..).trans_lt (final_degree hP hQ hd hh ht hl (lt_of_not_ge hc)).2

private theorem level_cover (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (hf : (negativeLevels p P Q).Finite) :
    (quotientFiber p P Q).Finite ∧ (quotientFiber p P Q).ncard ≤
      (∑ t ∈ insert 0 hf.toFinset, (rootsAt p P Q t).card) + 1 := by
  let S := insert 0 hf.toFinset
  let R := S.biUnion (rootsAt p P Q)
  let A := {x ∈ quotientFiber p P Q | 0 < padicValRat p x}
  have ha : A.Subsingleton := by
    rintro x ⟨ex,hx⟩ y ⟨ey,hy⟩
    exact hP.positive_unique hQ hx hy ex ey
  have sub : quotientFiber p P Q ⊆ ↑R ∪ A := by
    intro x hx
    rcases lt_trichotomy (padicValRat p x) 0 with hv|hv|hv
    · obtain ⟨t,ht,hs,_⟩ := quotient_negative hP hQ hd hv hx
      have hm : t ∈ S := Finset.mem_insert_of_mem (hf.mem_toFinset.mpr ⟨ht,x,hx,hs⟩)
      exact Or.inl (Finset.mem_biUnion.mpr ⟨t,hm,mem_rootsAt hP hx hs⟩)
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨0,Finset.mem_insert_self ..,
        mem_rootsAt hP hx (by simpa using hv)⟩)
    · exact Or.inr ⟨hx,hv⟩
  have fin := R.finite_toSet.union ha.finite
  refine ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans
    ((Set.ncard_union_le ..).trans (Nat.add_le_add ?_ ((Set.ncard_le_one ha.finite).mpr ha)))⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_biUnion_le

private theorem level_count (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) :
    (quotientFiber p P Q).Finite ∧ (quotientFiber p P Q).ncard ≤
      ((negativeLevels p P Q).ncard + 1) * P.natDegree + 1 := by
  have hf := finite_levels hP hQ hd
  obtain ⟨fin,h⟩ := level_cover hP hQ hd hf
  refine ⟨fin,h.trans (Nat.add_le_add_right ?_ 1)⟩
  refine (Finset.sum_le_sum (fun t _ => (rootsAt_bound ..).trans (branch_degree hd t))).trans ?_
  rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card _ hf]
  exact Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)

end

/-- Every fixed quotient has a finite fiber. A bound for the leading
ratio is enough to control the exceptional degree difference one. -/
theorem quotient_finite (hp : p.Prime) (hP : UnitEnds p P) (hQ : UnitEnds p Q) :
    (quotientFiber p P Q).Finite := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : P.natDegree = Q.natDegree + 1
  · exact (level_count hP hQ hd).1
  · exact (quotient_bound hp hP hQ hd).1

/-- The numerator degree bounds the number of roots at each nonpositive
level. There is at most one solution of positive valuation in total. -/
theorem quotient_height (hp : p.Prime) (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (hk : 0 < k)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p k) :
    (quotientFiber p P Q).ncard ≤ (k+1) * P.natDegree + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hl := (quotient_level_bound hP hQ hd hk hh).2
  exact (level_count hP hQ hd).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl)) 1)

/-- From degree two onwards, the top negative level saves at least one
root whenever all k levels occur. This absorbs the possible positive solution. -/
theorem quotient_height_nonlin (hp : p.Prime) (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1) (hn : 2 ≤ P.natDegree) (hk : 0 < k)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord p k) :
    (quotientFiber p P Q).ncard ≤ (k+1) * P.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf,hl⟩ := quotient_level_bound hP hQ hd hk hh
  rcases hl.eq_or_lt with he|hlt
  · obtain _|k := k
    · omega
    rw [Set.ncard_eq_toFinset_card _ hf] at he
    obtain ⟨t,ht,hl,_⟩ := level_record hP hQ hd hf.toFinset
      (fun _ => hf.mem_toFinset.mp) (k := k) (by omega)
    have hlt := final_lt hP hQ hd hn hh (hf.mem_toFinset.mp ht).1 hl
    have hsum : (∑ u ∈ insert 0 hf.toFinset, (rootsAt p P Q u).card) <
        ∑ _u ∈ insert 0 hf.toFinset, P.natDegree :=
      Finset.sum_lt_sum (fun u _ => (rootsAt_bound ..).trans (branch_degree hd u))
        ⟨t,Finset.mem_insert_of_mem ht,hlt⟩
    rw [Finset.sum_const,smul_eq_mul] at hsum
    refine (level_cover hP hQ hd hf).2.trans ((Nat.succ_le_of_lt hsum).trans ?_)
    exact Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (by omega))
  · refine (level_count hP hQ hd).2.trans ?_
    rw [Nat.succ_mul k]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hlt) (by omega)

/-- At 2, full unit and negative classes force the linear coefficients of P
and P+tXQ to agree modulo 2 if the leading terms cancel in even degree.
In degree two a height less than three forces the same cancellation. -/
theorem quotient_first_dyadic (hP : UnitEnds 2 P) (hQ : UnitEnds 2 Q)
    (hd : P.natDegree = Q.natDegree + 1) (hn : 2 ≤ P.natDegree) (hev : Even P.natDegree)
    (hlow : 4 ≤ P.natDegree ∨ height (P.leadingCoeff / Q.leadingCoeff) < 3)
    (hh : height (P.leadingCoeff / Q.leadingCoeff) ≤ affineRecord 2 1) :
    (quotientFiber 2 P Q).ncard < 2 * P.natDegree := by
  classical
  obtain ⟨hf,hl⟩ := quotient_level_bound hP hQ hd (by decide : 0 < 1) hh
  rcases hl.eq_or_lt with he|hlt
  case inr =>
    have h := (level_count hP hQ hd).2
    rw [show (negativeLevels 2 P Q).ncard = 0 by omega,zero_add,one_mul] at h
    omega
  rw [Set.ncard_eq_toFinset_card _ hf] at he
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp he
  have ht' : t ∈ negativeLevels 2 P Q := hf.mem_toFinset.mp (by rw [ht]; simp)
  have ht0 := ht'.1
  have hb := (level_cover hP hQ hd hf).2
  rw [ht,Finset.sum_insert (by simp [ht0.ne]),Finset.sum_singleton] at hb
  have h₀ := (rootsAt_bound 2 P Q 0).trans (branch_degree hd 0)
  by_contra! hc
  have hbranch : padicNorm 2 (t:ℚ) = 1 ∧ (branch P Q t).natDegree < P.natDegree := by
    rcases hlow with hn' | hh'
    · exact final_degree hP hQ hd (k := 0) hh ht0 ht0 (by omega)
    have hu : padicNorm 2 (P.leadingCoeff / Q.leadingCoeff) = 1 := by
      rw [padicNorm.div,hP.leading,hQ.leading,div_one]
    obtain ⟨ha,hb⟩ := dyadic_unit_parts hu
    apply degree_of_cancel hP hQ hd
    apply (level_height hP hQ hd ht').2
    unfold height at hh' ⊢
    omega
  obtain ⟨hu,hdeg⟩ := hbranch
  have h₁ := rootsAt_bound 2 P Q t
  have root (i : ℕ) (x : ℚ) (hx : x ∈ rootsAt 2 P Q i) : (branch P Q i).eval x = 0 := by
    exact (mem_roots (branch_ne_zero hP Q i)).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  have hlin : padicNorm 2 (P.coeff 1) < 1 := by
    have hd' : P.natDegree = (rootsAt 2 P Q 0).card := by omega
    apply small_linear_of_split hP.constant (Finset.card_pos.mp (by omega)) hd'
    · simpa [branch] using root 0
    left
    refine ⟨hd' ▸ hev,fun x hx => ?_⟩
    simpa using (Finset.mem_filter.mp hx).2.2
  have hlin' : padicNorm 2 ((branch P Q t).coeff 1) < 1 := by
    apply small_linear_of_split (s := rootsAt 2 P Q t) (by simpa [branch] using hP.constant)
      (Finset.card_pos.mp (by omega)) (by omega) (root t)
    right
    intro x hx
    rw [(Finset.mem_filter.mp hx).2.2]
    exact neg_neg_of_pos (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) ht0)
  rw [branch,coeff_add,coeff_C_mul,coeff_X_mul] at hlin'
  have h := padicNorm.sub (p := 2) (q := P.coeff 1 + (t : ℚ) * Q.coeff 0)
    (r := P.coeff 1) |>.trans_lt (max_lt hlin' hlin)
  rw [add_sub_cancel_left,padicNorm.mul,hu,hQ.constant,one_mul] at h
  exact lt_irrefl _ h

/-- The affine family attains the height bound on levels and the
solution bound for degree one at every record after the first. -/
theorem quotient_level_sharp (hp : p.Prime) (hk : 0 < k) :
    let F : ℚ[X] := C (-(affineRecord p k : ℚ)) * X + C 1
    height F.leadingCoeff = affineRecord p k ∧
      (negativeLevels p F 1).ncard = k ∧ (quotientFiber p F 1).ncard = k+2 := by
  let : Fact p.Prime := ⟨hp⟩
  intro F
  obtain ⟨hF,hQ,hd,hl,hc⟩ : UnitEnds p F ∧ UnitEnds p (1 : ℚ[X]) ∧ F.natDegree = 1 ∧
      F.leadingCoeff = -(affineRecord p k : ℚ) ∧ (quotientFiber p F 1).ncard = k+2 :=
    quotient_affine hp k
  have ha : 0 < affineRecord p k := Nat.pos_of_ne_zero
    (fun e => affineRecord_unit hp k (e ▸ dvd_zero p))
  have hh : height F.leadingCoeff = affineRecord p k := by rw [hl,height_neg,height_nat ha]
  refine ⟨hh,?_,hc⟩
  have hdeg : F.natDegree = (1 : ℚ[X]).natDegree + 1 := by simpa using hd
  have hl := (level_count hF hQ hdeg).2
  rw [hc,hd,mul_one] at hl
  exact le_antisymm (quotient_level_bound hF hQ hdeg hk (by simpa using hh.le)).2
    (by omega)

/-- The first height, A₀ = 1, can already give a negative level.
The input is p^(-p) and the leading terms cancel. -/
theorem quotient_level_one (hp : p.Prime) :
    ∃ P Q : ℚ[X], UnitEnds p P ∧ UnitEnds p Q ∧ P.natDegree = 2 ∧ Q.natDegree = 1 ∧
      height (P.leadingCoeff / Q.leadingCoeff) = 1 ∧ 1 ∈ negativeLevels p P Q := by
  let : Fact p.Prime := ⟨hp⟩
  let a := -((p:ℚ)^p+1)
  let F : ℚ[X] := C (-1) * X^2 + (C a * X + C 1)
  let G : ℚ[X] := X + C 1
  have ha : padicNorm p a ≤ 1 := by
    dsimp [a]
    rw [padicNorm.neg]
    simpa using (padicNorm.of_nat (p := p) (p^p+1))
  have hd : F.natDegree = 2 := by
    have h : (C a * X + C (1:ℚ)).natDegree ≤ 1 :=
      natDegree_add_le .. |>.trans (max_le
        ((natDegree_C_mul_le _ _).trans (natDegree_X.le)) (by simp))
    unfold F
    rw [natDegree_add_eq_left_of_natDegree_lt,
      natDegree_C_mul_X_pow _ _ (by norm_num)]
    rw [natDegree_C_mul_X_pow _ _ (by norm_num)]
    exact Nat.lt_succ_of_le h
  have hl : F.leadingCoeff = -1 := by
    rw [← coeff_natDegree,hd]
    simp [F,coeff_one,coeff_X_pow]
  have hg : UnitEnds p G := UnitEnds.of_monic_linear padicNorm.one
  refine ⟨F,G,⟨?_,?_,?_⟩,hg,hd,natDegree_X_add_C _,?_,one_pos,
    ((p:ℚ)^p)⁻¹,⟨?_,?_⟩,?_⟩
  · rintro (_|_|_|i)
    · simp [F]
    · simpa [F,coeff_one,coeff_X_pow] using ha
    · simp [F,coeff_one,coeff_X_pow]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · simp [F]
  · simp [hl]
  · rw [hl,show G.leadingCoeff = 1 from leadingCoeff_X_add_C _,div_one,height_neg]
    simpa using height_nat (by decide : 0 < 1)
  · rw [show G = X + C 1 from rfl,eval_add,eval_X,eval_C]
    positivity
  · have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [dp_eq hp,padicValRat.inv,padicValRat.pow,padicValRat.self hp.one_lt]
    simp only [F,G,a,eval_add,eval_mul,eval_C,eval_pow,eval_X,mul_one,Int.cast_neg,
      Int.cast_natCast]
    field_simp
    ring
  · rw [padicValRat.inv,padicValRat.pow,padicValRat.self hp.one_lt,mul_one,mul_one]

/-- The improved bound for degree difference one is attained at k = 1, n = 2. -/
theorem quotient_height_four :
    {x : ℚ | 17 - 5*x ≠ 0 ∧ dp 2 x = (x-1)*(x+5)/(17-5*x)} = {1,-5,2,1/4} := by
  have h₁ : padicNorm 2 (-1) = 1 := by simp
  have h₅ : padicNorm 2 5 = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 2) 5).mpr (by decide)
  have h₁₇ : padicNorm 2 17 = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 2) 17).mpr (by decide)
  have hP := UnitEnds.mul (UnitEnds.of_monic_linear h₁) (UnitEnds.of_monic_linear h₅)
  have hn : ((X + C (-1)) * (X + C 5) : ℚ[X]).natDegree = 2 := by
    rw [natDegree_mul (X_add_C_ne_zero _) (X_add_C_ne_zero _),
      natDegree_X_add_C,natDegree_X_add_C]
  obtain ⟨hQ,hm⟩ := UnitEnds.linear (show padicNorm 2 (-5) = 1 by simpa using h₅) h₁₇
  have hf := quotient_finite Nat.prime_two hP hQ
  have hc := quotient_height_nonlin Nat.prime_two hP hQ (by rw [hn,hm]) hn.ge
    (by decide : 0 < 1) (by
      rw [leadingCoeff_mul,leadingCoeff_X_add_C,leadingCoeff_X_add_C,
        ← coeff_natDegree,hm]
      simp only [one_mul,coeff_add,coeff_C_mul_X,coeff_C]
      decide +kernel)
  rw [hn] at hc
  simp only [quotientFiber,eval_add,eval_mul,eval_C,eval_X,neg_mul,
    neg_add_eq_sub,← sub_eq_add_neg] at hf hc
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ (hc.trans ?_) hf
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide +kernel
  · norm_num [Set.ncard_insert_of_notMem,Set.mem_insert_iff]

end ArithmeticDerivative.PartialQ
