module

public import ArithmeticDerivative.Partial.Rational.Search
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A degree bound for rational right-hand sides

A solution of valuation zero is a root of the numerator. On the open
p-adic unit ball a contraction gives uniqueness. When the numerator
degree exceeds the denominator degree by two, inversion takes the
negative-valuation branch to the same problem with reversed polynomials.
All estimates take place in ℚ.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.PartialQ

open Polynomial

/-- Integral coefficients at p, with units at both ends.
Intermediate coefficients are allowed to vanish. -/
structure UnitEnds (p : ℕ) (P : ℚ[X]) : Prop where
  integral : ∀ i, padicNorm p (P.coeff i) ≤ 1
  constant : padicNorm p (P.coeff 0) = 1
  leading : padicNorm p P.leadingCoeff = 1

/-- Excluding poles explicitly matters because division in Lean is total. -/
def quotientFiber (p : ℕ) (P Q : ℚ[X]) : Set ℚ :=
  {x | Q.eval x ≠ 0 ∧ dp p x = P.eval x / Q.eval x}

variable {p : ℕ} {P Q : ℚ[X]} {x y : ℚ}

private theorem UnitEnds.constant_ne_zero (hP : UnitEnds p P) : P.coeff 0 ≠ 0 := by
  intro h
  have := hP.constant
  simp [h] at this

theorem UnitEnds.reverse (hP : UnitEnds p P) : UnitEnds p P.reverse := by
  have hn : constantCoeff P ≠ 0 := hP.constant_ne_zero
  constructor
  · intro i
    rw [coeff_reverse]
    exact hP.integral _
  · rw [coeff_zero_reverse]
    exact hP.leading
  · rw [reverse_leadingCoeff,trailingCoeff,natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hn]
    exact hP.constant

private theorem UnitEnds.neg (hP : UnitEnds p P) : UnitEnds p (-P) := by
  constructor
  · intro i
    rw [coeff_neg,padicNorm.neg]
    exact hP.integral i
  · rw [coeff_neg,padicNorm.neg]
    exact hP.constant
  · rw [leadingCoeff_neg,padicNorm.neg]
    exact hP.leading

section Valuations

variable [hp : Fact p.Prime]

private theorem power_nonexpansive (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) (n : ℕ) :
    padicNorm p (x^n - y^n) ≤ padicNorm p (x-y) := by
  induction n with
  | zero => simpa using (padicNorm.nonneg (p := p) (x-y))
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
    · rw [padicNorm.mul]
      exact (mul_le_of_le_one_right (padicNorm.nonneg _) hx).trans ih
    · rw [padicNorm.mul,IsAbsoluteValue.abv_pow (padicNorm p) y]
      exact mul_le_of_le_one_left (padicNorm.nonneg _) (pow_le_one₀ (padicNorm.nonneg _) hy)

/-- A polynomial with p-integral coefficients is 1-Lipschitz on the closed unit ball. -/
theorem integral_nonexpansive (hP : ∀ i, padicNorm p (P.coeff i) ≤ 1)
    (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (P.eval x - P.eval y) ≤ padicNorm p (x-y) := by
  rw [eval_eq_sum_range,eval_eq_sum_range,← Finset.sum_sub_distrib]
  refine padicNorm.sum_le' (fun i _ => ?_) (padicNorm.nonneg _)
  rw [← mul_sub,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (hP i)).trans
    (power_nonexpansive hx hy i)

private theorem UnitEnds.nonexpansive (hP : UnitEnds p P)
    (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (P.eval x - P.eval y) ≤ padicNorm p (x-y) :=
  integral_nonexpansive hP.integral hx hy

private theorem small_norm (hx : 0 < padicValRat p x) : padicNorm p x < 1 := by
  have hn : x ≠ 0 := fun h => by simp [h] at hx
  rw [padicNorm.eq_zpow_of_ne_zero hn]
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (neg_lt_zero.mpr hx)

/-- The constant term dominates inside the open unit ball. -/
theorem UnitEnds.unit_eval (hP : UnitEnds p P) (hx : 0 < padicValRat p x) :
    padicNorm p (P.eval x) = 1 := by
  have h := hP.nonexpansive (small_norm hx).le (y := 0) (by simp)
  rw [sub_zero] at h
  have he : padicNorm p (P.eval 0) = 1 := by
    simpa only [coeff_zero_eq_eval_zero] using hP.constant
  have hl : padicNorm p (P.eval x - P.eval 0) < padicNorm p (P.eval 0) := by
    rw [he]
    exact h.trans_lt (small_norm hx)
  have ht := padicNorm.add_eq_max_of_ne hl.ne
  rw [sub_add_cancel,max_eq_right hl.le,he] at ht
  exact ht

/-- A rational of p-adic norm one is a nonzero valuation-zero input. -/
theorem val_unit (hu : padicNorm p x = 1) : x ≠ 0 ∧ padicValRat p x = 0 := by
  have hz : x ≠ 0 := fun h => by simp [h] at hu
  rw [padicNorm.eq_zpow_of_ne_zero hz,
    zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast hp.out.ne_one),neg_eq_zero] at hu
  exact ⟨hz,hu⟩

private theorem val_dp (hx : padicValRat p x ≠ 0) :
    padicValRat p (dp p x) = padicValRat p x + padicValInt p (padicValRat p x) - 1 := by
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hs : (padicValRat p x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  rw [dp_eq hp.out,padicValRat.div (mul_ne_zero hx0 hs) (by exact_mod_cast hp.out.ne_zero),
    padicValRat.mul hx0 hs,padicValRat.self hp.out.one_lt,padicValRat.of_int]

private theorem positive_level (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hx : 0 < padicValRat p x) (he : x ∈ quotientFiber p P Q) : padicValRat p x = 1 := by
  have hu : padicNorm p (dp p x) = 1 := by
    rw [he.2,padicNorm.div,hP.unit_eval hx,hQ.unit_eval hx,div_one]
  have h := (val_unit hu).2
  rw [val_dp hx.ne'] at h
  omega

private theorem positive_equation (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hx : 0 < padicValRat p x) (he : x ∈ quotientFiber p P Q) :
    x * Q.eval x = p * P.eval x := by
  have h := he.2
  rw [dp_eq hp.out,positive_level hP hQ hx he,Int.cast_one,mul_one] at h
  rw [(div_eq_div_iff (by exact_mod_cast hp.out.ne_zero) he.1).mp h,mul_comm]

/-- If x and y were distinct, both terms on the right would have norm
strictly less than the norm of x - y. The factor Q(x) is a unit. -/
theorem UnitEnds.positive_unique (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hx : 0 < padicValRat p x) (hy : 0 < padicValRat p y)
    (ex : x ∈ quotientFiber p P Q) (ey : y ∈ quotientFiber p P Q) : x = y := by
  have he : (x-y)*Q.eval x = (p:ℚ)*(P.eval x-P.eval y) - y*(Q.eval x-Q.eval y) := by
    rw [sub_mul,mul_sub,mul_sub,positive_equation hP hQ hx ex,positive_equation hP hQ hy ey]
    ring
  by_contra hne
  have hn : 0 < padicNorm p (x-y) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero (sub_ne_zero.mpr hne)).symm
  have bound {c : ℚ} {F : ℚ[X]} (hc : padicNorm p c < 1) (hF : UnitEnds p F) :
      padicNorm p (c * (F.eval x-F.eval y)) < padicNorm p (x-y) := by
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_left (hF.nonexpansive (small_norm hx).le (small_norm hy).le)
      (padicNorm.nonneg _)).trans_lt (mul_lt_of_lt_one_left hn hc)
  apply lt_irrefl (padicNorm p (x-y))
  calc
    _ = padicNorm p ((x-y)*Q.eval x) := by rw [padicNorm.mul,hQ.unit_eval hx,mul_one]
    _ < _ := by
      rw [he]
      exact padicNorm.sub.trans_lt (max_lt (bound padicNorm.padicNorm_p_lt_one_of_prime hP)
        (bound (small_norm hy) hQ))

private theorem reverse_eval (hx : x ≠ 0) (F : ℚ[X]) :
    F.reverse.eval x⁻¹ * x ^ F.natDegree = F.eval x := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv,eval₂_id] using eval₂_reverse_mul_pow (RingHom.id ℚ) x F

/-- The leading term controls the valuation outside the closed unit ball. -/
private theorem UnitEnds.large_eval (hP : UnitEnds p P) (hx : padicValRat p x < 0) :
    P.eval x ≠ 0 ∧ padicValRat p (P.eval x) = P.natDegree * padicValRat p x := by
  have hn : x ≠ 0 := fun h => by simp [h] at hx
  have hi : 0 < padicValRat p x⁻¹ := by rw [padicValRat.inv]; exact neg_pos.mpr hx
  obtain ⟨hu,hv⟩ := val_unit (hP.reverse.unit_eval hi)
  rw [← reverse_eval hn P]
  refine ⟨mul_ne_zero hu (pow_ne_zero _ hn),?_⟩
  rw [padicValRat.mul hu (pow_ne_zero _ hn),hv,zero_add,padicValRat.pow]

/-- At degree difference one every negative valuation is -pt.
The reciprocal is a root of the reversed numerator plus t times the
reversed denominator. -/
theorem quotient_negative (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 1)
    (hx : padicValRat p x < 0) (he : x ∈ quotientFiber p P Q) :
    ∃ t : ℕ, 0 < t ∧ padicValRat p x = -((p*t : ℕ) : ℤ) ∧
      P.reverse.eval x⁻¹ + t * Q.reverse.eval x⁻¹ = 0 := by
  have hn : x ≠ 0 := fun e => by simp [e] at hx
  let s := (padicValRat p x).natAbs
  have hs : padicValRat p x = -(s:ℤ) := by unfold s; omega
  have hp0 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have eq : -(s:ℚ) * Q.reverse.eval x⁻¹ = p * P.reverse.eval x⁻¹ := by
    have e := he.2
    rw [dp_eq hp.out,hs,Int.cast_neg,Int.cast_natCast,div_eq_div_iff hp0 he.1,
      ← reverse_eval hn Q,← reverse_eval hn P,hd,pow_succ] at e
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero Q.natDegree hn) hn)
    linear_combination e
  have hi : 0 < padicValRat p x⁻¹ := by rw [padicValRat.inv]; exact neg_pos.mpr hx
  have h := congrArg (padicNorm p) eq
  rw [padicNorm.mul,padicNorm.neg,hQ.reverse.unit_eval hi,mul_one,
    padicNorm.mul,hP.reverse.unit_eval hi,mul_one] at h
  obtain ⟨t,ht⟩ := (padicNorm.nat_lt_one_iff s).mp
    (h.trans_lt padicNorm.padicNorm_p_lt_one_of_prime)
  rw [ht] at hs eq
  refine ⟨t,Nat.pos_of_ne_zero (fun e => by simp [e] at hs; omega),hs,?_⟩
  push_cast at eq
  apply mul_left_cancel₀ hp0
  linear_combination -eq

/-- For s < 0 the equation forces vₚ(s) = 1 + (deg P - deg Q - 1)s.
Since 0 ≤ vₚ(s) < -s, excluding degree difference one leaves only s = -1. -/
private theorem negative_level (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree ≠ Q.natDegree + 1)
    (hx : padicValRat p x < 0) (he : x ∈ quotientFiber p P Q) :
    P.natDegree = Q.natDegree + 2 ∧ padicValRat p x = -1 := by
  obtain ⟨hn,hv⟩ := hP.large_eval hx
  have eq := congrArg (padicValRat p) he.2
  rw [val_dp hx.ne,padicValRat.div hn he.1,hv,(hQ.large_eval hx).2] at eq
  have lt : padicValInt p (padicValRat p x) < (padicValRat p x).natAbs :=
    Nat.multiplicity_lt_self (Int.natAbs_ne_zero.mpr hx.ne)
  by_cases h : P.natDegree ≤ Q.natDegree
  · have hm := mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr h) hx.le
    omega
  have h₂ : (Q.natDegree : ℤ) + 2 ≤ P.natDegree := by omega
  have hm := mul_le_mul_of_nonpos_right h₂ hx.le
  rw [add_mul] at hm
  have h₁ : padicValRat p x = -1 := by omega
  rw [h₁,mul_neg_one,mul_neg_one] at eq
  omega

/-- In the exceptional degree difference two, the extra x² in the
denominator of Dₚ(1/x) cancels the change in the two degrees. -/
private theorem inverse_solution (hx : x ≠ 0) (hd : P.natDegree = Q.natDegree + 2)
    (he : x ∈ quotientFiber p P Q) :
    x⁻¹ ∈ quotientFiber p (-P.reverse) Q.reverse := by
  have hn : Q.reverse.eval x⁻¹ ≠ 0 := fun h => he.1 (by rw [← reverse_eval hx Q,h,zero_mul])
  have hi : dp p x⁻¹ = -(dp p x) / x^2 := by
    rw [dp_eq hp.out,dp_eq hp.out,padicValRat.inv,Int.cast_neg]
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    field_simp
  refine ⟨hn,?_⟩
  rw [hi,he.2,eval_neg,← reverse_eval hx P,← reverse_eval hx Q,hd,pow_add]
  field_simp

private theorem negative_unique (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree = Q.natDegree + 2)
    (hx : padicValRat p x < 0) (hy : padicValRat p y < 0)
    (ex : x ∈ quotientFiber p P Q) (ey : y ∈ quotientFiber p P Q) : x = y := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  apply inv_injective
  exact hP.reverse.neg.positive_unique hQ.reverse
    (by rw [padicValRat.inv]; exact neg_pos.mpr hx)
    (by rw [padicValRat.inv]; exact neg_pos.mpr hy)
    (inverse_solution hx0 hd ex) (inverse_solution hy0 hd ey)

end Valuations

/-- The only solutions off the numerator's zero set have valuation 1, or
valuation -1 when the numerator has exactly two more degrees. -/
theorem quotient_levels (hp : p.Prime) (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree ≠ Q.natDegree + 1) (he : x ∈ quotientFiber p P Q) :
    x ≠ 0 ∧ ((padicValRat p x = 0 ∧ P.eval x = 0) ∨ padicValRat p x = 1 ∨
      (P.natDegree = Q.natDegree + 2 ∧ padicValRat p x = -1)) := by
  let : Fact p.Prime := ⟨hp⟩
  rcases lt_trichotomy (padicValRat p x) 0 with hx|hx|hx
  · exact ⟨fun h => by simp [h] at hx,Or.inr (Or.inr (negative_level hP hQ hd hx he))⟩
  · have hz : P.eval x = 0 := by
      have h := he.2.symm
      rw [dp_eq hp,hx,Int.cast_zero,mul_zero,zero_div,div_eq_zero_iff] at h
      exact h.resolve_right he.1
    refine ⟨?_,Or.inl ⟨hx,hz⟩⟩
    rintro rfl
    exact hP.constant_ne_zero ((coeff_zero_eq_eval_zero _).trans hz)
  · exact ⟨fun h => by simp [h] at hx,Or.inr (Or.inl (positive_level hP hQ hx he))⟩

/-- For degree difference other than one, the rational equation with
nonzero denominator has at most deg P + 1 solutions, with one extra
possible solution precisely at degree difference two. -/
theorem quotient_bound (hp : p.Prime) (hP : UnitEnds p P) (hQ : UnitEnds p Q)
    (hd : P.natDegree ≠ Q.natDegree + 1) :
    (quotientFiber p P Q).Finite ∧
      (quotientFiber p P Q).ncard ≤ P.natDegree + if P.natDegree = Q.natDegree + 2 then 2 else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := P.roots.toFinset
  let A := {x ∈ quotientFiber p P Q | padicValRat p x = 1}
  let B := {x ∈ quotientFiber p P Q | P.natDegree = Q.natDegree + 2 ∧ padicValRat p x = -1}
  have hn : P ≠ 0 := fun h => hP.constant_ne_zero (by simp [h])
  have sub : quotientFiber p P Q ⊆ (↑R ∪ A) ∪ B := by
    intro x hx
    rcases (quotient_levels hp hP hQ hd hx).2 with ⟨_,hz⟩|h|h
    · exact Or.inl (Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)))
    · exact Or.inl (Or.inr ⟨hx,h⟩)
    · exact Or.inr ⟨hx,h⟩
  have ha : A.Subsingleton := by
    rintro x ⟨ex,hx⟩ y ⟨ey,hy⟩
    exact hP.positive_unique hQ (by omega) (by omega) ex ey
  have hb : B.Subsingleton := by
    rintro x ⟨ex,he,hx⟩ y ⟨ey,_,hy⟩
    exact negative_unique hP hQ he (by omega) (by omega) ex ey
  have hf := (R.finite_toSet.union ha.finite).union hb.finite
  refine ⟨hf.subset sub,(Set.ncard_le_ncard sub hf).trans ((Set.ncard_union_le ..).trans ?_)⟩
  have hr : (↑R : Set ℚ).ncard ≤ P.natDegree := by
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have h₁ := (Set.ncard_le_one ha.finite).mpr ha
  have h₂ := (Set.ncard_le_one hb.finite).mpr hb
  have hu := (Set.ncard_union_le (↑R) A).trans (Nat.add_le_add hr h₁)
  split
  · omega
  · rename_i h
    have he : B = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => h hx.2.1
    rw [he,Set.ncard_empty,Nat.add_zero]
    exact hu

end ArithmeticDerivative.PartialQ
