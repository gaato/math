module

public import ArithmeticDerivative.Conjectures.UnitPreimages.Shifted
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Order

/-!
# Finiteness for bounded denominator and bounded factor count

At a prefix a with D(a)<ka the smallest remaining prime is bounded by
a times the remaining length. Once D(a)>ka the whole remaining product
is at most d. Equality is impossible for a squarefree prefix.
-/

@[expose] public section
namespace ArithmeticDerivative.UnitPreimages

variable {a r n d k t M : ℕ}

/-- The coefficient in the numerator bound. M bounds the prefix already
removed from n, and t bounds the remaining number of prime factors. -/
def prefixBound : ℕ → ℕ → ℕ
  | 0, M => M
  | t+1, M => max M (prefixBound t (M*((t+1)*M)))

namespace Solution
variable (w : Solution n d k)
include w

theorem factor_count : n.primeFactorsList.length = n.primeFactors.card := by
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
    ((Nat.squarefree_iff_nodup_primeFactorsList w.hn.ne').mp w.numerator_squarefree)]

theorem prefix_ne (ha : a ∣ n) : D a ≠ k*a := by
  intro he
  have hc := (coprime_D_iff_squarefree a).mpr (w.numerator_squarefree.squarefree_of_dvd ha)
  have he' := hc.eq_one_of_dvd (by rw [he]; exact dvd_mul_left _ _)
  rw [he', D_one, mul_one] at he
  exact w.positive.ne he

theorem remainder_le (he : n = a*r) (ha : k*a < D a) : r ≤ d := by
  have hh := w.num
  rw [he, D_mul] at hh
  nlinarith only [hh, Nat.mul_le_mul_right r (Nat.succ_le_of_lt ha), Nat.zero_le (a*D r)]

theorem next_lt (he : n = a*r) (ha : D a < k*a) :
    r.minFac < r.primeFactorsList.length * a := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le ha.le
  have hp : 0 < h := by omega
  have e : ShiftedDerivativeEquation a h d r :=
    (shifted_iff hh.symm).mp (by rw [← he]; exact w.num)
  exact (Nat.le_mul_of_pos_left _ hp).trans_lt (e.upper (Nat.zero_lt_of_lt w.hd))

theorem prefix_bound (he : n = a*r) (ha : a ≤ M) (hl : r.primeFactorsList.length ≤ t) :
    n ≤ prefixBound t M * d := by
  have hd := Nat.zero_lt_of_lt w.hd
  induction t generalizing a r M with
  | zero =>
    have hr := (Nat.primeFactorsList_eq_nil r).mp
      (List.length_eq_zero_iff.mp (by omega))
    have hpos := Nat.pos_of_mul_pos_left (show 0 < a*r by rw [← he]; exact w.hn)
    rw [he, show r = 1 by omega, mul_one, prefixBound]
    exact ha.trans (Nat.le_mul_of_pos_right _ hd)
  | succ t ih =>
    rw [prefixBound]
    rcases lt_or_gt_of_ne (w.prefix_ne (a := a) ⟨r,he⟩) with h | h
    · have hb := w.next_lt he h
      have hr : r ≠ 1 := by rintro rfl; simp at hb
      have hp := Nat.minFac_prime hr
      have hh := hb.trans_le (Nat.mul_le_mul hl ha)
      obtain ⟨z,hz⟩ := Nat.minFac_dvd r
      have hz₀ : z ≠ 0 := by
        have hn := w.hn
        rw [he,hz] at hn
        exact (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hn)).ne'
      have hzl : z.primeFactorsList.length ≤ t := by
        have hl' : (r.minFac*z).primeFactorsList.length ≤ t+1 := hz ▸ hl
        rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hz₀).length_eq,
          Nat.primeFactorsList_prime hp, List.length_append, List.length_singleton] at hl'
        omega
      have he' : n = (a*r.minFac)*z := (he.trans (congrArg (a*·) hz)).trans (mul_assoc ..).symm
      exact (ih he' (Nat.mul_le_mul ha hh.le) hzl).trans (Nat.mul_le_mul_right d (le_max_right ..))
    · rw [he]
      exact Nat.mul_le_mul (ha.trans (le_max_left ..)) (w.remainder_le he h)

/-- In particular the coefficient does not depend on d or k. -/
theorem numerator_bound (ht : n.primeFactors.card ≤ t) : n ≤ prefixBound t 1 * d :=
  w.prefix_bound (one_mul n).symm le_rfl (w.factor_count.trans_le ht)

end Solution

theorem bounded_numerators_finite (D₀ t : ℕ) :
    Set.Finite {n : ℕ | n.primeFactors.card ≤ t ∧ ∃ d ≤ D₀, ∃ k, Solution n d k} := by
  refine (Set.finite_Iic (prefixBound t 1 * D₀)).subset ?_
  rintro n ⟨hc,d,hd,k,w⟩
  exact (w.numerator_bound hc).trans (Nat.mul_le_mul_left _ hd)

/-- Both bounds may be inequalities. Here x.den refers to the reduced fraction. -/
theorem bounded_factors_finite (D₀ t : ℕ) :
    Set.Finite {x : ℚ | 0 < x ∧ Dq x = 1 ∧ (¬ ∃ n : ℕ, x = (n : ℚ)) ∧
      x.den ≤ D₀ ∧ x.num.natAbs.primeFactors.card ≤ t} := by
  have hs := (bounded_numerators_finite D₀ t).prod (Set.finite_Iic D₀)
  refine (hs.image (fun r : ℕ × ℕ => (r.1 : ℚ) / r.2)).subset ?_
  rintro x ⟨hx,he,hn,hd,ht⟩
  exact ⟨(x.num.natAbs,x.den),⟨⟨ht,x.den,hd,(rational_iff hx).mp ⟨he,hn⟩⟩,hd⟩,repr hx⟩

/-- Infinitude forces at least one of two parameters to be unbounded. -/
theorem infinite_iff : InfinitelyManyNonIntegralUnitPreimages ↔
    (∀ B : ℕ, ∃ x : ℚ, 0 < x ∧ Dq x = 1 ∧ (¬ ∃ n : ℕ, x = (n : ℚ)) ∧ B < x.den) ∨
    (∀ t : ℕ, ∃ x : ℚ, 0 < x ∧ Dq x = 1 ∧ (¬ ∃ n : ℕ, x = (n : ℚ)) ∧
      t < x.num.natAbs.primeFactors.card) := by
  constructor
  · intro hi
    by_contra! h
    obtain ⟨⟨B,hB⟩,⟨t,ht⟩⟩ := h
    apply hi
    refine (bounded_factors_finite B t).subset ?_
    rintro x ⟨hx,he,hn⟩
    exact ⟨hx,he,hn,hB x hx he (not_exists.mp hn),ht x hx he (not_exists.mp hn)⟩
  · rintro (h | h) hf
    · obtain ⟨B,hB⟩ := (hf.image Rat.den).exists_le
      obtain ⟨x,hx,he,hn,hlt⟩ := h B
      exact hlt.not_ge (hB _ ⟨x,⟨hx,he,hn⟩,rfl⟩)
    · obtain ⟨t,ht⟩ := (hf.image fun x : ℚ => x.num.natAbs.primeFactors.card).exists_le
      obtain ⟨x,hx,he,hn,hlt⟩ := h t
      exact hlt.not_ge (ht _ ⟨x,⟨hx,he,hn⟩,rfl⟩)

end ArithmeticDerivative.UnitPreimages
