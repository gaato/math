module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import NumberTheory.ValuationEquations.Records
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp multiplicity thresholds for affine arithmetic partial differential equations

Choque's Theorem 4.5 predicts two rational solutions when both coefficients
are p-adic units. The first example gives three. The second result finds the
first natural A for which Dₚ(x) = 1 - Ax has at least k+2 rational solutions.
The rational-function bound in Theorem 4.6 fails in every degree n ≥ 2.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

/-- The arithmetic partial derivative at one prime. -/
def dp (p : ℕ) (x : ℚ) :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

/-- Coefficients indexed by the number of solutions beyond the first two. -/
def affineRecord (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => affineRecord p k + p^(p * affineRecord p k)

open NumberTheory.ValuationEquations Finset

section
variable {p r : ℕ} {a x : ℚ}

theorem dp_eq (hp : p.Prime) (x : ℚ) : dp p x = x*(padicValRat p x : ℚ)/p := by
  rw [dp,padicValRat_def,padicValInt,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

/-- Computable shifted target valuation. -/
def level (p : ℕ) (a : ℚ) : ℤ :=
  (a.num.natAbs.factorization p : ℤ) - a.den.factorization p + 1

theorem level_eq (hp : p.Prime) (a : ℚ) : level p a = padicValRat p a + 1 := by
  rw [level,padicValRat_def,padicValInt,Nat.factorization_def _ hp,Nat.factorization_def _ hp]

def recover (p : ℕ) (a : ℚ) (r : ℕ) : ℚ := a*p/((level p a - r : ℤ) : ℚ)

theorem valuation_recover (hp : p.Prime) (ha : a ≠ 0) (h : Eligible p (level p a) r) :
    padicValRat p (recover p a r) = level p a - r := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : ((level p a - r : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h.ne
  rw [recover,padicValRat.div (mul_ne_zero ha hn) hu,padicValRat.mul ha hn,
    padicValRat.self hp.one_lt,padicValRat.of_int,((eligible_iff hp).mp h).2,level_eq hp]

theorem dp_recover (hp : p.Prime) (ha : a ≠ 0) (h : Eligible p (level p a) r) :
    dp p (recover p a r) = a := by
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : ((level p a - r : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h.ne
  rw [dp_eq hp,valuation_recover hp ha h,recover,div_mul_cancel₀ _ hu,mul_div_cancel_right₀ _ hn]

theorem indexed (hp : p.Prime) (ha : a ≠ 0) :
    dp p x = a ↔ ∃ r ∈ levels p (level p a), recover p a r = x := by
  refine ⟨fun he => ?_,fun ⟨_,hr,he⟩ => he ▸ dp_recover hp ha ((mem_levels hp.one_lt).mp hr)⟩
  have : Fact p.Prime := ⟨hp⟩
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [dp_eq hp] at he
  have h₁ : x ≠ 0 := fun h => ha (by simp [← he,h])
  have h₂ : (padicValRat p x : ℚ) ≠ 0 := fun h => ha (by rw [← he,h]; simp)
  have hv : level p a - (padicValInt p (padicValRat p x) : ℤ) = padicValRat p x := by
    rw [level_eq hp,← he,padicValRat.div (mul_ne_zero h₁ h₂) hn,
      padicValRat.mul h₁ h₂,padicValRat.self hp.one_lt,padicValRat.of_int]
    omega
  refine ⟨padicValInt p (padicValRat p x),(mem_levels hp.one_lt).mpr ((eligible_iff hp).mpr ?_),?_⟩
  · rw [hv]
    exact ⟨by exact_mod_cast h₂,rfl⟩
  rw [recover,hv,← he,div_mul_cancel₀ _ hn,mul_div_cancel_right₀ _ h₂]

theorem ncard (hp : p.Prime) (ha : a ≠ 0) :
    Set.ncard {x : ℚ | dp p x = a} = (levels p (level p a)).card := by
  have he : {x : ℚ | dp p x = a} =
      ↑((levels p (level p a)).image (recover p a)) := by
    ext x
    rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_image, indexed hp ha]
  rw [he, Set.ncard_coe_finset]
  apply card_image_of_injOn
  intro r hr s hs he
  have h := valuation_recover hp ha ((mem_levels hp.one_lt).mp hr)
  rw [he,valuation_recover hp ha ((mem_levels hp.one_lt).mp hs)] at h
  omega

theorem level_pow (hp : p.Prime) (n : ℤ) : level p ((p:ℚ)^n) = n+1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [level_eq hp,padicValRat.zpow,padicValRat.self hp.one_lt,mul_one]

/-- A change of variables reduces the affine equation to a single fiber. -/
theorem affine_iff (hp : p.Prime) (A : ℕ) (x : ℚ) :
    dp p x = 1 - A*x ↔ dp p ((p : ℚ)^(p*A) * x) = (p : ℚ)^(p*A) := by
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hc := pow_ne_zero (p*A) hn
  have : Fact p.Prime := ⟨hp⟩
  suffices dp p ((p : ℚ)^(p*A) * x) = (p : ℚ)^(p*A) * (dp p x + A*x) by
    rw [this, mul_eq_left₀ hc, eq_sub_iff_add_eq]
  by_cases hx : x = 0
  · simp [hx, dp_eq hp]
  rw [dp_eq hp, dp_eq hp, padicValRat.mul hc hx, padicValRat.pow,
    padicValRat.self hp.one_lt, mul_one]
  push_cast
  field_simp
  ring

/-- Count using the index 1+pA without constructing the large target. -/
theorem affine_card (hp : p.Prime) (A : ℕ) :
    Set.ncard {x : ℚ | dp p x = 1 - A*x} = (levels p (↑(p*A : ℕ) + 1)).card := by
  let c := (p : ℚ)^(p*A)
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have he : {x : ℚ | dp p x = 1 - A*x} = (fun x => c*x) ⁻¹' {y : ℚ | dp p y = c} :=
    Set.ext (affine_iff hp A)
  have hl : level p c = ↑(p*A : ℕ) + 1 := by
    simpa only [c, zpow_natCast] using level_pow hp (↑(p*A : ℕ))
  rw [he, Set.ncard_preimage_of_injective_subset_range
    (fun _ _ h => mul_left_cancel₀ hc h) (fun y _ => ⟨y/c, mul_div_cancel₀ y hc⟩),
    ncard hp hc, hl]

theorem affineRecord_unit (hp : p.Prime) (k : ℕ) : ¬p ∣ affineRecord p k := by
  induction k with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
    have h : affineRecord p k ≠ 0 := fun e => ih (e ▸ dvd_zero p)
    rw [affineRecord, ← Nat.dvd_add_iff_left (dvd_pow_self p (mul_ne_zero hp.ne_zero h))]
    exact ih

private theorem affine_level (p k : ℕ) :
    p * affineRecord p k + 1 = record p (k+2) := by
  induction k with
  | zero => simp [record, step, affineRecord, add_comm]
  | succ k ih =>
    rw [record, step, ← ih, affineRecord, pow_succ]
    ring

/-- Every multiplicity k+2 occurs with both coefficients p-adic units. -/
theorem affine_exact (hp : p.Prime) (k : ℕ) :
    Set.ncard {x : ℚ | dp p x = 1 - affineRecord p k*x} = k+2 := by
  rw [affine_card hp, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, affine_level, record_card hp.one_lt]

/-- The first coefficient giving at least k+2 solutions already gives
exactly that many. The comparison allows all natural coefficients. -/
theorem affine_minimum (hp : p.Prime) (k : ℕ) :
    IsLeast {A : ℕ | k+2 ≤ Set.ncard {x : ℚ | dp p x = 1 - A*x}} (affineRecord p k) := by
  refine ⟨(affine_exact hp k).ge, ?_⟩
  intro A h
  rw [Set.mem_ofPred, affine_card hp] at h
  have hl := pos_bound hp.one_lt (by positivity) h
  rw [← affine_level, Nat.cast_add, Nat.cast_one, add_le_add_iff_right] at hl
  exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp hl) hp.pos

end

/-- The solution 1/4 has valuation -2 and is missed by checking only 0 and 1. -/
theorem threeSolutions : {x : ℚ | dp 2 x = 1 - 5*x} = {1/5, 2/11, 1/4} := by
  have h : Set.ncard {x : ℚ | dp 2 x = 1 - 5*x} = 3 := by
    simpa [affineRecord] using affine_exact Nat.prime_two 1
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.finite_of_ncard_pos (by omega))
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  · rw [h]
    norm_num [Set.ncard_insert_of_notMem, Set.mem_insert_iff]

/-- Both coefficients are units at the first A giving at least k+2 solutions.
This A attains exactly k+2, and minimality ranges over all natural A. -/
theorem leastCoefficient (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (∀ A : ℕ, Set.Finite {x : ℚ | dp p x = 1 - A*x}) ∧
    ¬p ∣ affineRecord p k ∧
    Set.ncard {x : ℚ | dp p x = 1 - affineRecord p k*x} = k+2 ∧
    IsLeast {A : ℕ | k+2 ≤ Set.ncard {x : ℚ | dp p x = 1 - A*x}} (affineRecord p k) := by
  refine ⟨?_, affineRecord_unit hp k, affine_exact hp k, affine_minimum hp k⟩
  intro A
  apply Set.finite_of_ncard_pos
  rw [affine_card hp]
  have h : ¬p ∣ p*A+1 := by
    rw [← Nat.dvd_add_iff_right (dvd_mul_right p A)]
    exact hp.not_dvd_one
  have hd : ¬(p : ℤ) ∣ (↑(p*A : ℕ) + 1 : ℤ) := by exact_mod_cast h
  exact card_pos.mpr ⟨0, (mem_levels hp.one_lt).mpr (by simpa [Eligible] using hd)⟩

/-- Choque's Theorem 4.6 gives a bound of two for degrees (2,1).
All three witnesses avoid the pole, independently of division at zero. -/
theorem rationalCounterexample :
    ∀ x ∈ ({1, 2, 5} : Set ℚ), 2*x + 2 ≠ 0 ∧
      dp 5 x = ((x-1)*(x-2)) / (2*x+2) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> decide +kernel

noncomputable section
open Polynomial

def rising : ℕ → ℕ[X]
  | 0 => 1
  | n+1 => rising n * (X + C (n+1))

private theorem rising_pos (n i : ℕ) (hi : i ≤ n) : 0 < (rising n).coeff i := by
  induction n generalizing i with
  | zero => simp [rising, show i = 0 by omega]
  | succ n ih =>
    rw [rising, mul_add, coeff_add, coeff_mul_C]
    cases i with
    | zero => exact Nat.add_pos_right _ (Nat.mul_pos (ih 0 (Nat.zero_le n)) (by omega))
    | succ i =>
      rw [coeff_mul_X]
      exact Nat.add_pos_left (ih i (by omega)) _

theorem rising_degree (n : ℕ) : (rising n).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (rising_pos n n le_rfl).ne')
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising]
    exact natDegree_mul_le.trans (by rw [natDegree_X_add_C]; omega)

private theorem rising_roots (n : ℕ) (x : ℚ) :
    (rising n).eval₂ (Nat.castRingHom ℚ) x = 0 ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ x = -↑i := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising, eval₂_mul, mul_eq_zero, ih, eval₂_add, eval₂_X, eval₂_C, add_eq_zero_iff_eq_neg]
    constructor
    · rintro (⟨i,hi,hl,rfl⟩ | h)
      · exact ⟨i, hi, by omega, rfl⟩
      · exact ⟨n+1, by omega, le_rfl, h⟩
    · rintro ⟨i,hi,hl,rfl⟩
      rcases Nat.eq_or_lt_of_le hl with rfl | h
      · exact Or.inr rfl
      · exact Or.inl ⟨i, hi, by omega, rfl⟩

private theorem rising_unit {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p) :
    ¬p ∣ (rising n).eval p := by
  induction n with
  | zero => simpa [rising] using hp.not_dvd_one
  | succ n ih =>
    rw [rising, eval_mul, eval_add, eval_X, eval_C, hp.dvd_mul, ← Nat.dvd_add_iff_right (dvd_refl p)]
    exact not_or.mpr ⟨ih (by omega), Nat.not_dvd_of_pos_of_lt (by omega) hn⟩

private theorem rising_large {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p + (n+2) < (rising (n+2)).eval p := by
  have h (i : ℕ) : 1 < (rising (i+1)).eval p := by
    induction i with
    | zero => simp [rising, hp.pos]
    | succ i ih =>
      rw [rising, eval_mul, eval_add, eval_X, eval_C]
      exact ih.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  rw [rising, eval_mul, eval_add, eval_X, eval_C]
  simpa using Nat.mul_lt_mul_of_pos_right (h n) (show 0 < p+(n+2) by omega)

/-- In every degree n ≥ 2 one can choose a prime and a linear denominator
with no common root with the numerator. Every coefficient is a p-adic unit.
The n distinct negative inputs and the positive input p all solve the equation. -/
theorem rationalFamily (n : ℕ) (hn : 2 ≤ n) :
    ∃ p b : ℕ, p.Prime ∧ n < p ∧ n < b ∧ ¬p ∣ b ∧
      (rising n).natDegree = n ∧
      (∀ i ≤ n, ¬p ∣ (rising n).coeff i) ∧
      (∀ x : ℚ, (rising n).eval₂ (Nat.castRingHom ℚ) x = 0 → x + b ≠ 0) ∧
      ∀ x : ℚ, (x = p ∨ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ x = -↑i) →
        x + b ≠ 0 ∧ dp p x = (rising n).eval₂ (Nat.castRingHom ℚ) x / (x + b) := by
  let m := (Finset.range (n+1)).sup (rising n).coeff
  obtain ⟨p,hp',hp⟩ := Nat.exists_infinite_primes (max n m + 1)
  have hnp : n < p := by omega
  have hlarge : p + n < (rising n).eval p := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 k]
    exact rising_large hp k
  let b := (rising n).eval p - p
  have hb : n < b := by unfold b; omega
  have he : p + b = (rising n).eval p := by unfold b; omega
  have hv (i : ℕ) (hi : i ≤ n) : -(i : ℚ) + b ≠ 0 := by
    have h : (i : ℚ) < b := by exact_mod_cast hi.trans_lt hb
    exact ne_of_gt (by rw [add_comm, ← sub_eq_add_neg]; exact sub_pos.mpr h)
  refine ⟨p,b,hp,hnp,hb,?_,rising_degree n,?_,?_,?_⟩
  · rw [Nat.dvd_add_iff_right (dvd_refl p), he]
    exact rising_unit hp n hnp
  · intro i hi
    have hl : (rising n).coeff i ≤ m :=
      Finset.le_sup (f := (rising n).coeff) (Finset.mem_range.mpr (by omega))
    exact Nat.not_dvd_of_pos_of_lt (rising_pos n i hi) (by omega)
  · intro x hx
    obtain ⟨i,_,h₂,rfl⟩ := (rising_roots n x).mp hx
    exact hv i h₂
  intro x hx
  rcases hx with rfl | ⟨i,h₁,h₂,rfl⟩
  · have h : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpb : (p : ℚ) + b ≠ 0 := by positivity
    refine ⟨hpb,?_⟩
    have e : (rising n).eval₂ (Nat.castRingHom ℚ) (↑p) = (p : ℚ) + b := by
      simp [← he]
    rw [e, div_self hpb, dp_eq hp, padicValRat.self hp.one_lt, Int.cast_one,
      mul_one, div_self h]
  · refine ⟨hv i h₂,?_⟩
    have h : ¬p ∣ i := Nat.not_dvd_of_pos_of_lt h₁ (h₂.trans_lt hnp)
    rw [(rising_roots n _).mpr ⟨i,h₁,h₂,rfl⟩, dp_eq hp, padicValRat.neg,
      padicValRat.of_nat, ← Nat.factorization_def _ hp, Nat.factorization_eq_zero_of_not_dvd h]
    simp

end

end ArithmeticDerivative.PartialQ
