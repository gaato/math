module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import NumberTheory.ValuationEquations.Records
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp multiplicity thresholds for affine arithmetic partial differential equations

Choque's Theorem 4.5 predicts two rational solutions when both coefficients
are p-adic units. The first example gives three. The second result finds the
first natural A for which Dₚ(x) = 1 - Ax has at least k+2 rational solutions.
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

end ArithmeticDerivative.PartialQ
