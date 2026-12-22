module

public import ArithmeticDerivative.Partial.Rational.Search
public import NumberTheory.ValuationEquations.Levels

/-!
# Indices for a single rational partial derivative

For a nonzero right-hand side a, put T = 1 + vₚ(a).
Each input x supplies the index r = vₚ(vₚ(x)), with vₚ(x) = T-r.
The inverse rule works for both signs of T and of the input valuation.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory.ValuationEquations
open Finset

variable {p r : ℕ} {a x : ℚ}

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

/-- Direct inverse search. For zero the kernel is dense and we return
no list. For all other targets this equals the generic finite search. -/
def inverse (p : ℕ) (a : ℚ) : Finset ℚ :=
  if a = 0 then ∅ else (levels p (level p a)).image (recover p a)

theorem inverse_eq (hp : p.Prime) (a : ℚ) : inverse p a = solutions p a := by
  by_cases h : a = 0
  · simp [h,inverse,solutions,NumberTheory.RationalHeight.search]
  ext
  rw [inverse,ite_eq_right h,mem_image,mem_solutions hp h,indexed hp h]

theorem solutions_card (hp : p.Prime) (ha : a ≠ 0) :
    (solutions p a).card = (levels p (level p a)).card := by
  rw [← inverse_eq hp,inverse,ite_eq_right ha]
  apply card_image_of_injOn
  intro r hr s hs he
  have h := valuation_recover hp ha ((mem_levels hp.one_lt).mp hr)
  rw [he,valuation_recover hp ha ((mem_levels hp.one_lt).mp hs)] at h
  omega

theorem ncard (hp : p.Prime) (ha : a ≠ 0) :
    Set.ncard {x : ℚ | dp p x = a} = (levels p (level p a)).card := by
  have he : {x : ℚ | dp p x = a} = ↑(solutions p a) := by
    ext
    exact (mem_solutions hp ha).symm
  rw [he,Set.ncard_coe_finset,solutions_card hp ha]

end ArithmeticDerivative.PartialQ
