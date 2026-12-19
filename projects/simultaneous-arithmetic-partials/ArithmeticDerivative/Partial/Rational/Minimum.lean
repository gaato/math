module

public import ArithmeticDerivative.Partial.Rational.Index
public import NumberTheory.ValuationEquations.Records

/-!
# Exact thresholds for rational partial derivatives

The first positive integer target with k rational inputs is a power of p.
Allowing rational targets can lower the height, by using a reciprocal power.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

open NumberTheory.ValuationEquations
open Finset NumberTheory.RationalHeight

variable {p k : ℕ} {T : ℤ} {a : ℚ}

theorem level_pow (hp : p.Prime) (n : ℤ) : level p ((p:ℚ)^n) = n+1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [level_eq hp,padicValRat.zpow,padicValRat.self hp.one_lt,mul_one]

theorem level_nat (hp : p.Prime) (n : ℕ) : level p (n:ℚ) = (n.factorization p:ℤ)+1 := by
  rw [level_eq hp,padicValRat.of_nat,Nat.factorization_def _ hp]

theorem empty_dvd (hp : p.Prime) (h : (levels p T).card = 0) : (p:ℤ) ∣ T := by
  by_contra hd
  have hz : 0 ∈ levels p T := (mem_levels hp.one_lt).mpr (by simp [Eligible,hd])
  exact (card_pos.mpr ⟨0,hz⟩).ne' h

theorem empty_at_prime (hp : p.Prime) : levels p p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro r hr
  have he := (mem_levels hp.one_lt).mp hr
  rcases r with _|r
  · exact he.2 (by simp)
  · have h := he.pos hp.one_lt (by omega)
    have hw := (step_strict hp.one_lt).monotone (show 1 ≤ r+1 by omega)
    have hg : step p 1 = 1+p := by simp [step]
    omega

/-- Signed exponents of minimal-height witnesses for *exactly* k inputs. -/
def firstExp (p : ℕ) : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | k+2 => -(cost p (record p (k+1)) : ℤ) - 1

/-- Least exponents for a positive integer target and rational inputs. -/
def firstNat (p : ℕ) : ℕ → ℕ
  | 0 => p-1
  | k+1 => record p (k+1)-1

theorem first_card (hp : p.Prime) (k : ℕ) :
    (levels p (firstExp p k + 1)).card = k := by
  match k with
  | 0 => simp [firstExp,zero_levels hp.one_lt]
  | 1 => simpa [firstExp,record,step] using record_card hp.one_lt 1
  | k+2 =>
    have h := (record_strict hp.one_lt).id_le (k+1)
    rw [firstExp,sub_add_cancel,cost_card hp.one_lt (by change k+1 ≤ _ at h; omega),record_card hp.one_lt]

theorem first_nat_card (hp : p.Prime) (k : ℕ) :
    (levels p ((firstNat p k:ℤ) + 1)).card = k := by
  cases k with
  | zero =>
    have he : (firstNat p 0:ℤ) + 1 = p := by
      rw [firstNat]
      have := hp.pos
      omega
    rw [he,empty_at_prime hp,card_empty]
  | succ k =>
    have he : (firstNat p (k+1) : ℤ) + 1 = record p (k+1) := by
      rw [firstNat]
      have h : k+1 ≤ record p (k+1) := (record_strict hp.one_lt).id_le _
      omega
    rw [he,record_card hp.one_lt]

theorem first_le (hp : p.Prime) (h : (levels p T).card = k) :
    (firstExp p k).natAbs ≤ (T-1).natAbs := by
  match k with
  | 0 =>
    have hn : T ≠ 1 := by
      rintro rfl
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using empty_dvd hp h))
    rw [firstExp]
    omega
  | 1 => simp [firstExp]
  | k+2 =>
    rw [firstExp]
    rcases le_or_gt 0 T with ht|ht
    · have h₁ := pos_bound hp.one_lt ht h.ge
      rw [record,step] at h₁
      have h₂ : k+1 ≤ record p (k+1) := (record_strict hp.one_lt).id_le _
      have h₃ := cost_add hp.one_lt (record p (k+1))
      omega
    · have := neg_bound hp.one_lt ht h.ge
      omega

theorem first_nat_le (hp : p.Prime) {v : ℕ} (h : (levels p ((v:ℤ)+1)).card = k) :
    firstNat p k ≤ v := by
  cases k with
  | zero =>
    have hd : p ∣ v+1 := Int.natCast_dvd_natCast.mp (by simpa using empty_dvd hp h)
    have := Nat.le_of_dvd (Nat.succ_pos _) hd
    rw [firstNat]
    omega
  | succ k =>
    have := pos_bound hp.one_lt (by omega : 0 ≤ (v:ℤ)+1) h.ge
    rw [firstNat]
    omega

/-- The least possible height among all nonzero rational targets of
exact multiplicity k. -/
theorem least_height (hp : p.Prime) (k : ℕ) :
    IsLeast {H : ℕ | ∃ a : ℚ, a ≠ 0 ∧ height a = H ∧ Set.ncard {x : ℚ | dp p x = a} = k}
      (p ^ (firstExp p k).natAbs) := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨⟨(p:ℚ)^(firstExp p k),zpow_ne_zero _ hn,?_,?_⟩,?_⟩
  · rw [height_zpow,height_nat hp.pos]
  · rw [ncard hp (zpow_ne_zero _ hn),level_pow hp,first_card hp]
  rintro _ ⟨a,ha,rfl,h⟩
  rw [ncard hp ha] at h
  have hl := first_le hp h
  rw [level_eq hp,add_sub_cancel_right] at hl
  exact (Nat.pow_le_pow_right hp.pos hl).trans (val_height hp a)

/-- The least positive integer target, still allowing rational inputs. -/
theorem least_nat (hp : p.Prime) (k : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ Set.ncard {x : ℚ | dp p x = (n:ℚ)} = k}
      (p ^ firstNat p k) := by
  have hn : ((p ^ firstNat p k:ℕ):ℚ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos _).ne'
  refine ⟨⟨pow_pos hp.pos _,?_⟩,?_⟩
  · rw [ncard hp hn,Nat.cast_pow,← zpow_natCast,level_pow hp,first_nat_card hp]
  rintro n ⟨hn,h⟩
  rw [ncard hp (by exact_mod_cast hn.ne'),level_nat hp] at h
  exact Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (first_nat_le hp h))

end ArithmeticDerivative.PartialQ
