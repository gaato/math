module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Indices for the equation t + vₚ(t) = T
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

open Finset

variable {p r s : ℕ} {T U : ℤ}

/-- The input valuation is T-r. The two divisibility tests exclude zero. -/
def Eligible (p : ℕ) (T : ℤ) (r : ℕ) : Prop :=
  (p : ℤ)^r ∣ T-r ∧ ¬(p : ℤ)^(r+1) ∣ T-r

instance (p : ℕ) (T : ℤ) (r : ℕ) : Decidable (Eligible p T r) := by
  unfold Eligible
  infer_instance

theorem eligible_iff (hp : p.Prime) :
    Eligible p T r ↔ T-r ≠ 0 ∧ padicValInt p (T-r) = r := by
  rw [Eligible,padicValInt_dvd_iff_of_ne_one hp.ne_one,
    padicValInt_dvd_iff_of_ne_one hp.ne_one]
  omega

theorem Eligible.ne (h : Eligible p T r) : T-r ≠ 0 := fun he => h.2 (he ▸ dvd_zero _)

theorem Eligible.shift (h : Eligible p T r) (he : (p : ℤ)^(r+1) ∣ U-T) : Eligible p U r := by
  have hs := dvd_add ((pow_dvd_pow _ (Nat.le_succ r)).trans he) h.1
  rw [sub_add_sub_cancel] at hs
  refine ⟨hs,fun hu => h.2 ?_⟩
  simpa using dvd_sub hu he

theorem Eligible.gap (h : Eligible p T r) (g : Eligible p T s) (hrs : r < s) :
    r + p^r ≤ s := by
  have hd := dvd_sub h.1 ((pow_dvd_pow _ hrs.le).trans g.1)
  rw [sub_sub_sub_cancel_left, ← Int.natCast_sub hrs.le,← Nat.cast_pow,Int.natCast_dvd_natCast] at hd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hrs) hd
  omega

theorem Eligible.size (h : Eligible p T r) : p^r ≤ (T-r).natAbs := by
  have hd := Int.natAbs_dvd_natAbs.mpr h.1
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr h.ne) hd

theorem twice_le_pow (hp : 1 < p) (r : ℕ) : 2*r ≤ p^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (p^r) hp
    have := Nat.lt_pow_self hp (n := r)
    omega

theorem Eligible.log_bound (hp : 1 < p) (h : Eligible p T r) :
    r ≤ Nat.log p (2*T.natAbs) := by
  have h₁ := h.size
  have h₂ := twice_le_pow hp r
  apply Nat.le_log_of_pow_le hp
  omega

/-- Only a logarithmic number of indices in the size of T need testing. -/
def levels (p : ℕ) (T : ℤ) :=
  (range (Nat.log p (2*T.natAbs)+1)).filter (Eligible p T)

theorem mem_levels (hp : 1 < p) : r ∈ levels p T ↔ Eligible p T r := by
  rw [levels,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨h.log_bound hp,h⟩⟩

end NumberTheory.ValuationEquations
