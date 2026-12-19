module

public import ArithmeticDerivative.Affine.Local
public import ArithmeticDerivative.Dynamics.Size
public import NumberTheory.Reciprocals.Giuga

/-!
# Giuga numbers, positive slopes and Lava's conjecture
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory
open Finset
variable {n : ℕ}

def Lava : Prop := ∀ n, Giuga n → D n = n + 1

theorem giuga_iff_residue : Giuga n ↔ 1 < n ∧ ¬n.Prime ∧ D n ≡ 1 [MOD n] :=
  by rw [Giuga,plus_one_local]

/-- Grau and Oller-Marcén, Proposition 5. A positive slope excludes
prime inputs, all of which solve the equation with slope zero. -/
theorem giuga_iff : Giuga n ↔ ∃ a : ℕ, 0 < a ∧ D n = a*n + 1 := by
  rw [giuga_iff_residue]
  constructor
  · rintro ⟨hn,hp,h⟩
    have h1 := D_pos hn
    obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' h1).mp h.symm
    have h2 : 0 < a := by
      by_contra! he
      rw [show a = 0 by omega,mul_zero] at ha
      exact hp ((D_eq_one_iff n).mp (by omega))
    exact ⟨a,h2,by rw [mul_comm]; omega⟩
  rintro ⟨a,ha,h⟩
  have hn : 1 < n := by
    by_contra! he
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp at h
  refine ⟨hn,fun hp => ?_,?_⟩
  · have := Nat.mul_pos ha (show 0 < n by omega)
    rw [D_prime hp] at h
    omega
  rw [h,Nat.ModEq,Nat.mul_add_mod_self_right]

theorem squarefree_large_slope (hs : Squarefree n) (h : 2*n ≤ D n) :
    59 ≤ n.primeFactors.card ∧ 8 * 10^112 < n := by
  have hs' : 2 ≤ S n.primeFactors := by
    have hp : 0 < (n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
    apply le_of_mul_le_mul_left _ hp
    rw [← L_squarefree hs,← cast_D,mul_comm]
    exact_mod_cast h
  have hc : 59 ≤ n.primeFactors.card := by
    by_contra! he
    exact ((primeSet_factors n).sum_lt_two (by omega)).not_ge hs'
  have hn := (primeSet_factors n).prod_gt hc
  exact ⟨hc,by rwa [Nat.prod_primeFactors_of_squarefree hs] at hn⟩

theorem Giuga.lava_bound (h : Giuga n) (he : D n ≠ n + 1) :
    59 ≤ n.primeFactors.card ∧ 8 * 10^112 < n := by
  apply h.large
  intro hs
  apply he
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast h.squarefree.ne_zero
  apply Nat.cast_injective (R := ℚ)
  rw [cast_D,L_squarefree h.squarefree,hs,Nat.cast_add,Nat.cast_one]
  field_simp

end ArithmeticDerivative
