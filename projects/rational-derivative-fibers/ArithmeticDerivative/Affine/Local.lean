module

public import ArithmeticDerivative.Dynamics.Reciprocal
public import Mathlib.Data.Nat.ModEq

/-!
# The common local test for the two unit offsets
-/

@[expose] public section
namespace ArithmeticDerivative

open NumberTheory
open Finset

variable {p n x y : ℕ}

/-- No squarefree assumption is needed for a single prime divisor. -/
theorem derivative_residue (hp : p.Prime) (hd : p ∣ n) :
    D n ≡ n/p [MOD p] := by
  obtain ⟨m,rfl⟩ := hd
  rw [D_prime_mul hp,Nat.mul_div_cancel_left _ hp.pos,Nat.ModEq,Nat.add_mul_mod_self_left]

/-- An affine congruence with offset prime to every divisor of n is
equivalent to its prime tests. The tests force squarefreeness. -/
theorem affine_congruence
    (hu : ∀ p : ℕ, p.Prime → p ∣ n → ¬x ≡ y [MOD p]) :
    D n + x ≡ y [MOD n] ↔ ∀ p : ℕ, p.Prime → p ∣ n → n/p + x ≡ y [MOD p] := by
  have he (p : ℕ) (hp : p.Prime) (hd : p ∣ n) := (derivative_residue hp hd).add_right x
  constructor
  · exact fun h p hp hd => (he p hp hd).symm.trans (Nat.ModEq.of_dvd hd h)
  intro h
  have hloc (p : ℕ) (hp : p.Prime) (hd : p ∣ n) := (he p hp hd).trans (h p hp hd)
  have hc : n.Coprime (D n) := by
    refine Nat.coprime_of_dvd fun p hp hd hv => hu p hp hd ?_
    simpa using ((Nat.modEq_zero_iff_dvd.mpr hv).symm.add_right x).trans (hloc p hp hd)
  exact (squarefree_modEq ((coprime_D_iff_squarefree n).mp hc)).mpr hloc

theorem plus_one_local (n : ℕ) :
    D n ≡ 1 [MOD n] ↔ ∀ p : ℕ, p.Prime → p ∣ n → n/p ≡ 1 [MOD p] := by
  simpa using affine_congruence (x := 0) (y := 1) (n := n)
    (fun p hp _ h => hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h.symm))

theorem minus_one_local (n : ℕ) :
    n ∣ D n + 1 ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n/p + 1 := by
  simpa only [Nat.modEq_zero_iff_dvd] using affine_congruence (x := 1) (y := 0) (n := n)
    (fun p hp _ h => hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h))

end ArithmeticDerivative
