module

public import ArithmeticDerivative.Distribution.Moduli

/-!
# Residue classes and the prime-power question

The congruence D(n) ≡ r n avoids division in a finite ring. On units this
is the residue of the logarithmic derivative.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Distribution

open NumberTheory.Distribution
open Finset Filter Topology

variable {p k m B : ℕ}

theorem shift_mod (hm : 0 < m) (r n : ℕ) :
    m ∣ D n + (m - r%m)*n ↔ D n ≡ r*n [MOD m] := by
  let t := m - r%m
  have he : r + t ≡ 0 [MOD m] := by
    have hr : r ≡ r%m [MOD m] := by simp [Nat.ModEq]
    apply (hr.add_right t).trans
    rw [Nat.add_sub_of_le (Nat.mod_lt r hm).le,Nat.modEq_zero_iff_dvd]
  have hv : r*n + t*n ≡ 0 [MOD m] := by simpa [add_mul] using he.mul_right n
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' (t*n) (h.trans hv.symm),
    fun h => (h.add_right (t*n)).trans hv⟩

theorem residue_ratio (hb : 0 < B) (hB : m ∣ B) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      (((Ioc 0 N).filter fun n => B.Coprime n ∧ D n ≡ r*n [MOD m]).card : ℝ) /
      ((Ioc 0 N).filter fun n => B.Coprime n).card) atTop (𝓝 (1/(m:ℝ))) := by
  simpa only [shift_mod (Nat.pos_of_dvd_of_pos hB hb)] using shifted_ratio hb hB (m-r%m)

/-- The valuation distribution on inputs prime to p. -/
theorem valuation_ratio (hp : p.Prime) (hk : 0 < k) :
    Tendsto (fun N : ℕ =>
      (((Ioc 0 N).filter fun n => ¬p ∣ n ∧ p^k ∣ D n).card : ℝ) /
      ((Ioc 0 N).filter fun n => ¬p ∣ n).card) atTop (𝓝 (1/(p:ℝ)^k)) := by
  simpa only [Nat.coprime_pow_left_iff hk,hp.coprime_iff_not_dvd,Nat.cast_pow] using
    modulus_ratio (pow_pos hp.pos k)

theorem unit_density (hp : p.Prime) (k t : ℕ) :
    Density (fun n => ¬p ∣ n ∧ p^k ∣ D n + t*n) ((1-1/(p:ℝ))/(p:ℝ)^k) := by
  have h := density_of_mean (hits_mean (pow_pos hp.pos (k+1))
    (pow_dvd_pow p (Nat.le_succ k)) t)
  have hm : unitMass (p^(k+1)) = 1-1/(p:ℝ) := by
    rw [unitMass,Nat.totient_prime_pow hp (Nat.succ_pos _),Nat.succ_sub_one,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,pow_succ]
    have := hp.pos
    field_simp
  simpa only [hm, Nat.coprime_pow_left_iff (Nat.succ_pos k), hp.coprime_iff_not_dvd,
    Nat.cast_pow,shift] using h

end ArithmeticDerivative.Distribution
