module

public import NumberTheory.Distribution.Mobius
public import NumberTheory.Distribution.Density

/-!
# The reference population of integers coprime to a given modulus
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset Filter Topology Real

def unitMass (B : ℕ) : ℝ := B.totient / (B:ℝ)

theorem unit_mean {B : ℕ} (hb : 0 < B) :
    Tendsto (mean (fun n => bit (B.Coprime n))) atTop (𝓝 (unitMass B)) := by
  have h := tendsto_finsetSum B.divisors (fun d hd =>
    (mean_dvd (Nat.pos_of_mem_divisors hd)).const_mul (mu d))
  rw [sum_mu_div hb 1,mul_one_div] at h
  refine h.congr fun N => ?_
  unfold mean total
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [sum_mu_dvd hb]

end NumberTheory.Distribution
