module

public import NumberTheory.PrimeSeries.Majorant

/-!
# Logarithmic bound for the total mass of prime powers
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations

open Finset Filter Topology Real PrimeSeries

/-- A prime index paired with a positive exponent. -/
abbrev Index := ℕ × ℕ

def modulus (z : Index) := p z.1 ^ z.2
def mass (z : Index) := 1 / (p z.1:ℝ)
def powers (N : ℕ) :=
  (range N ×ˢ Ioc 0 N).filter fun z : Index => modulus z ≤ N

theorem mass_pos (z : Index) : 0 < mass z := one_div_pos.mpr (p_pos _)
theorem modulus_pos (z : Index) : 0 < modulus z := pow_pos (PrimeSeries.prime _).pos _

theorem mem_powers {z : Index} {N : ℕ} : z ∈ powers N ↔ 0 < z.2 ∧ modulus z ≤ N := by
  refine ⟨fun h => ⟨(mem_Ioc.mp (mem_product.mp (mem_filter.mp h).1).2).1,
    (mem_filter.mp h).2⟩,fun ⟨he,hm⟩ => ?_⟩
  have hi := Nat.add_two_le_nth_prime z.1
  change z.1+2 ≤ p z.1 at hi
  have h₁ : p z.1 ≤ modulus z := Nat.le_self_pow he.ne' _
  have h₂ : z.2 ≤ modulus z := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (PrimeSeries.prime _).two_le _)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_Ioc.mpr ⟨he,h₂.trans hm⟩⟩,hm⟩

theorem powers_mono : Monotone powers :=
  fun _ _ h _ hz => mem_powers.mpr ⟨(mem_powers.mp hz).1,(mem_powers.mp hz).2.trans h⟩

def logCost := ∑' i, 1 / ((p i:ℝ)*lp i)

theorem logCost_nonneg : 0 ≤ logCost :=
  tsum_nonneg fun _ => (one_div_pos.mpr (mul_pos (p_pos _) (lp_pos _))).le

theorem mass_bound {N : ℕ} (hN : 0 < N) :
    (∑ z ∈ powers N, mass z) ≤ log N * logCost := by
  have hn : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  have hbudget : (∑ i ∈ range N, 1 / ((p i:ℝ)*lp i)) ≤ logCost :=
    prime_majorant.sum_le_tsum _ fun _ _ => (one_div_pos.mpr (mul_pos (p_pos _) (lp_pos _))).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hbudget hn)
  rw [powers,sum_filter,sum_product,mul_sum]
  apply sum_le_sum fun i hi => ?_
  rw [← sum_filter]
  have hh : ((Ioc 0 N).filter (fun y => modulus (i,y) ≤ N)) ⊆ Ioc 0 (Nat.log (p i) N) := by
    intro j hj
    obtain ⟨hj,hv⟩ := mem_filter.mp hj
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,Nat.le_log_of_pow_le (PrimeSeries.prime i).one_lt hv⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hh (fun j _ _ => (mass_pos (i,j)).le))
  simp only [mass,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  have hp := p_pos i
  have hl := lp_pos i
  have hle := log_le_log (pow_pos hp (Nat.log (p i) N))
    (by exact_mod_cast Nat.pow_log_le_self (p i) hN.ne' : (p i:ℝ)^Nat.log (p i) N ≤ (N:ℝ))
  rw [log_pow] at hle
  field_simp
  exact hle

end NumberTheory.Correlations
