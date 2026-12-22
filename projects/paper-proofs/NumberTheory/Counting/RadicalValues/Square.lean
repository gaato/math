module

public import NumberTheory.Counting.RadicalValues.PowerFibre
public import NumberTheory.Counting.RadicalValues.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-fibre and congruence estimates for n²+1
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open Real

/-- In particular the power estimates supply the square and cube inputs
for the complementary bound at a larger radical cutoff. -/
theorem PowerControlled.controlled {f : ℕ → ℕ} (hf : PowerControlled f) : Controlled f := by
  apply controlled_of_fibres
  intro σ hσ
  obtain ⟨A,hA,h⟩ := hf 3 (σ/5) (by positivity)
  refine ⟨A,hA,fun K hK => ?_⟩
  obtain ⟨D,hd,hh⟩ := h (K^5) (by positivity)
  have he := scaled_power (K := K) (n := 5) (by decide) σ
  rw [Nat.cast_ofNat] at he
  rw [he] at hd
  have bound (k e : ℕ) (hk : k ∈ Icc 1 (K^5)) (he : e ∈ Icc 2 3) :
      (powers f (K^3) k e).card ≤ D := by
    apply le_trans _ (hh.power k hk e he)
    exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right
      (Nat.pow_le_pow_right hK (by decide))))
  refine ⟨D,hd,?_,?_,?_⟩
  · intro r hr
    exact bound r 2 (Icc_subset_Icc_right (Nat.le_pow (by decide))
      (mem_filter.mp hr).1) (by decide)
  · intro k hk
    exact bound k 3 (mem_filter.mp hk).1 (by decide)
  exact fun m hm => hh.residue m (mem_filter.mp hm).1

private theorem bounded {D L T : ℕ} (ht : 0 < T)
    (hd : ∀ n ∈ Icc 1 T, n.divisors.card ≤ D) :
    PowerBounds squarePlusOne L T (16 * 8^(L/2) * D^3) := by
  have hm : Nat.log 2 T+1 ≤ D := by
    have hh := hd (2^Nat.log 2 T) (mem_Icc.mpr
      ⟨by exact Nat.one_le_pow _ _ (by decide),Nat.pow_log_le_self 2 ht.ne'⟩)
    rwa [Nat.divisors_prime_pow Nat.prime_two,card_map,card_range] at hh
  constructor
  · intro m h
    apply (classes_bound (mem_Icc.mp h).1).trans
    rw [mul_comm]
    have hp : 1 ≤ 8^(L/2) := Nat.one_le_pow _ _ (by decide)
    exact Nat.mul_le_mul (by omega) ((hd m h).trans (Nat.le_pow (by decide)))
  intro k hk e he
  apply (power_count (mem_Icc.mp he).1 (mem_Icc.mp hk).1).trans
  rw [mul_assoc (16 * _),pow_succ D 2]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (mem_Icc.mp he).2)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (hd k hk) 2) hm)

/-- The only losses at fixed order are divisor counts and one logarithm. -/
theorem square_power_controlled : PowerControlled squarePlusOne := by
  intro L σ hσ
  obtain ⟨A,hA,ha⟩ := NumberTheory.divisor_bound (show 0 < σ/3 by positivity)
  refine ⟨16 * 8^(L/2) * A^3,by positivity,fun T ht => ?_⟩
  let D := (Icc 1 T).sup fun n => n.divisors.card
  have hd (n : ℕ) (h : n ∈ Icc 1 T) : n.divisors.card ≤ D :=
    le_sup (f := fun n => n.divisors.card) h
  refine ⟨_,?_,bounded ht hd⟩
  have hh : (D:ℝ) ≤ A*(T:ℝ)^(σ/3) := by
    obtain ⟨n,h,e⟩ := exists_mem_eq_sup (s := Icc 1 T)
      (nonempty_Icc.mpr ht) (fun n => n.divisors.card)
    obtain ⟨hn,hx⟩ := mem_Icc.mp h
    rw [show D = n.divisors.card from e]
    apply (ha n hn).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact rpow_le_rpow (by positivity) (by exact_mod_cast hx) (by positivity)
  push_cast
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 3)
    (by positivity : (0:ℝ) ≤ 16 * 8^(L/2))).trans
  rw [mul_pow,← rpow_mul_natCast (by positivity)]
  norm_num
  exact le_of_eq (by ring)

theorem square_controlled : Controlled squarePlusOne := square_power_controlled.controlled

/-- A complementary estimate when Y is small compared with X. -/
theorem small_cutoff {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 0 < Y →
      ((inputs squarePlusOne X Y).card:ℝ) ≤ C*(X:ℝ)^σ * (Y:ℝ)^((2:ℝ)/3) := by
  refine square_power_controlled.quadratic_growth_count (d := 2) (B := 2)
    (by decide) (by decide) ?_ hσ
  intro n hn
  unfold squarePlusOne
  exact ⟨by omega,by nlinarith⟩

end NumberTheory.Counting.RadicalValues
