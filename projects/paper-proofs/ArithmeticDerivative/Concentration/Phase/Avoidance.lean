module

public import ArithmeticDerivative.Concentration.Phase.Layer
public import NumberTheory.Distribution.Consecutive
public import NumberTheory.Counting.Sieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairs with no small odd prime factor
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

open NumberTheory NumberTheory.Correlations NumberTheory.PrimeSeries Summatory

variable {Y R q : ℕ}

/-- The odd primes strictly below Y. -/
def small (Y : ℕ) := (primesBelow Y).erase 2
abbrev fraction := Counting.pairProduct

theorem odd_prime_period (hq : q.Prime) (h₂ : q ≠ 2) (h : q ≤ R) : q ∣ period R := by
  let i := Nat.count Nat.Prime q
  have he : p i = q := Nat.nth_count hq
  have hi : modulus (i,1) = q := by simp [modulus,he]
  have hz : (i,1) ∈ (powers R).filter (fun z => p z.1 ∉ ({2} : Finset ℕ)) := by
    refine mem_filter.mpr ⟨mem_powers.mpr ⟨one_pos,hi ▸ h⟩,?_⟩
    simpa [he] using h₂
  exact hi ▸ dvd_prod_of_mem modulus hz

theorem fraction_exact (h : Y ≤ R) :
    ∑ r ∈ range (period R), bit (avoidsPair (small Y) r) = (period R:ℝ)*fraction Y := by
  apply consecutive_avoidance _ (fun q hq => (mem_primesBelow.mp (mem_erase.mp hq).2).2)
  intro q hq
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  obtain ⟨hl,hp⟩ := mem_primesBelow.mp hm
  exact odd_prime_period hp hne (hl.le.trans h)

private theorem integer_tail (hy : 2 ≤ Y) (hR : Y ≤ R) :
    (∑ i ∈ Ico Y (R+1), 1 / ((i:ℝ)*(i-1:ℝ))) ≤ 2/(Y:ℝ) := by
  let f := fun i : ℕ => -1/((i:ℝ)-1)
  have he (i : ℕ) (hi : i ∈ Ico Y (R+1)) :
      1 / ((i:ℝ)*(i-1:ℝ)) = f (i+1) - f i := by
    have hp : (2:ℝ) ≤ i := by exact_mod_cast hy.trans (mem_Ico.mp hi).1
    have h₀ : 0 < (i:ℝ) - 1 := by linarith
    have h₁ : 0 < (i:ℝ) := by linarith
    unfold f
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
    ring
  rw [sum_congr rfl he,sum_Ico_sub f (by omega)]
  have hh : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have h₀ : 0 < (Y:ℝ) - 1 := by linarith
  have h₁ : 0 < (Y:ℝ) := by linarith
  have h₂ : f (R+1) ≤ 0 := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  apply le_trans (sub_le_sub h₂ (le_refl (f Y)))
  unfold f
  field_simp
  linarith

theorem large_marginal (hy : 2 ≤ Y) (hR : Y ≤ R) :
    (∑ z ∈ powers R with Y ≤ p z.1, mass z / modulus z) ≤ 2/(Y:ℝ) := by
  let A := (range R).filter fun i => Y ≤ p i ∧ p i ≤ R
  have hs : ((powers R).filter fun z => Y ≤ p z.1) ⊆ A ×ˢ Ioc 0 R := by
    intro z hz
    obtain ⟨hm,hp⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hm).1
    obtain ⟨hl,hr⟩ := mem_powers.mp hm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,hp,(Nat.le_self_pow hl.ne' _).trans hr⟩,hj⟩
  apply le_trans _ (integer_tail hy hR)
  calc
    _ ≤ ∑ z ∈ A ×ˢ Ioc 0 R, mass z / modulus z :=
      sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => div_nonneg (mass_pos z).le (by positivity))
    _ ≤ ∑ i ∈ A, 1/((p i:ℝ)*(p i-1:ℝ)) := by
      rw [sum_product]
      apply sum_le_sum
      intro i _
      rw [← (marginal_prime i).tsum_eq]
      refine le_trans ?_ ((marginal_prime i).summable.sum_le_tsum (Ioc 0 R)
        (fun j _ => marginal_nonneg (i,j)))
      exact le_of_eq (sum_congr rfl fun j hj => by simp [marginal,(mem_Ioc.mp hj).1])
    _ ≤ _ := by
      refine sum_le_sum_of_injOn p p_strict.injective.injOn ?_ (fun _ _ => le_rfl) ?_
      · intro q hq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        exact mem_Ico.mpr ⟨(mem_filter.mp hi).2.1,Nat.lt_succ_of_le (mem_filter.mp hi).2.2⟩
      intro i hi _
      have hi' : (2:ℝ) ≤ i := by exact_mod_cast hy.trans (mem_Ico.mp hi).1
      have hp : 0 < (i:ℝ)-1 := by linarith
      positivity

def largePart (Y R n : ℕ) :=
  ∑ z ∈ powers R with Y ≤ p z.1, mass z * bit (modulus z ∣ n)

theorem largePart_nonneg (Y R n : ℕ) : 0 ≤ largePart Y R n :=
  sum_nonneg (fun z _ => mul_nonneg (mass_pos z).le (bit_nonneg _))

theorem largePart_eq {n : ℕ} (hy : 2 < Y) (R : ℕ)
    (hn : ∀ q ∈ small Y, ¬q ∣ n) : oddPart R n = largePart Y R n := by
  have he : ((powers R).filter fun z => Y ≤ p z.1) =
      ((powers R).filter fun z => p z.1 ≠ 2).filter (fun z => Y ≤ p z.1) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨hp,hs⟩ => ⟨⟨hp,(hy.trans_le hs).ne'⟩,hs⟩, fun ⟨⟨hp,_⟩,hs⟩ => ⟨hp,hs⟩⟩
  unfold oddPart largePart
  rw [he]
  symm
  apply sum_filter_of_ne
  intro z hz hne
  obtain ⟨hz,h₂⟩ := mem_filter.mp hz
  by_contra! h
  have hh := hn (p z.1) (mem_erase.mpr ⟨h₂,mem_primesBelow.mpr ⟨h,prime z.1⟩⟩)
  have hd : ¬modulus z ∣ n :=
    fun he => hh ((dvd_pow_self _ (mem_powers.mp hz).1.ne').trans he)
  exact hne (by rw [bit_no hd,mul_zero])

private theorem sum_masses {S : Finset Index} {b : ℕ} (j : ℕ)
    (hd : ∀ z ∈ S, modulus z ∣ b) :
    (∑ r ∈ range b, ∑ z ∈ S, mass z * bit (modulus z ∣ r+j)) =
      (b:ℝ) * ∑ z ∈ S, mass z / modulus z := by
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← mul_sum,sum_divisible_period (modulus_pos z) (hd z hz) j,← mul_div_assoc,
    mul_comm (mass z),mul_div_assoc]

theorem largePart_mean (hy : 2 < Y) (hR : Y ≤ R) (j : ℕ) :
    (∑ r ∈ range (period R), largePart Y R (r+j)) ≤ (period R:ℝ) * (2/Y) := by
  have hd : ∀ z ∈ (powers R).filter (fun z => Y ≤ p z.1), modulus z ∣ period R := by
    intro z hz
    have h₂ : p z.1 ≠ 2 := (hy.trans_le (mem_filter.mp hz).2).ne'
    have hm : z ∈ (powers R).filter (fun z => p z.1 ∉ ({2} : Finset ℕ)) := by
      rw [mem_filter,mem_singleton]
      exact ⟨(mem_filter.mp hz).1,h₂⟩
    exact dvd_prod_of_mem modulus hm
  exact (sum_masses j hd).trans_le (mul_le_mul_of_nonneg_left (large_marginal hy.le hR)
    (Nat.cast_nonneg (period R)))

end ArithmeticDerivative.Collision.Ordinary.Phase
