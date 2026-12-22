module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting integers with small radical

A finite Euler product majorizes the partial sums of
1 / (rad(n) n^σ) for every positive σ.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.Radicals
open Finset Real UniqueFactorizationMonoid

variable {σ : ℝ} {p : ℕ}

/-- A prime counted in both radicals also divides the gcd. -/
theorem product_le_gcd_mul {a b x : ℕ} (hx : 0 < x) (ha : a ∣ x) (hb : b ∣ x) :
    radical a * radical b ≤ a.gcd b * radical x := by
  rw [← Nat.gcd_mul_lcm]
  apply Nat.mul_le_mul
  · exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos ha hx))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans radical_dvd_self)
        ((Nat.gcd_dvd_right ..).trans radical_dvd_self))
  · exact Nat.le_of_dvd (Nat.radical_pos x) (Nat.lcm_dvd
      (radical_dvd_radical ha hx.ne') (radical_dvd_radical hb hx.ne'))

def weight (σ : ℝ) (n : ℕ) := 1 / ((radical n : ℕ) * (n:ℝ)^σ)

theorem nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n := by
  unfold weight
  positivity

private theorem one (σ : ℝ) : weight σ 1 = 1 := by simp [weight]

private theorem mul (σ : ℝ) {m n : ℕ} (h : m.Coprime n) :
    weight σ (m*n) = weight σ m * weight σ n := by
  rw [weight,radical_mul (Nat.coprime_iff_isRelPrime.mp h),Nat.cast_mul,Nat.cast_mul,
    mul_rpow (by positivity) (by positivity),weight,weight]
  simp only [one_div,mul_inv_rev]
  ring

private def ratio (σ : ℝ) (p : ℕ) : ℝ := ((p:ℝ)^σ)⁻¹

private theorem ratio_lt (hσ : 0 < σ) (hp : 2 ≤ p) : ratio σ p < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_rpow (by exact_mod_cast hp) hσ)

private theorem local_sum (hσ : 0 < σ) (hp : p.Prime) :
    HasSum (fun k : ℕ => weight σ (p^k)) (1 + ratio σ p / p * (1 - ratio σ p)⁻¹) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,pow_zero,one,add_sub_cancel_left]
  have ht := (hasSum_geometric_of_lt_one (show 0 ≤ ratio σ p by unfold ratio; positivity)
    (ratio_lt hσ hp.two_le)).mul_left (ratio σ p / p)
  apply ht.congr_fun
  intro k
  rw [weight,radical_pow_of_prime (Nat.prime_iff.mp hp) (by omega),Nat.cast_pow,
    ← rpow_natCast_mul (by positivity),mul_comm (↑(k+1 : ℕ):ℝ),
    rpow_mul_natCast (by positivity),pow_succ]
  simp only [show normalize p = p by simp,ratio,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

private def majorant (σ : ℝ) (n : ℕ) :=
  (1 - ratio σ 2)⁻¹ * (1 / (n:ℝ)^(1+σ))

private theorem local_bound (hσ : 0 < σ) (hp : p.Prime) :
    (∑' k : ℕ, weight σ (p^k)) ≤ exp (majorant σ p) := by
  have h₂ := ratio_lt (p := 2) hσ le_rfl
  have hle : ratio σ p ≤ ratio σ 2 := by
    apply inv_anti₀ (by positivity : 0 < (↑(2:ℕ):ℝ)^σ)
    exact rpow_le_rpow (by positivity) (by exact_mod_cast hp.two_le) hσ.le
  rw [(local_sum hσ hp).tsum_eq,add_comm]
  apply le_trans _ (add_one_le_exp _)
  have hpp := hp.pos
  rw [majorant,rpow_add (by positivity),rpow_one,mul_comm ((1 - ratio σ 2)⁻¹),
    show 1 / ((p:ℝ) * (p:ℝ)^σ) = ratio σ p / p by
      simp [ratio,div_eq_mul_inv]]
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr h₂)
    (sub_le_sub_left hle 1)) (by unfold ratio; positivity)

private theorem smooth_bound (hσ : 0 < σ) (N : ℕ) :
    (∏ p ∈ N.primesBelow, ∑' k : ℕ, weight σ (p^k)) ≤ exp (∑' n, majorant σ n) := by
  have hm : Summable (majorant σ) :=
    (Real.summable_one_div_nat_rpow.mpr (show 1 < 1+σ by linarith)).mul_left _
  apply le_trans _ (exp_le_exp.mpr (hm.sum_le_tsum N.primesBelow (fun n _ => by
    have := ratio_lt (p := 2) hσ le_rfl
    have h := sub_nonneg.mpr this.le
    unfold majorant
    positivity)))
  rw [exp_sum]
  exact prod_le_prod₀ (fun p _ => tsum_nonneg fun k => nonneg _ _)
    fun p hp => local_bound hσ (Nat.mem_primesBelow.mp hp).2

theorem summable (hσ : 0 < σ) : Summable (weight σ) := by
  apply summable_of_sum_range_le (nonneg σ) (c := exp (∑' n, majorant σ n))
  intro N
  have ht := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (one σ) (mul σ) (fun hp => by
      simp only [Real.norm_of_nonneg (nonneg _ _)]
      exact (local_sum hσ hp).summable) N).2
  apply le_trans _ (smooth_bound hσ N)
  rw [← ht.tsum_eq]
  let s := (range N).erase 0
  have hs (x : {i // i ∈ s}) : x.val ∈ N.smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (mem_erase.mp x.property).1)
      (mem_range.mp (mem_erase.mp x.property).2)
  let f : {i // i ∈ s} ↪ N.smoothNumbers :=
    ⟨fun x => ⟨x.val,hs x⟩,fun _ _ e => Subtype.ext (congrArg (fun i : N.smoothNumbers => i.val) e)⟩
  apply le_trans _ (ht.summable.sum_le_tsum (s.attach.map f) (fun _ _ => nonneg _ _))
  rw [sum_map]
  change _ ≤ ∑ i ∈ s.attach, weight σ i.val
  rw [sum_attach]
  exact le_of_eq (sum_erase (range N) (f := weight σ)
    (show weight σ 0 = 0 by simp [weight,Real.zero_rpow hσ.ne'])).symm

/-- A bound uniform in both the size and the radical cutoff. -/
theorem count (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (R : ℝ), 0 ≤ R →
      (((Icc 1 X).filter fun n => (↑(radical n : ℕ):ℝ) ≤ R).card:ℝ) ≤
        C * R * (X:ℝ)^σ := by
  let C := ∑' n : ℕ, weight σ n
  have ht := summable hσ
  have hc : 1 ≤ C := by
    simpa [one] using ht.sum_le_tsum {1} (fun n _ => nonneg _ _)
  refine ⟨C,zero_lt_one.trans_le hc,fun X R hR => ?_⟩
  let S := (Icc 1 X).filter fun n => (↑(radical n : ℕ):ℝ) ≤ R
  have hle := mul_le_mul_of_nonneg_right (ht.sum_le_tsum S (fun n _ => nonneg _ _))
    (show 0 ≤ R * (X:ℝ)^σ by positivity)
  rw [mul_assoc]
  apply le_trans _ hle
  rw [sum_mul,show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
  apply sum_le_sum
  intro n hn
  obtain ⟨hm,hr⟩ := mem_filter.mp hn
  obtain ⟨hp,hx⟩ := mem_Icc.mp hm
  have hn' : 0 < n := hp
  have h := Nat.radical_pos n
  rw [weight,one_div,le_inv_mul_iff₀ (by positivity),mul_one]
  exact mul_le_mul hr (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hx) hσ.le)
    (by positivity) hR

end NumberTheory.Counting.Radicals
