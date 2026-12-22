module

public import NumberTheory.ResiduePatterns.Blocks
public import NumberTheory.Distribution.PrimeSums
public import NumberTheory.Distribution.Means

/-!
# Uniform bounds on separated sets of inputs
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open NumberTheory.Distribution
open Finset Filter Real
open scoped Topology

variable {S : Finset ℕ}

theorem period_pos (hS : ∀ p ∈ S, Nat.Prime p) : 0 < period S :=
  prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem small_blocks (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, M < p) ∧
      (capacity S:ℝ)/(period S:ℝ) < ε := by
  obtain ⟨S,hS,h,hb⟩ := large_prime_sum M (-2*log ε)
  refine ⟨S,hS,h,?_⟩
  have hl : ∑ p ∈ S, (-(1/(p:ℝ)) / 2) < log ε := by
    simp_rw [div_eq_mul_inv _ (2:ℝ)]
    rw [← sum_mul,sum_neg_distrib]
    linarith
  refine lt_of_le_of_lt ?_ ((Real.exp_lt_exp.mpr hl).trans_eq (Real.exp_log hε))
  rw [capacity,period,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro p hp
  have ht := (hS p hp).two_le
  have hn : (2:ℝ) ≤ p := by exact_mod_cast ht
  rw [Nat.cast_sub (Nat.le_trans (Nat.sub_le ..) (Nat.le_self_pow (by decide) _) : p-1 ≤ p^2),Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one,Nat.cast_pow]
  refine le_trans ?_ (Real.add_one_le_exp _)
  field_simp
  linarith

/-- The predicate being counted may vary with N. -/
theorem small_mean (hS : ∀ p ∈ S, Nat.Prime p) {d : ℕ} (hd : 0 < d)
    (hc : ∀ p ∈ S, d.Coprime p) {ε : ℝ} (hε : (capacity S:ℝ)/(period S:ℝ) < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → Prop,
      (∀ n, P n → ∀ m, P m → n ≡ m [MOD d] →
        ∀ p ∈ S, p ∣ n → ¬p^2 ∣ n → ¬m ≡ 1 [MOD p]) →
      mean (fun n => bit (P n)) N < ε := by
  let b := d * period S
  let δ := (capacity S:ℝ)/(period S:ℝ)
  have hb := Nat.mul_pos hd (period_pos hS)
  have hp := period_pos hS
  have ht : Tendsto (fun N : ℕ => (b:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (sub_pos.mpr hε))] with N hn ht P h
  change (b:ℝ)/N < ε - δ at ht
  have hn' : 0 < (N:ℝ) := by positivity
  rw [div_lt_iff₀ hn'] at ht
  have hf (j : ℕ) :
      |(∑ r ∈ range b, bit (P (r+b*j+1))) - b*(0:ℝ)| ≤ b*δ := by
    simp only [mul_zero,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => bit_nonneg _),add_assoc]
    refine (block_bound hS hd hc h (b*j+1)).trans_eq ?_
    unfold b δ
    rw [Nat.cast_mul]
    field_simp
  have hu := block_error (P := fun n => P (n+1)) (c := 0) hb
    (by unfold δ; positivity : 0 ≤ δ) hf N
  simp only [mul_zero,sub_zero,abs_zero,add_zero,mul_one,
    abs_of_nonneg (sum_nonneg fun _ _ => bit_nonneg _)] at hu
  rw [mean,total,show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel,div_lt_iff₀ hn']
  simp only [add_comm 1]
  change _ ≤ _ + (b:ℝ) at hu
  linarith only [hu,ht]

end NumberTheory.ResiduePatterns
