module

public import ArithmeticDerivative.Distribution.Classes
public import NumberTheory.Distribution.Units

/-!
# Equidistribution modulo every positive integer

Use one fixed set of inputs coprime to B throughout the induction.
For each m dividing B, the prime average is a linear combination of
the means for divisors of m. The coefficient of the last one is
μ(m)/φ(m), strictly less than one when m exceeds one.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Distribution

open NumberTheory.Distribution
open Finset Filter Topology

variable {B m : ℕ}

theorem eligible_sum (B t n : ℕ) (hm : 0 < m) :
    eligible B m t n = ∑ d ∈ m.divisors, mu d * hits B d t n := by
  by_cases h : B.Coprime n
  · simp only [eligible,hits,and_iff_right h,sum_mu_dvd hm]
  simp [eligible,hits,h]

theorem logMean_eligible (B t N : ℕ) (hm : 0 < m) :
    logMean (eligible B m t) N = ∑ d ∈ m.divisors, mu d * logMean (hits B d t) N := by
  unfold logMean weighted
  simp only [eligible_sum B t _ hm,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sum]
  rw [sum_comm]
  simp only [sum_mul]

theorem estimate (hb : 0 < B) (hB : m ∣ B) (t : ℕ) :
    Tendsto (fun N => mean (hits B m t) N - logMean (eligible B m t) N / m.totient)
      atTop (𝓝 0) := by
  have ht : 1 ≤ (m.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hB hb)
  have hf (n : ℕ) : hits B m t n ∈ Set.Icc (0:ℝ) 1 := ⟨bit_nonneg _,bit_le _⟩
  have hg (d : ℕ) : eligible B m t d / m.totient ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (bit_nonneg _) (by positivity),
      (div_le_self (bit_nonneg _) ht).trans (bit_le _)⟩
  refine ((primeMean_hits hb hB t).transfer hf hg).congr fun N => ?_
  simp only [logMean,weighted,div_eq_mul_inv,← sum_mul,mul_right_comm _ (m.totient:ℝ)⁻¹]

private def deviation (B t m N : ℕ) := logMean (hits B m t) N - unitMass B / m

private theorem deviation_sum (B t N : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.properDivisors, mu d * deviation B t d N) =
      logMean (eligible B m t) N - m.totient * (unitMass B / m) -
        mu m * deviation B t m N := by
  rw [logMean_eligible B t N hm, ← sum_mu_div hm, ← sum_sub_distrib]
  simp only [← mul_sub,← Nat.insert_self_properDivisors hm.ne',
    sum_insert Nat.self_notMem_properDivisors,deviation]
  ring

theorem hits_mean (hb : 0 < B) (hB : m ∣ B) (t : ℕ) :
    Tendsto (mean (hits B m t)) atTop (𝓝 (unitMass B / m)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm := Nat.pos_of_dvd_of_pos hB hb
    by_cases ho : m = 1
    · subst m
      have he : hits B 1 t = fun n => bit (B.Coprime n) := by funext n; simp [hits]
      simpa [he] using unit_mean hb
    let a := unitMass B / m
    let f := fun n => hits B m t n - a
    have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
    have hl : mu m / m.totient < 1 :=
      (div_lt_one ht).mpr (mu_lt_totient (by omega))
    have hd (d : ℕ) (h : d ∈ m.properDivisors) :
        Tendsto (fun N => mu d * deviation B t d N) atTop (𝓝 0) := by
      obtain ⟨h₁,h₂⟩ := Nat.mem_properDivisors.mp h
      have he := logMean_of_mean (ih d h₂ (dvd_trans h₁ hB))
      simpa [deviation] using (tendsto_sub_nhds_zero_iff.mpr he).const_mul (mu d)
    have hs := (tendsto_finsetSum m.properDivisors hd).div_const (m.totient:ℝ)
    have he := (estimate hb hB t).add hs
    simp only [sum_const_zero,zero_div,add_zero,deviation_sum B t _ hm] at he
    have ha : a ∈ Set.Icc (0:ℝ) 1 := by
      have h₁ : unitMass B ≤ 1 := (div_le_one (by positivity : (0:ℝ) < B)).mpr
        (by exact_mod_cast Nat.totient_le B)
      have h₀ : 0 ≤ unitMass B := by unfold unitMass; positivity
      exact ⟨div_nonneg h₀ (by positivity),
        (div_le_self h₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ))).trans h₁⟩
    have hf : ∀ᶠ N in atTop, |mean f N| ≤ 1 := by
      filter_upwards [eventually_gt_atTop 0] with N hn
      have hv : mean (hits B m t) N ∈ Set.Icc (0:ℝ) 1 := mean_bit_bounds _ hn
      rw [mean_sub_const _ _ hn,abs_le]
      constructor <;> linarith [ha.1,ha.2,hv.1,hv.2]
    have hr : Tendsto (mean f) atTop (𝓝 0) := by
      apply feedback hl hf
      refine he.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hn
      rw [mean_sub_const _ _ hn, logMean_sub_const _ _ hn]
      unfold deviation a
      field_simp
      ring
    rw [← tendsto_sub_nhds_zero_iff]
    exact hr.congr' (eventually_atTop.mpr ⟨1,fun _ hn => mean_sub_const _ _ hn⟩)

theorem unitMass_pos (hb : 0 < B) : 0 < unitMass B := by
  have := Nat.totient_pos.mpr hb
  unfold unitMass; positivity

theorem shifted_ratio (hb : 0 < B) (hB : m ∣ B) (t : ℕ) :
    Tendsto (fun N : ℕ =>
      (((Ioc 0 N).filter fun n => B.Coprime n ∧ m ∣ D n + t*n).card : ℝ) /
      ((Ioc 0 N).filter fun n => B.Coprime n).card) atTop (𝓝 (1/(m:ℝ))) := by
  have hv := (unitMass_pos hb).ne'
  have ht := (hits_mean hb hB t).div (unit_mean hb) hv
  rw [div_right_comm,div_self hv] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  unfold hits shift
  rw [Pi.div_apply,mean_count,mean_count,div_div_div_cancel_right₀ (by positivity : (N:ℝ) ≠ 0)]

theorem modulus_ratio (hm : 0 < m) :
    Tendsto (fun N : ℕ =>
      (((Ioc 0 N).filter fun n => m.Coprime n ∧ m ∣ D n).card : ℝ) /
      ((Ioc 0 N).filter fun n => m.Coprime n).card) atTop (𝓝 (1/(m:ℝ))) := by
  simpa only [zero_mul,add_zero] using shifted_ratio hm (dvd_refl m) 0

end ArithmeticDerivative.Distribution
