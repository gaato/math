module

public import NumberTheory.Distribution.Means

/-!
# Density from means over positive integers

These counting lemmas do not require a distribution law for a particular function.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset Filter Topology Real

variable {p : ℕ}

theorem sum_multiples (hp : 0 < p) (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N with p ∣ n, f n) =
      ∑ i ∈ Ioc 0 ⌊(N:ℝ)/p⌋₊, f (i*p) := by
  have he (i : ℕ) : i ≤ ⌊(N:ℝ)/p⌋₊ ↔ i*p ≤ N := by
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
    norm_cast
  refine sum_bij' (fun n _ => n/p) (fun i _ => i*p) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn,hN⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp,
      (he _).mpr ((Nat.div_mul_le_self _ _).trans hN)⟩
  · intro i hi
    obtain ⟨hi,hN⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hi hp,(he i).mp hN⟩,dvd_mul_left _ _⟩
  · exact fun _ hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel _ hp
  · intro n hn; rw [Nat.div_mul_cancel (mem_filter.mp hn).2]

theorem mean_count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    mean (fun n => bit (P n)) N = (((Ioc 0 N).filter P).card : ℝ) / N := by
  have he (i : ℕ) : bit (P i) = if P i then 1 else 0 := by by_cases h : P i <;> simp [h]
  rw [mean,total,sum_congr rfl (fun i _ => he i),← sum_filter]
  simp

theorem mean_dvd (hp : 0 < p) :
    Tendsto (mean (fun n => bit (p ∣ n))) atTop (𝓝 (1/(p:ℝ))) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)/p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  refine Tendsto.congr' ?_ ((tendsto_nat_floor_div_atTop.comp ht).div_const (p:ℝ))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have he := sum_multiples hp N (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_one] at he
  rw [mean_count,he,Function.comp_apply]
  field_simp

theorem mean_bit_bounds (P : ℕ → Prop) {N : ℕ} (h : 0 < N) :
    mean (fun n => bit (P n)) N ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity),?_⟩
  rw [mean,total,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
  simpa using sum_le_sum (s := Ioc 0 N) (fun i _ => bit_le (P i))

/-- Switch between positive integers through N and indices starting at zero. -/
theorem density_iff_mean {P : ℕ → Prop} {a : ℝ} :
    Density P a ↔ Tendsto (mean (fun n => bit (P n))) atTop (𝓝 a) := by
  have ht : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have he : Tendsto (fun N => freq P N - mean (fun n => bit (P n)) N) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards with N
    rw [Real.norm_eq_abs,freq,mean,total,← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ N)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have eq : bit (P 0) + (∑ n ∈ Ioc 0 N, bit (P n)) =
        (∑ n ∈ range N, bit (P n)) + bit (P N) := by
      rw [add_sum_Ioc_eq_sum_Icc (f := fun n => bit (P n)) (Nat.zero_le N),
        ← sum_range_succ (fun n => bit (P n)),range_add_one]
      congr 1
      ext; simp; omega
    rw [abs_le]
    constructor <;> linarith [bit_nonneg (P 0),bit_nonneg (P N),bit_le (P 0),bit_le (P N)]
  constructor
  · intro h
    simpa using (show Tendsto (freq P) atTop (𝓝 a) from h).sub he
  intro h
  simpa [Density] using he.add h

theorem density_of_mean {P : ℕ → Prop} {a : ℝ}
    (h : Tendsto (mean (fun n => bit (P n))) atTop (𝓝 a)) : Density P a :=
  density_iff_mean.mpr h

theorem Density.positive_congr {P Q : ℕ → Prop} {a : ℝ} (h : Density P a)
    (he : ∀ n, 0 < n → (P n ↔ Q n)) : Density Q a := by
  apply density_of_mean
  refine (density_iff_mean.mp h).congr fun N => ?_
  rw [mean,mean,total,total]
  congr 1
  exact sum_congr rfl fun i hi => by rw [he i (mem_Ioc.mp hi).1]

variable {P Q : ℕ → Prop} {a b : ℝ}

theorem mean_mono {N : ℕ} (h : ∀ n ∈ Ioc 0 N, P n → Q n) :
    mean (fun n => bit (P n)) N ≤ mean (fun n => bit (Q n)) N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum fun n hn => ?_
  by_cases hp : P n
  · rw [bit_yes hp,bit_yes (h n hn hp)]
  rw [bit_no hp]
  exact bit_nonneg _

theorem Density.mono (hp : Density P a) (hq : Density Q b) (h : ∀ n, P n → Q n) : a ≤ b :=
  le_of_tendsto_of_tendsto' (density_iff_mean.mp hp) (density_iff_mean.mp hq)
    fun _ => mean_mono fun n _ => h n

theorem Density.bounds {P : ℕ → Prop} {a : ℝ} (h : Density P a) : a ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (density_iff_mean.mp h)
    ((eventually_gt_atTop 0).mono fun _ hn => mean_bit_bounds P hn)

theorem union_bit {P : ℕ → Prop} (S : Finset ℕ) :
    bit (∃ p ∈ S, P p) ≤ ∑ p ∈ S, bit (P p) := by
  by_cases h : ∃ p ∈ S, P p
  · rw [bit_yes h]
    obtain ⟨p,hp,ha⟩ := h
    exact (bit_yes ha).ge.trans (single_le_sum (f := fun p => bit (P p))
      (fun _ _ => bit_nonneg _) hp)
  rw [bit_no h]
  exact sum_nonneg fun _ _ => bit_nonneg _

theorem mean_multiples_le {p : ℕ} (hp : 0 < p) {N : ℕ} (hn : 0 < N) :
    mean (fun n => bit (p ∣ n)) N ≤ 1/(p:ℝ) := by
  have he := sum_multiples hp N (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_one] at he
  rw [mean_count,he]
  refine (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity : (0:ℝ) ≤ N)).trans ?_
  exact le_of_eq (by field_simp)

end NumberTheory.Distribution
