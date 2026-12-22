module

public import NumberTheory.Distribution.Means
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# From prime multiples to ordinary means

For fixed d we average f(dq) over primes q with weight log q.
A limit uniform in d determines the ordinary mean of f up to the
logarithmic mean of the limiting function. Each distinct prime divisor
contributes just once, so a one-sided estimate is elementary. Applying
it to the complementary function supplies the other direction.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution

open Finset Filter Topology Real

def primeSum (f : ℕ → ℝ) (d : ℕ) (x : ℝ) :=
  ∑ q ∈ Ioc 0 ⌊x⌋₊ with q.Prime, log q * f (d*q)

def PrimeMean (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ∀ d, |primeSum f d x / x - g d| < ε

theorem prime_log_bound {N n : ℕ} (hn : n ∈ Ioc 0 N) :
    (∑ q ∈ n.primeFactors, log q) ≤ H N := by
  obtain ⟨hn,hN⟩ := mem_Ioc.mp hn
  have hp : 0 < ∏ q ∈ n.primeFactors, q :=
    prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hl := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  rw [← log_prod (f := fun q : ℕ => (q:ℝ)) (fun q h => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero),← Nat.cast_prod]
  exact (log_le_log (by positivity) (by exact_mod_cast hl.trans hN : (↑_ : ℝ) ≤ N)).trans (H_log N)

private theorem double_count (f : ℕ → ℝ) (N : ℕ) :
    (∑ d ∈ Ioc 0 N, primeSum f d (N / (d:ℝ))) =
      ∑ n ∈ Ioc 0 N, ∑ q ∈ n.primeFactors, log q * f n := by
  unfold primeSum
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun i _ => ⟨i.1*i.2,i.2⟩) (fun j _ => ⟨j.1/j.2,j.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,q⟩ h
    simp only [mem_sigma,mem_filter] at h ⊢
    obtain ⟨hd,hq,hp⟩ := h
    have hd' : 0 < d := (mem_Ioc.mp hd).1
    have hq' := (Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)/d)).mp (mem_Ioc.mp hq).2
    have hm : 0 < d*q := Nat.mul_pos hd' hp.pos
    have hl := (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp hq'
    refine ⟨mem_Ioc.mpr ⟨hm,?_⟩,Nat.mem_primeFactors.mpr
      ⟨hp,dvd_mul_left _ _,hm.ne'⟩⟩
    simpa only [mul_comm] using (show q*d ≤ N by exact_mod_cast hl)
  · rintro ⟨n,q⟩ h
    simp only [mem_sigma] at h ⊢
    obtain ⟨hn,hq⟩ := h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨hn,hN⟩ := mem_Ioc.mp hn
    have hd' := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    refine ⟨mem_Ioc.mpr ⟨hd',(Nat.div_le_self n q).trans hN⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,?_⟩,hp⟩⟩
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity)]
    exact_mod_cast (show q*(n/q) ≤ N by rwa [Nat.mul_div_cancel' hd])
  · rintro ⟨d,q⟩ h
    have hq := (mem_filter.mp (mem_sigma.mp h).2).2.pos
    simp only [Nat.mul_div_cancel _ hq]
  · rintro ⟨n,q⟩ h
    have hd := Nat.dvd_of_mem_primeFactors (mem_sigma.mp h).2
    simp only [Nat.div_mul_cancel hd]
  · intro i _; rfl

theorem primeSum_bound {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ d ∈ Ioc 0 N, primeSum f d (N / (d:ℝ))) ≤ H N * total f N := by
  rw [double_count,total,mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (prime_log_bound hn) (hf n)

variable {f g : ℕ → ℝ}

theorem PrimeMean.complement (h : PrimeMean f g) :
    PrimeMean (fun n => 1 - f n) (fun d => 1 - g d) := by
  intro ε hε
  have ho : Tendsto (fun x => (∑ q ∈ Ioc 0 ⌊x⌋₊ with q.Prime, log q) / x) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop
  filter_upwards [h _ (half_pos hε), (Metric.tendsto_nhds.mp ho _ (half_pos hε))] with x hx ht d
  specialize hx d
  rw [Real.dist_eq] at ht
  simp only [primeSum,mul_sub,mul_one,sum_sub_distrib,sub_div] at hx ⊢
  rw [abs_lt] at ht hx ⊢
  constructor <;> linarith

theorem PrimeMean.lower_bound (h : PrimeMean f g) (hf : ∀ n, 0 ≤ f n) (hg : ∀ d, g d ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, ∀ d ∈ Ioc 0 N,
      (g d - ε) * (N / (d:ℝ)) - C ≤ primeSum f d (N / (d:ℝ)) := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp ((h _ hε).and (eventually_ge_atTop 0))
  refine ⟨C,?_⟩
  intro N d hd
  obtain ⟨hd,hN⟩ := mem_Ioc.mp hd
  have hn : 0 < N := hd.trans_le hN
  have hp : 0 < (N:ℝ)/d := by positivity
  by_cases hx : C ≤ (N:ℝ)/d
  · have ht := (abs_lt.mp ((hC _ hx).1 d)).1
    have h₀ := (hC C le_rfl).2
    have hh : g d - ε < primeSum f d (N / (d:ℝ)) / (N / (d:ℝ)) := by linarith
    exact (sub_le_self _ h₀).trans ((lt_div_iff₀ hp).mp hh).le
  have hl := mul_le_of_le_one_left hp.le ((sub_le_self _ hε.le).trans (hg d))
  apply le_trans (sub_nonpos.mpr (hl.trans (le_of_not_ge hx)))
  exact sum_nonneg fun q hq => mul_nonneg
    (log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.one_le)) (hf _)

private theorem lower (h : PrimeMean f g) (hf : ∀ n, 0 ≤ f n) (hg : ∀ d, g d ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, -ε < mean f N - logMean g N := by
  obtain ⟨C,hC⟩ := h.lower_bound hf hg (half_pos hε)
  have ht : Tendsto (fun N => C / H N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop H_top
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop 0] with N hh hn
  have hb := (sum_le_sum (hC N)).trans (primeSum_bound hf N)
  have eq (d : ℕ) : (g d - ε/2) * (N / (d:ℝ)) = (N:ℝ) * (g d / d - ε/2 * (d:ℝ)⁻¹) := by
    simp only [div_eq_mul_inv]; ring
  simp only [eq,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,
    ← mul_sum] at hb
  change (N:ℝ) * (weighted g N - ε/2*H N) - N*C ≤ H N * total f N at hb
  have hs : logMean g N - ε/2 - C / H N ≤ mean f N := by
    have hp := H_pos hn
    rw [mean,logMean]
    field_simp
    linarith
  linarith

theorem PrimeMean.transfer (h : PrimeMean f g)
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (hg : ∀ d, g d ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun N => mean f N - logMean g N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [lower h (fun n => (hf n).1) (fun d => (hg d).2) hε,
    lower h.complement (fun n => sub_nonneg.mpr (hf n).2)
      (fun d => sub_le_self _ (hg d).1) hε, eventually_gt_atTop 0] with N lo hi hn
  have hm : mean (fun n => 1 - f n) N = 1 - mean f N := by
    simpa only [mean,total,sum_sub_distrib,sub_div,sub_left_inj] using mean_const 1 hn
  have hl : logMean (fun d => 1 - g d) N = 1 - logMean g N := by
    simpa only [logMean,weighted,sub_div,sum_sub_distrib,sub_left_inj] using logMean_const 1 hn
  rw [hm,hl] at hi
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨lo,by linarith⟩

open Finset Filter Topology Real

/-- The assertion is simultaneous for every predicate, so the predicates
and coefficients in the application can depend on the cutoff N. -/
theorem uniform_mean {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℕ → Prop) (a b : ℝ),
      (∀ d ∈ Ioc 0 N, primeSum (fun n => bit (P n)) d (N / (d:ℝ)) ≤ a * (N / (d:ℝ)) + b) →
      mean (fun n => bit (P n)) N ≤ ε + a + b / H N := by
  have ho : PrimeMean (fun _ => 1) (fun _ => 1) := by
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp Chebyshev.tendsto_theta_div_atTop _ hδ]
      with x h d
    simpa [primeSum,Chebyshev.theta,Real.dist_eq] using h
  obtain ⟨C,hC⟩ := ho.lower_bound (fun _ => zero_le_one) (fun _ => le_rfl) (half_pos hε)
  have ht : Tendsto (fun N => C/H N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop H_top
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop 0] with N hh hn P a b h
  let f := fun n => bit (P n)
  have he (d : ℕ) (hd : d ∈ Ioc 0 N) :
      ((1-ε/2-a)*N)*(d:ℝ)⁻¹ - (C+b) ≤ primeSum (fun n => 1-f n) d (N / (d:ℝ)) := by
    have eq : primeSum (fun n => 1-f n) d (N / (d:ℝ)) =
        primeSum (fun _ => 1) d (N / (d:ℝ)) - primeSum f d (N / (d:ℝ)) := by
      simp [primeSum,mul_sub,sum_sub_distrib]
    rw [eq]
    refine le_trans ?_ (sub_le_sub (hC N d hd) (h d hd))
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)
  have hb := (sum_le_sum he).trans (primeSum_bound
    (f := fun n => 1-f n) (fun n => sub_nonneg.mpr (bit_le _)) N)
  simp only [sum_sub_distrib,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul,total,mul_one] at hb
  change (1-ε/2-a)*N*H N - N*(C+b) ≤ H N * (N-total f N) at hb
  have hs : mean f N ≤ ε/2 + a + b/H N + C/H N := by
    have hp := H_pos hn
    rw [mean]
    field_simp
    linarith
  exact hs.trans (by linarith)

end NumberTheory.Distribution
