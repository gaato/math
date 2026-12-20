module

public import ArithmeticDerivative.Concentration.Law

/-!
# Reflection symmetry for slope differences
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns
open NumberTheory.Correlations
open NumberTheory.Distribution
open Finset Filter Summatory
open scoped Topology

variable {h N K : ℕ}

noncomputable def gapSlope (h n : ℕ) : ℝ := (L (n+h):ℝ) - (L n:ℝ)

theorem gap_approx (hh : 0 < h) : Approx (gapSlope h) (-1) := by
  unfold gapSlope
  simpa [gapSlope,sub_eq_add_neg] using
    (approx_shift one_pos hh).add (approx_slope.mul (-1))

theorem trunc_reflect {m n : ℕ} (hd : outside ∅ K ∣ m+n) : trunc K m = trunc K n := by
  apply sum_congr rfl
  intro z hz
  have hv : modulus z ∣ m+n := dvd_trans
    (show modulus z ∣ outside ∅ K from dvd_prod_of_mem modulus (mem_filter.mpr ⟨hz,by simp⟩)) hd
  have he : modulus z ∣ m ↔ modulus z ∣ n :=
    ⟨fun h => (Nat.dvd_add_iff_right h).mpr hv,fun h => (Nat.dvd_add_iff_left h).mpr hv⟩
  rw [he]

theorem reverse_Ioc (N : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Ioc 0 N, g (N+1-i) = ∑ i ∈ Ioc 0 N, g i := by
  have hm (i) (hi : i ∈ Ioc 0 N) : N+1-i ∈ Ioc 0 N := by
    rw [mem_Ioc] at *
    omega
  have he (i) (hi : i ∈ Ioc 0 N) : N+1-(N+1-i) = i := by rw [mem_Ioc] at hi; omega
  exact sum_bij' (fun i _ => N+1-i) (fun i _ => N+1-i) hm hm he he (fun _ _ => rfl)

/-- For arbitrarily long intervals choose the reflection to be
compatible with all the prime-power tests up to a fixed cutoff. -/
theorem pair_reflection (h : ℕ) {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    ∃ N ≥ M, ∑ n ∈ Ioc 0 N, (|(L (n+h):ℝ) - L (N+1-n)| + |(L n:ℝ) - L (N+1-n+h)|) ≤ N*ε := by
  have ht : 0 < ε/4 := by positivity
  obtain ⟨K,ha,hb⟩ := ((tail_total ht).and (tail_linear one_pos h ht)).exists
  simp only [one_mul] at hb
  let d := outside ∅ K
  have hd : 0 < d := outside_pos ..
  let N := d*(M+1+h) - (1+h)
  have hl := Nat.le_mul_of_pos_left (M+1+h) hd
  have hs : d ∣ N+1+h := by
    rw [show N+1+h = d*(M+1+h) by unfold N; omega]
    exact dvd_mul_right ..
  refine ⟨N,by unfold N; omega,?_⟩
  let u (n : ℕ) := |(L (n+h):ℝ) - trunc K (n+h)| + |(L n:ℝ) - trunc K n|
  have hu (n) (hn : n ∈ Ioc 0 N) :
      (|(L (n+h):ℝ) - L (N+1-n)| + |(L n:ℝ) - L (N+1-n+h)|) ≤ u n + u (N+1-n) := by
    have := (mem_Ioc.mp hn).2
    have h₁ := trunc_reflect (K := K) (m := n+h) (n := N+1-n) (by convert hs using 1; omega)
    have h₂ := trunc_reflect (K := K) (m := n) (n := N+1-n+h) (by convert hs using 1; omega)
    unfold u
    rw [h₁,h₂]
    generalize (L (n+h):ℝ) = a
    generalize (L n:ℝ) = b
    generalize (L (N+1-n+h):ℝ) = c
    generalize (L (N+1-n):ℝ) = e
    generalize trunc K (N+1-n) = v
    generalize trunc K (N+1-n+h) = w
    linarith only [abs_sub_le a v e,abs_sub_le b w c,abs_sub_comm v e,abs_sub_comm w c]
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,reverse_Ioc N u]
  unfold u
  rw [sum_add_distrib]
  linarith only [ha N,hb N]

theorem reflection_error (h : ℕ) {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    ∃ N ≥ M, ∑ n ∈ Ioc 0 N, |gapSlope h n - -gapSlope h (N+1-n)| ≤ N*ε := by
  obtain ⟨N,hn,hi⟩ := pair_reflection h he M
  refine ⟨N,hn,le_trans (sum_le_sum fun n _ => ?_) hi⟩
  unfold gapSlope
  rw [show (L (n+h):ℝ) - L n - -((L (N+1-n+h):ℝ)-L (N+1-n)) =
    ((L (n+h):ℝ) - L (N+1-n)) - ((L n:ℝ) - L (N+1-n+h)) by ring]
  exact abs_sub ..

theorem reflected_limit {f g : ℕ → ℝ} {x y : ℝ} (hf : HasLaw f) (hd : Diffuse f)
    (hg : Tendsto (fun N => empirical g N x) atTop (𝓝 y))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
      ∃ N ≥ M, ∑ n ∈ Ioc 0 N, |f n - g (N+1-n)| ≤ N*ε) :
    cdf f x = y := by
  by_contra hne
  have hpos := dist_pos.mpr hne
  let ε := dist (cdf f x) y / 4
  have he : 0 < ε := div_pos hpos (by norm_num)
  obtain ⟨η,hη,hmean⟩ := hd ε he
  have hu := Metric.tendsto_nhds.mp (hf.uniform.tendsto_at x) ε he
  have hv := Metric.tendsto_nhds.mp hg ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (hmean.and (hu.and hv)))
  obtain ⟨N,hN,ht⟩ := herr _ (mul_pos he hη) M
  obtain ⟨hn,hs,hx,hy⟩ := hM N hN
  let w (n : ℕ) := g (N+1-n)
  have h₁ := empirical_bound (f := f) (t := w) (x := x) (y := x) (η := η)
    (fun n h => by simpa using h) (by simpa) N
  have h₂ : (∑ n ∈ Ioc 0 N, |f n - w n|) / η / N ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N),div_le_iff₀ hη]
    exact ht.trans_eq (by ring)
  have h₃ : empirical w N x = empirical g N x := by
    exact congrArg (· / (N:ℝ)) (reverse_Ioc N (fun n => bit (g n ≤ x)))
  rw [← h₃] at hy
  have h₄ : dist (cdf f x) y = 4*ε := by unfold ε; ring
  simp only [Real.dist_eq] at hx hy h₄
  linarith only [hx,hy,h₁,h₂,h₄,hs x,abs_sub_le (cdf f x) (empirical f N x) y,
    abs_sub_le (empirical f N x) (empirical w N x) y,
    abs_sub_comm (cdf f x) (empirical f N x)]

theorem gap_symmetry (hh : 0 < h) (x : ℝ) :
    cdf (gapSlope h) x = 1 - cdf (gapSlope h) (-x) := by
  let f := gapSlope h
  have hf : HasLaw f := differences hh
  have hd : Diffuse f := (gap_approx hh).diffuse (by decide)
  exact reflected_limit hf hd (hf.neg_limit hd x) (fun _ he => reflection_error h he)

end ArithmeticDerivative.Concentration
