module

public import NumberTheory.Distribution.DyadicGaps.Atomic
public import NumberTheory.Distribution.Moving.Means
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equal-weight averages of the gap laws

Each sample has weight 1/N. An empty sample contributes zero, which
has no effect on the limit since the sample sizes tend to infinity.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Filter Topology Finset Moving

theorem weighted_mean {f g : ℕ → ℝ} {x y : ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (hx : Tendsto (cesaro f) atTop (𝓝 x))
    (hy : Tendsto g atTop (𝓝 y)) :
    Tendsto (cesaro fun n => f n * g n) atTop (𝓝 (x*y)) := by
  have h : Tendsto (fun n => f n * (g n - y)) atTop (𝓝 0) := by
    have h₁ := (hy.sub_const y).abs
    rw [sub_self,abs_zero] at h₁
    apply squeeze_zero_norm' _ h₁
    exact .of_forall fun n => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf n).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf n).2
  have H := (cesaro_of_limit h).add (hx.mul_const y)
  rw [zero_add] at H
  refine H.congr fun n => ?_
  simp only [cesaro,mul_sub,sum_sub_distrib,← sum_mul,div_mul_eq_mul_div,sub_div,
    sub_add_cancel]

private theorem mean_hasSum {f : ℕ → ℚ → ℝ} {x : ℕ → ℝ} (h : ∀ n, HasSum (f n) (x n))
    (N : ℕ) : HasSum (fun d => cesaro (fun n => f n d) N) (cesaro x N) :=
  (hasSum_sum (s := range N) (fun n _ => h n)).div_const _

/-- A discrete limiting law for the average, with weak convergence
when the normalized locations vary with the real phase. -/
structure MeanLimit (s : ℕ → Finset ℕ) (θ : ℝ) (X k : ℕ → ℕ) (u : ℝ)
    (p : ℚ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ p d
  total : HasSum p 1
  support : ∀ d, p d ≠ 0 → ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j
  pointwise : ∀ d, Tendsto (cesaro fun n => frequency (s (X n)) (k n) d) atTop (𝓝 (p d))
  variation : Tendsto (fun N =>
    ∑' d, |cesaro (fun n => frequency (s (X n)) (k n) d) N - p d|) atTop (𝓝 0)
  weak : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (cesaro fun n => average (s (X n)) ((X n:ℝ)^θ) f) atTop
      (𝓝 (∑' d, p d * f (u*d)))

variable {s : ℕ → Finset ℕ} {θ u : ℝ} {X k : ℕ → ℕ}

theorem Concentrated.mean_limit (h : Concentrated s θ) (ht : θ < 1)
    (hx : Tendsto X atTop atTop) (hk : Tendsto k atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^θ) atTop (𝓝 u))
    (hrl : ∀ d, ResidueLimits (fun n => frequency (s (X n)) (k n) d)) :
    ∃ p, MeanLimit s θ X k u p := by
  let T (n : ℕ) := s (X n)
  let q (n : ℕ) (d : ℚ) := frequency (T n) (k n) d
  let Q (N : ℕ) (d : ℚ) := cesaro (fun n => q n d) N
  let x (n : ℕ) := ((starts (T n)).card:ℝ)/(starts (T n)).card
  have he : Tendsto (cesaro x) atTop (𝓝 1) := by
    apply cesaro_of_limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((h.card_top ht).comp hx).eventually (eventually_ge_atTop 2)] with n hn
    change (2:ℝ) ≤ (T n).card at hn
    have H : 2 ≤ (T n).card := by exact_mod_cast hn
    have hp : 0 < (starts (T n)).card := by rw [card_starts]; omega
    exact (div_self (Nat.cast_ne_zero.mpr hp.ne' : ((starts (T n)).card:ℝ) ≠ 0)).symm
  have hq (N : ℕ) : HasSum (Q N) (cesaro x N) := by
    apply mean_hasSum (f := q)
    intro n
    simpa only [average,sum_const,nsmul_eq_mul,mul_one] using
      frequency_average (T n) (k n) 1 (fun _ => 1)
  have h₀ (N : ℕ) (d : ℚ) : 0 ≤ Q N d :=
    div_nonneg (sum_nonneg fun _ _ => (frequency_mem ..).1) (Nat.cast_nonneg _)
  choose p hp using fun d => (hrl d).cesaro_limit
  have hn (d : ℚ) : 0 ≤ p d := ge_of_tendsto (hp d) (.of_forall fun n => h₀ n d)
  have hl : HasSum p 1 := by
    apply hasSum_of_isLUB_of_nonneg 1 hn
    constructor
    · rintro _ ⟨D,rfl⟩
      have hD := tendsto_finsetSum D (f := fun d N => Q N d) (fun d _ => hp d)
      exact le_of_tendsto_of_tendsto hD he (.of_forall fun N =>
        sum_le_hasSum D (fun d _ => h₀ N d) (hq N))
    intro b hb
    by_contra! e
    obtain ⟨D,hD⟩ := h.tight ht hx hk hu hr (half_pos (sub_pos.mpr e))
    have h₁ := cesaro_sum D (F := fun d n => q n d) (fun d _ => hp d)
    have h' := cesaro_le (cesaro_of_limit tendsto_const_nhds) h₁ hD
    have h'' : ∑ d ∈ D, p d ≤ b := hb (Set.mem_range_self D)
    linarith
  refine ⟨p,hn,hl,?_,hp,DiscreteMass.variation (q := Q) he hn hl hp
    (.of_forall fun N => ⟨hq N,h₀ N⟩),?_⟩
  · intro d hd
    by_contra H
    have hzero (n : ℕ) : q n d = 0 := by
      have h' (i : ℕ) (hi : i ∈ starts (T n)) : ¬(gap (T n) i:ℚ) / 2^(k n) = d :=
        fun he => H ⟨_,_,Nat.sub_pos_of_lt (following_spec hi).2.1,he.symm⟩
      unfold q
      rw [frequency,filter_eq_empty_iff.mpr h',card_empty,Nat.cast_zero,zero_div]
    exact hd (tendsto_nhds_unique (hp d)
      (cesaro_of_limit (tendsto_const_nhds.congr fun n => (hzero n).symm)))
  intro f hf hb
  let v (n : ℕ) := (X n:ℝ)^θ
  let g (n : ℕ) (d : ℚ) := q n d * f ((2:ℝ)^(k n)/v n*d)
  let G (N : ℕ) (d : ℚ) := cesaro (fun n => g n d) N
  have hg (d : ℚ) : Tendsto (fun N => G N d) atTop (𝓝 (p d * f (u*d))) :=
    weighted_mean (fun _ => frequency_mem ..) (hp d)
      ((hf.tendsto _).comp (hr.mul_const (d:ℝ)))
  apply DiscreteMass.test (q := Q) he hl (fun d =>
    ⟨mul_nonneg (hn d) (hb _).1,mul_le_of_le_one_right (hn d) (hb _).2⟩) hp hg
  refine .of_forall fun N => ⟨hq N,mean_hasSum (f := g) (fun n => frequency_average ..) N,?_⟩
  intro d
  exact ⟨div_nonneg (sum_nonneg fun _ _ => mul_nonneg (frequency_mem ..).1 (hb _).1)
    (Nat.cast_nonneg _),div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ => mul_le_of_le_one_right (frequency_mem ..).1 (hb _).2)
      (Nat.cast_nonneg _)⟩

end NumberTheory.Distribution.DyadicGaps
