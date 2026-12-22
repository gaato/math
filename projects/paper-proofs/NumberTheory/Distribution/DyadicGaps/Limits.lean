module

public import NumberTheory.Distribution.DyadicGaps.Scale
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of a limiting gap distribution

At two nearby phases, large fractions of the normalized gaps are
close to two disjoint finite grids. A single bounded continuous
test distinguishes the two subsequences.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset Real Filter Topology

variable {s : ℕ → Finset ℕ} {scale : ℕ → ℝ} {θ u : ℝ} {M : ℕ}

private theorem separate (hu : 0 < u) (hM : 0 < M) :
    ∃ v ∈ Set.Ioo u (4*u), ∃ w ∈ Set.Ioo u (4*u), ∃ f : ℝ → ℝ,
      Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i ∈ Icc 1 M, f (v*i) = 0) ∧ ∀ i ∈ Icc 1 M, f (w*i) = 1 := by
  let v := 2*u
  let w := v + v/(M+1:ℝ)
  have hv : 0 < v := by unfold v; positivity
  have hv' : v/(M+1:ℝ) < v :=
    div_lt_self hv (by simp [hM])
  let A := (fun i : ℕ => v*i) '' (↑(Icc 1 M) : Set ℕ)
  let B := (fun i : ℕ => w*i) '' (↑(Icc 1 M) : Set ℕ)
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,he⟩
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    have ht : 0 < (j:ℝ) := by positivity
    have h₁ : (j:ℝ) < i := by
      apply lt_of_mul_lt_mul_left _ hv.le
      unfold w at he
      linarith only [he,mul_pos (by positivity : 0 < v/(M+1:ℝ)) ht]
    have h₂ : (j:ℝ) < M+1 := (Nat.cast_le.mpr hj').trans_lt (lt_add_one _)
    have h₃ : v/(M+1:ℝ) * j < v := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left h₂ hv
    have h₄ : j+1 ≤ i := Nat.succ_le_of_lt (by exact_mod_cast h₁)
    have h₅ : (j:ℝ)+1 ≤ i := by exact_mod_cast h₄
    unfold w at he
    linarith only [he,h₃,mul_le_mul_of_nonneg_left h₅ hv.le]
  obtain ⟨f,hf,hg,h⟩ := exists_continuous_zero_one_of_isClosed
    ((finite_toSet _).image _).isClosed ((finite_toSet _).image _).isClosed hd
  refine ⟨v,⟨by unfold v; linarith,by unfold v; linarith⟩,w,⟨?_,?_⟩,
    f,f.continuous,h,fun i hi => hf ⟨i,hi,rfl⟩,fun i hi => hg ⟨i,hi,rfl⟩⟩
  · exact (show u < v by unfold v; linarith).trans (lt_add_of_pos_right _ (by positivity))
  unfold w
  unfold v at hv' ⊢
  linarith

private theorem often (ht : Crosses scale) {v : ℝ} (hv : v ∈ Set.Ioo u (4*u)) (hu : 0 < u)
    (h : ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2:ℝ)^k/scale X ∈ Set.Ioo u (4*u) →
      0 < (s X).card ∧ 3*(s X).card ≤ 4*(regular (s X) (2^k) M).card)
    {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (he : ∀ i ∈ Icc 1 M, f (v*i) = 1) :
    ∃ᶠ X : ℕ in atTop, 9/16 ≤ average (s X) (scale X) f := by
  have hg : ∀ᶠ x in 𝓝 v, ∀ i ∈ Icc 1 M, 3/4 ≤ f (x*i) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hl : Tendsto (fun x : ℝ => x*i) (𝓝 v) (𝓝 (v*i)) := tendsto_id.mul_const _
    exact (hf.continuousAt.tendsto.comp hl).eventually
      (le_mem_nhds (by rw [he i hi]; norm_num))
  have hu' := ht v (hu.trans hv.1) _ (inter_mem (isOpen_Ioo.mem_nhds hv) hg)
  refine (hu'.and_eventually h).mono ?_
  rintro X ⟨⟨k,ha,hb⟩,hh⟩
  obtain ⟨hs,hr⟩ := hh k ha
  apply on_grid hs hr hn
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Set.mem_ofPred_eq] using hb

/-- A bounded continuous test distinguishes two subsequences of
the empirical gap laws, ruling out weak convergence. -/
theorem Concentrated.no_limit_of_crosses (h : Concentrated s θ)
    (h₀ : Crosses scale) (h₁ : θ < 1) (hs : ComparableScale scale θ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ => average (s X) (scale X) f) atTop (𝓝 c) := by
  obtain ⟨u,hu,M,hM,hh⟩ := h.grids h₁ hs
  obtain ⟨v,hv,w,hw,f,hf,hr,hv',hw'⟩ := separate hu hM
  refine ⟨f,hf,hr,fun c hc => ?_⟩
  have h₂ := often h₀ hw hu hh hf (fun x => (hr x).1) hw'
  rcases lt_or_ge c (9/16) with hlt|hle
  · exact h₂ ((hc.eventually (gt_mem_nhds hlt)).mono fun _ h => not_le.mpr h)
  have h₃ := often h₀ hv hu hh (continuous_const.sub hf)
    (fun x => sub_nonneg.mpr (hr x).2) (fun i hi => by simp [hv' i hi])
  apply h₃
  filter_upwards [hc.eventually (lt_mem_nhds (show 1/2 < c by linarith))] with X hx
  change 1/2 < average (s X) (scale X) f at hx
  rw [average] at hx ⊢
  have hn : ((starts (s X)).card:ℝ) ≠ 0 := by
    intro he
    rw [he,div_zero] at hx
    norm_num at hx
  simp only [Pi.sub_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,div_self hn]
  linarith

theorem Concentrated.no_limit (h : Concentrated s θ) (h₀ : 0 < θ) (h₁ : θ < 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun X : ℕ => average (s X) ((X:ℝ)^θ) f) atTop (𝓝 c) :=
  h.no_limit_of_crosses (power_crosses h₀) h₁ (power_scale θ)

end NumberTheory.Distribution.DyadicGaps
