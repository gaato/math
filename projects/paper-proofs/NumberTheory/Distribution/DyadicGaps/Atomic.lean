module

public import NumberTheory.Distribution.DyadicGaps.Tight
public import NumberTheory.Distribution.DiscreteMass
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Atomic subsequential laws of the gaps

Pointwise convergence of gap frequencies in grid units suffices for
convergence in total variation in those units. Returning to the varying
spatial scale gives weak convergence, with atom locations given by the
limiting phase times positive dyadic rationals.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps

open Finset Filter Topology

theorem frequency_average (s : Finset ℕ) (k : ℕ) (v : ℝ) (f : ℝ → ℝ) :
    HasSum (fun d : ℚ => frequency s k d * f ((2:ℝ)^k/v*d)) (average s v f) := by
  let a (i : ℕ) := (gap s i:ℚ) / 2^k
  let g (d : ℚ) := f ((2:ℝ)^k/v*d)
  have he (i : ℕ) : g (a i) = f (gap s i / v) := by
    unfold g a
    push_cast
    congr 1
    rw [div_mul_div_comm, mul_comm v, mul_div_mul_left _ _ (by positivity)]
  have h : HasSum (fun d : ℚ => ∑ i ∈ starts s, if a i = d then g (a i) else 0)
      (∑ i ∈ starts s, g (a i)) :=
    hasSum_sum (fun i _ => hasSum_ite_eq' (a i) (g (a i)))
  simp_rw [he] at h
  apply (h.div_const (starts s).card).congr_fun
  intro d
  unfold frequency
  rw [div_mul_eq_mul_div]
  congr 1
  change ((↑((starts s).filter fun i => a i = d).card:ℝ) * g d) = _
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hd : a i = d
  · simp only [← he, hd]
  simp only [ite_eq_right hd]

theorem frequency_total {s : Finset ℕ} (hs : 0 < (starts s).card) (k : ℕ) :
    HasSum (frequency s k) 1 := by
  simpa only [mul_one,average,sum_const,nsmul_eq_mul,div_self (show ((starts s).card:ℝ) ≠ 0 by positivity)] using
    frequency_average s k 1 (fun _ => 1)

/-- All mass is on positive dyadics. At phase u the atoms in the
original spatial units are at u*d. -/
structure AtomicLimit (s : ℕ → Finset ℕ) (θ : ℝ) (X k : ℕ → ℕ) (u : ℝ)
    (p : ℚ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ p d
  total : HasSum p 1
  support : ∀ d, p d ≠ 0 → ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j
  pointwise : ∀ d, Tendsto (fun n => frequency (s (X n)) (k n) d) atTop (𝓝 (p d))
  variation : Tendsto (fun n => ∑' d, |frequency (s (X n)) (k n) d - p d|) atTop (𝓝 0)
  weak : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun n => average (s (X n)) ((X n:ℝ)^θ) f) atTop (𝓝 (∑' d, p d * f (u*d)))

variable {s : ℕ → Finset ℕ} {θ u : ℝ} {X k : ℕ → ℕ} {p : ℚ → ℝ}

theorem Concentrated.of_pointwise (h : Concentrated s θ) (ht : θ < 1)
    (hx : Tendsto X atTop atTop) (hk : Tendsto k atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^θ) atTop (𝓝 u))
    (hp : ∀ d, Tendsto (fun n => frequency (s (X n)) (k n) d) atTop (𝓝 (p d))) :
    AtomicLimit s θ X k u p := by
  have hn (d : ℚ) : 0 ≤ p d :=
    ge_of_tendsto (hp d) (.of_forall fun _ => (frequency_mem ..).1)
  have hd (D : Finset ℚ) := tendsto_finsetSum D (fun d _ => hp d)
  have hl : HasSum p 1 := by
    apply hasSum_of_isLUB_of_nonneg 1 hn
    constructor
    · rintro _ ⟨D,rfl⟩
      exact le_of_tendsto (hd D) (.of_forall fun _ => frequency_sum_le ..)
    intro b hb
    by_contra! e
    obtain ⟨D,hD⟩ := h.tight ht hx hk hu hr (half_pos (sub_pos.mpr e))
    have h' := ge_of_tendsto (hd D) hD
    have h'' : ∑ d ∈ D, p d ≤ b := hb (Set.mem_range_self D)
    linarith
  have he : ∀ᶠ n in atTop, HasSum (frequency (s (X n)) (k n)) 1 := by
    filter_upwards [((h.card_top ht).comp hx).eventually (eventually_ge_atTop 2)] with n hn'
    have h₂ : 2 ≤ (s (X n)).card := by
      change (2:ℝ) ≤ (s (X n)).card at hn'
      exact_mod_cast hn'
    exact frequency_total (by rw [card_starts]; omega) _
  refine ⟨hn,hl,?_,hp,DiscreteMass.variation (x := fun _ => 1) tendsto_const_nhds hn hl hp
    (he.mono fun _ H => ⟨H,fun _ => (frequency_mem ..).1⟩),?_⟩
  · intro d hd
    obtain ⟨n,h'⟩ := ((hp d).eventually (lt_mem_nhds (lt_of_le_of_ne (hn d) (Ne.symm hd)))).exists
    have H : 0 < frequency (s (X n)) (k n) d := h'
    unfold frequency at H
    have hc := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (div_ne_zero_iff.mp H.ne').1)
    obtain ⟨i,hi⟩ := card_pos.mp hc
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    exact ⟨k n,gap (s (X n)) i,Nat.sub_pos_of_lt (following_spec hi).2.1,hdi.symm⟩
  intro f hf hb
  let q (n : ℕ) (d : ℚ) := frequency (s (X n)) (k n) d
  let v (n : ℕ) := (X n:ℝ)^θ
  let g (n : ℕ) (d : ℚ) := q n d * f ((2:ℝ)^(k n)/v n*d)
  have hg (n : ℕ) : HasSum (g n) (average (s (X n)) (v n) f) := frequency_average ..
  have h₀ (n : ℕ) (d : ℚ) : 0 ≤ g n d :=
    mul_nonneg (frequency_mem ..).1 (hb _).1
  have h₁ (n : ℕ) (d : ℚ) : g n d ≤ q n d :=
    mul_le_of_le_one_right (frequency_mem ..).1 (hb _).2
  have h₂ (d : ℚ) : Tendsto (fun n => g n d) atTop (𝓝 (p d * f (u*d))) :=
    (hp d).mul ((hf.tendsto _).comp (hr.mul_const (d:ℝ)))
  exact DiscreteMass.test (x := fun _ => 1) tendsto_const_nhds hl (fun d =>
    ⟨mul_nonneg (hn d) (hb _).1,mul_le_of_le_one_right (hn d) (hb _).2⟩) hp h₂
    (he.mono fun n h => ⟨h,hg n,fun d => ⟨h₀ n d,h₁ n d⟩⟩)

/-- Every sequence approaching a positive phase has a subsequence
with an atomic law, simultaneously for all bounded continuous tests. -/
theorem Concentrated.atomic_subsequence (h : Concentrated s θ) (ht : θ < 1)
    (hx : Tendsto X atTop atTop) (hk : Tendsto k atTop atTop) (hu : 0 < u)
    (hr : Tendsto (fun n => (2:ℝ)^(k n)/(X n:ℝ)^θ) atTop (𝓝 u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p, AtomicLimit s θ (X ∘ φ) (k ∘ φ) u p := by
  have hc : IsCompact {g : ℚ → ℝ | ∀ d, g d ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨p,_,φ,hφ,hp⟩ := hc.tendsto_subseq (x := fun n => frequency (s (X n)) (k n))
    (fun _ _ => frequency_mem ..)
  exact ⟨φ,hφ,p,h.of_pointwise ht (hx.comp hφ.tendsto_atTop)
    (hk.comp hφ.tendsto_atTop) hu (hr.comp hφ.tendsto_atTop) (tendsto_pi_nhds.mp hp)⟩

end NumberTheory.Distribution.DyadicGaps
