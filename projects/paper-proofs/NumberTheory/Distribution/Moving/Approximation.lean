module

public import NumberTheory.Distribution.Moving.Tests
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving sets approximated by periodic cutoffs

An upper threshold depending on the residue of the argument can be
combined with any fixed shift. Changing o(s) entries, or approximating
to arbitrarily small relative error, preserves the testing property.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Filter Topology Finset

variable {s f : ℕ → ℝ} {F : ℕ → ℕ → Prop}

theorem limit_of_approx (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, ∃ c : ℝ,
    Tendsto g atTop (𝓝 c) ∧ ∀ᶠ n in atTop, |f n - g n| ≤ ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨g,c,hg,h'⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h'.and (Metric.tendsto_nhds.mp hg (ε/4) (by positivity)))
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN i hi
  obtain ⟨h₃,h₄⟩ := hN j hj
  rw [Real.dist_eq] at h₂ h₄ ⊢
  exact abs_lt.mpr (by constructor <;>
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_lt.mp h₂).1,
      (abs_lt.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_lt.mp h₄).1,(abs_lt.mp h₄).2])

/-- Arbitrarily small relative error on every bounded interval,
with the same residue-dependent thresholds at all sufficiently late stages. -/
def Approximable (s : ℕ → ℝ) (F : ℕ → ℕ → Prop) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
    ∃ b : ℕ, 0 < b ∧ ∃ w : ℕ → ℝ, (∀ r, 0 ≤ w r) ∧
      (∀ i j, i ≡ j [MOD b] → w i = w j) ∧
      ∀ᶠ n in atTop, (∑ i ∈ Ioc 0 ⌊t*s n⌋₊,
        |bit (F n i) - bit ((i:ℝ) ≤ w i * s n)|) ≤ ε*s n

theorem shifted_periodic (hs : Tendsto s atTop atTop) (hp : ∀ n, 0 < s n)
    {b : ℕ} (hb : 0 < b) {w : ℕ → ℝ} (hw : ∀ r, 0 ≤ w r)
    (hw' : ∀ i j, i ≡ j [MOD b] → w i = w j) (j : ℕ) :
    Multiplier s (fun n i => (↑(i+j):ℝ) ≤ w (i+j) * s n) := by
  let R := fun r n i : ℕ => i+j ≡ r [MOD b] ∧ i+j ≤ ⌊w r * s n⌋₊
  have h (r : ℕ) : Multiplier s (R r) := by
    have h₁ : Periodic (fun i => i+j ≡ r [MOD b]) :=
      ⟨b,hb,fun i l h => ⟨fun hi => (h.add_right j).symm.trans hi,
        fun hl => (h.add_right j).trans hl⟩⟩
    exact (periodic h₁).and (shifted_cutoff hs hp
      (M := fun n => ⌊w r * s n⌋₊) ((tendsto_nat_floor_mul_div_atTop (hw r)).comp hs) j)
  apply (Multiplier.some (range b) (R := R) (fun r _ => h r)).congr
  intro n i
  constructor
  · rintro ⟨r,_,he,hi⟩
    rw [hw' _ _ he]
    exact (Nat.le_floor_iff (mul_nonneg (hw r) (hp n).le)).mp hi
  intro hi
  refine ⟨(i+j)%b,mem_range.mpr (Nat.mod_lt _ hb),(Nat.mod_modEq ..).symm,?_⟩
  exact Nat.le_floor (by rwa [hw' _ _ (Nat.mod_modEq ..)])

private theorem masked (A B C : Prop) :
    |bit (A ∧ B) - bit (A ∧ C)| ≤ |bit B - bit C| := by
  by_cases ha : A <;> simp [ha]

theorem Approximable.shift (h : Approximable s F) (hs : Tendsto s atTop atTop)
    (hp : ∀ n, 0 < s n) (j : ℕ) : Multiplier s (fun n i => F n (i+j)) := by
  intro G hg M a hm P hP
  apply limit_of_approx
  intro ε he
  let t := max a 0 + 2
  have ht : 0 < t := by unfold t; linarith [le_max_right a 0]
  obtain ⟨b,hb,w,hw,hw',h'⟩ := h t ht ε he
  let Q := fun n i : ℕ => (↑(i+j):ℝ) ≤ w (i+j) * s n
  obtain ⟨c,hc⟩ := shifted_periodic hs hp hb hw hw' j G hg M a hm P hP
  refine ⟨_,c,hc,?_⟩
  have hh : Tendsto (fun n => (↑(M n+j):ℝ)/s n) atTop (𝓝 a) := by
    simp only [Nat.cast_add,add_div]
    simpa only [add_zero] using hm.add ((tendsto_const_nhds (x := (j:ℝ))).div_atTop hs)
  filter_upwards [h',hh.eventually (gt_mem_nhds (show a < t by unfold t; linarith [le_max_left a 0]))]
    with n hn hM
  have ht' : M n+j ≤ ⌊t*s n⌋₊ := Nat.le_floor ((div_lt_iff₀ (hp n)).mp hM).le
  rw [mean,mean,← sub_div,abs_div,abs_of_pos (hp n),div_le_iff₀ (hp n),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ hn
  apply sum_le_sum_of_injOn (· + j) _ _ _ (fun _ _ _ => abs_nonneg _)
  · exact (add_left_injective j).injOn
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hu
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  intro i _
  simpa only [and_right_comm, and_assoc, and_left_comm, and_comm] using
    masked (G n i ∧ P i) (F n (i+j)) (Q n i)

end NumberTheory.Distribution.Moving
