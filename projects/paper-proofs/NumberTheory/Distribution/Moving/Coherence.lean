module

public import NumberTheory.Distribution.Moving.Means
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Continuous families of residue limits

If the real parameter can move toward its limit as the residues settle,
the Cesàro average depends continuously on that parameter.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Filter Topology Finset

theorem interleaved_limit {x y z : ℕ → ℝ} {u v w : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (hz : Tendsto z atTop (𝓝 w)) (he : ∀ n, z (2*n) = x (2*n))
    (ho : ∀ n, z (2*n+1) = y (2*n+1)) : v = u := by
  have h₁ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have h₂ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  exact (tendsto_nhds_unique (hy.comp h₂) ((hz.comp h₂).congr ho)).trans
    (tendsto_nhds_unique ((hz.comp h₁).congr he) (hx.comp h₁))

def Coherent (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ {k : ℕ → ℕ}, Tendsto k atTop atTop → Settles k →
    ∀ {s : ℕ → ℝ} {u : ℝ}, Tendsto s atTop (𝓝 u) →
    ∃ c, Tendsto (fun n => f (s n) (k n)) atTop (𝓝 c)

variable {f : ℝ → ℕ → ℝ} {p : ℝ → ℝ} {s : ℕ → ℝ} {u : ℝ}

theorem Coherent.uniform (h : Coherent f) (hs : Tendsto s atTop (𝓝 u)) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ k in atTop, |f (s n) k - f u k| < ε := by
  by_contra! hn
  obtain ⟨i,hi,hh⟩ := extraction_of_frequently_atTop hn
  choose k hk h' using fun n => frequently_atTop.mp (hh n) n
  obtain ⟨j,hj,hres⟩ := settle_subseq k
  have ht := (tendsto_atTop_mono hk tendsto_id).comp hj.tendsto_atTop
  have hv := hs.comp (hi.comp hj).tendsto_atTop
  have ha := hv.if' (p := fun n => n % 2 = 0) tendsto_const_nhds
  obtain ⟨a,h₁⟩ := h ht hres hv
  obtain ⟨b,h₂⟩ := h ht hres (tendsto_const_nhds (x := u))
  obtain ⟨c,h₃⟩ := h ht hres ha
  have heq := interleaved_limit h₁ h₂ h₃ (fun n => by simp) (fun n => by simp)
  have hl := (h₁.sub h₂).abs
  rw [heq,sub_self,abs_zero] at hl
  exact he.not_ge (ge_of_tendsto hl (.of_forall fun n => h' (j n)))

theorem Coherent.continuous (h : Coherent f)
    (hp : ∀ x, Tendsto (cesaro (f x)) atTop (𝓝 (p x))) : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro v hv
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.uniform hv (half_pos he)] with i hi
  rw [Real.dist_eq,Function.comp_apply]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [abs_le]
  have ha := cesaro_sub (hp (v i)) (hp x)
  exact ⟨cesaro_le (cesaro_of_limit tendsto_const_nhds) ha
    (hi.mono fun _ hl => (abs_lt.mp hl).1.le),
    cesaro_le ha (cesaro_of_limit tendsto_const_nhds) (hi.mono fun _ hl => (abs_lt.mp hl).2.le)⟩

end NumberTheory.Distribution.Moving
