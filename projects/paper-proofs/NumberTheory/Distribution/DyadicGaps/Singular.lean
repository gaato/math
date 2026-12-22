module

public import NumberTheory.Distribution.DyadicGaps.Atomic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When two discrete gap laws are mutually singular
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps
open Finset
open scoped Classical


open MeasureTheory Filter Topology

/-- Grid frequencies as a law on the real line in units of u. -/
def atomLaw (u : ℝ) (p : ℚ → ℝ) : Measure ℝ :=
  Measure.sum fun d : ℚ => ENNReal.ofReal (p d) • Measure.dirac (u*d)

variable {s : ℕ → Finset ℕ} {θ u v : ℝ} {X k : ℕ → ℕ} {p q : ℚ → ℝ}

theorem AtomicLimit.probability (h : AtomicLimit s θ X k u p) :
    IsProbabilityMeasure (atomLaw u p) :=
  h.total.isProbabilityMeasure_sum_dirac h.nonneg

theorem AtomicLimit.integral (h : AtomicLimit s θ X k u p)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => average (s (X n)) ((X n:ℝ)^θ) f) atTop
      (𝓝 (∫ x, f x ∂atomLaw u p)) := by
  let := h.probability
  have hi : Integrable f (atomLaw u p) := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  have he : (∫ x, f x ∂atomLaw u p) = ∑' d, p d * f (u*d) := by
    unfold atomLaw at hi ⊢
    rw [integral_sum_measure hi]
    apply tsum_congr
    intro d
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.nonneg d),smul_eq_mul]
  rw [he]
  exact h.weak f hf hb

theorem atomLaw_zero {S : Set ℝ} :
    atomLaw u p S = 0 ↔ ∀ d : ℚ, 0 < p d → u*d ∉ S := by
  rw [atomLaw,Measure.sum_apply_of_countable,tsum_eq_zero_iff]
  refine forall_congr' fun d => ?_
  rw [smul_apply,smul_eq_mul,Measure.dirac_apply]
  by_cases h : u*d ∈ S
  · simp [h]
  simp [h]

def FullGrid (p : ℚ → ℝ) : Prop :=
  ∀ d, 0 < p d ↔ ∃ j l : ℕ, 0 < l ∧ d = (l:ℚ)/2^j

theorem FullGrid.pos (hp : FullGrid p) {d : ℚ} (hd : 0 < p d) : 0 < d := by
  obtain ⟨j,l,hl,rfl⟩ := (hp d).mp hd
  positivity

theorem FullGrid.nat (hp : FullGrid p) {n : ℕ} (hn : 0 < n) : 0 < p n :=
  (hp n).mpr ⟨0,n,hn,by simp⟩

/-- Irrational ratios give disjoint sets of atoms. Every rational
ratio yields a common atom, already at positive integer grid lengths. -/
theorem atomLaw_singular_iff (hp : FullGrid p) (hq : FullGrid q)
    (hu : 0 < u) (hv : 0 < v) :
    atomLaw u p ⟂ₘ atomLaw v q ↔ Irrational (u/v) := by
  constructor
  · rintro ⟨S,_,hs,ht⟩ ⟨r,hr⟩
    have hr' := Rat.cast_pos.mp (hr.symm ▸ div_pos hu hv : (0:ℝ) < r)
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr hr').le
    have hn' := Rat.num_pos.mpr hr'
    rw [hn,Int.natCast_pos] at hn'
    rw [Rat.cast_def,hn,Int.cast_natCast] at hr
    have he : u*(r.den:ℝ) = v*n := by
      have hh := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne') hv.ne').mp hr
      linarith
    have h₁ := atomLaw_zero.mp hs _ (hp.nat r.den_pos)
    have h₂ := atomLaw_zero.mp ht _ (hq.nat hn')
    rw [Rat.cast_natCast,he] at h₁
    rw [Rat.cast_natCast] at h₂
    exact h₂ h₁
  intro h
  refine ⟨Set.range (fun d : ℚ => v*(d:ℝ)),(Set.countable_range _).measurableSet,
    atomLaw_zero.mpr ?_,atomLaw_zero.mpr ?_⟩
  · rintro d hd ⟨e,he⟩
    have hd' := (Rat.cast_pos (K := ℝ)).mpr (hp.pos hd)
    apply h
    refine ⟨e/d,?_⟩
    rw [Rat.cast_div,div_eq_div_iff hd'.ne' hv.ne',mul_comm]
    exact he
  exact fun d _ h' => h' ⟨d,rfl⟩

end NumberTheory.Distribution.DyadicGaps
