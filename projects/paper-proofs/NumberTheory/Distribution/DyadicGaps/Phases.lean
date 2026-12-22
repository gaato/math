module

public import NumberTheory.Distribution.DyadicGaps.Singular
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum many pairwise disjoint positive rational orbits
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicGaps
open Finset
open scoped Classical


open Cardinal

private def orbit (x : ℝ) : Set ℝ := Set.range fun q : ℚ => x*q

private theorem orbit_eq {x y : ℝ} (hy : 0 < y) (h : y ∈ orbit x) :
    orbit x = orbit y := by
  obtain ⟨r,rfl⟩ := h
  have hne : (r:ℝ) ≠ 0 := right_ne_zero_of_mul hy.ne'
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q/r,by simp only [Rat.cast_div,mul_assoc,mul_div_cancel₀ _ hne]⟩
  rintro ⟨q,rfl⟩
  exact ⟨r*q,by simp only [Rat.cast_mul,mul_assoc]⟩

theorem irrational_phases {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ S : Set ℝ, S ⊆ Set.Ioo a b ∧ Cardinal.mk S = continuum ∧
      S.Pairwise (fun u v => Irrational (u/v)) := by
  let I := Set.Ioo a b
  let T := {A : Set ℝ // (I ∩ A).Nonempty}
  let pick (A : T) : ℝ := A.property.choose
  have hp (A : T) : pick A ∈ I ∩ A.val := A.property.choose_spec
  let A (x : I) : T := ⟨orbit x, x,x.property,1,by simp⟩
  let g (x : I) := pick (A x)
  have hg (x : I) : g x ∈ I := (hp (A x)).1
  have hpos (x : I) := ha.trans_lt (hg x).1
  have he (x : I) : orbit (x:ℝ) = orbit (g x) := orbit_eq (hpos x) (hp (A x)).2
  let S := Set.range g
  refine ⟨S,Set.range_subset_iff.mpr hg,?_,?_⟩
  · have H (x : I) : ∃ q : ℚ, g x*q = (x:ℝ) := by
      change (x:ℝ) ∈ orbit (g x)
      rw [← he x]
      exact ⟨1,by simp⟩
    choose q hq using H
    let f (x : I) : S × ℚ := (⟨g x,x,rfl⟩,q x)
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      have h' := congrArg (fun z : S × ℚ => (z.1:ℝ)*z.2) h
      exact (hq x).symm.trans (h'.trans (hq y))
    have hcard := mk_le_of_injective hf
    rw [mk_prod,lift_id,lift_id,show Cardinal.mk I = continuum from mk_Ioo_real hab] at hcard
    have hle : continuum ≤ max (Cardinal.mk S) aleph0 := by
      apply hcard.trans
      have hm : aleph0 ≤ max (Cardinal.mk S) aleph0 := le_max_right ..
      exact (mul_le_mul' (le_max_left _ _) mk_le_aleph0).trans_eq (mul_aleph0_eq hm)
    exact le_antisymm ((mk_set_le S).trans_eq mk_real)
      ((le_max_iff.mp hle).resolve_right aleph0_lt_continuum.not_ge)
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn ⟨q,hq⟩
  have hxy : g x ∈ orbit (g y) :=
    ⟨q,by simp only [hq,mul_div_cancel₀ _ (hpos y).ne']⟩
  have he' : A x = A y := Subtype.ext
    ((he x).trans ((orbit_eq (hpos x) hxy).symm.trans (he y).symm))
  exact hn (congrArg pick he')

end NumberTheory.Distribution.DyadicGaps
