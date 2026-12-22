module

public import NumberTheory.Distribution.DyadicPatterns.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prescribing an entire finite row

On the grid of spacing 2^(-j), only the indicated integer sites
are above the upper threshold. All other sites, including every
fractional point, are below the lower threshold.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l j J v h N k x B : ℕ} {s : Finset ℕ} {E : ℕ → ℕ} {β A T : ℝ}

def mark (f : ℕ → Bool) (j v : ℕ) := if 2^j ∣ v then f (v/2^j) else false

def Matches (l j : ℕ) (f : ℕ → Bool) (T : ℝ) (w : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ v ∈ grid l j, if mark f j v then T ≤ w (n+v) else w (n+v) ≤ -T

theorem mark_lift (f : ℕ → Bool) (hh : h ≤ j) (v : ℕ) :
    mark f j (2^(j-h)*v) = mark f h v := by
  have he : 2^j = 2^(j-h)*2^h := by rw [← pow_add,Nat.sub_add_cancel hh]
  unfold mark
  simp only [he,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^(j-h)),
    Nat.mul_div_mul_left _ _ (by positivity : 0 < 2^(j-h))]

private theorem coarse_or_fine (hj : J ≤ j) (hv : v ∈ grid l j) :
    ∃ h ∈ Icc J j, ∃ b ∈ grid l h, (h = J ∨ ¬2 ∣ b) ∧ v = 2^(j-h)*b := by
  induction j generalizing v with
  | zero => exact ⟨0,mem_Icc.mpr ⟨hj,le_rfl⟩,v,hv,Or.inl (by omega),by simp⟩
  | succ j ih =>
    by_cases he : J = j+1 ∨ ¬2 ∣ v
    · exact ⟨j+1,mem_Icc.mpr ⟨hj,le_rfl⟩,v,hv,he.imp Eq.symm id,by simp⟩
    push Not at he
    obtain ⟨b,rfl⟩ := he.2
    have hb : b ∈ grid l j := by
      rw [mem_grid,pow_succ',mul_left_comm] at hv
      exact mem_grid.mpr (Nat.le_of_mul_le_mul_left hv (by decide))
    obtain ⟨h,hh,b,hb',hs,rfl⟩ := ih (by omega) hb
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    refine ⟨h,mem_Icc.mpr ⟨hl,by omega⟩,b,hb',hs,?_⟩
    rw [show j+1-h = (j-h)+1 by omega,pow_succ',mul_assoc]

theorem exact_pattern (hβ : 0 < β) (hβ' : β ≤ 1) (hA : 0 < A) (hT : 0 < T)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p)
    (S : Selection l (2^k) J (cutoff l J A T β) B) (f : ℕ → Bool)
    (hc : S.Retained (mark f J) (base l J A T β) s E)
    (hf : S.Forced (mark f J) (base l J A T β) x)
    (hJ : 16*(A+T) ≤ J) (hj : J ≤ j)
    (hd : Good l j A (residual S (mark f J) (base l J A T β) s E x))
    (N : ℕ) :
    Matches l j f T (table β s E N j (2^k)) (2^j*x) := by
  intro v hv
  obtain ⟨h,hh,b,hb,hr,rfl⟩ := coarse_or_fine hj hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  rw [mark_lift f hu,table_scale hs _ _ _ _ _ _ hu]
  have hh' (u : Bool) := hd h (mem_Icc.mpr ⟨Nat.zero_le _,hu⟩) b hb u (mem_univ _)
  rcases hl.eq_or_lt with rfl|he
  · exact coarse hβ hβ' hA hT hs hc hf (Nat.le_add_right ..)
      (base_pos ..) (base_le hβ ..) hb (hh' _) N
  have ho := hr.resolve_left he.ne'
  have hn : ¬2^h ∣ b := fun h' => ho ((dvd_pow_self _ (by omega : h ≠ 0)).trans h')
  simp only [mark,ite_eq_right hn,Bool.false_eq_true,↓reduceIte]
  exact fine hβ hs hc hf (base_pos ..) (Nat.le_add_left ..) hJ he hb ho (hh' true) N

end NumberTheory.Distribution.DyadicPatterns
