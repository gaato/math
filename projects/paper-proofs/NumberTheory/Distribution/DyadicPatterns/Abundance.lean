module

public import NumberTheory.Distribution.DyadicPatterns.Words
public import NumberTheory.Distribution.PrimeArcs.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive lower bound uniform in the table

The density is measured per coarse step. The valuation cutoff and
the grid refinement have no effect on the constant once sufficiently
large. The bound is also uniform in the odd residue of every power of two.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l J H N k x j B q : ℕ} {s : Finset ℕ} {E : ℕ → ℕ} {β A T : ℝ}

def density (s : Finset ℕ) (E : ℕ → ℕ) (N j l k : ℕ) (f : ℕ → Bool) (T β : ℝ) :=
  avg (Pair.modulus N s) (fun x =>
    bit (x ≡ 1 [MOD 2^(l+2)] ∧ Matches l j f T (table β s E N j (2^k)) (2^j*x)))

theorem matches_mod (he : ∀ p ∈ s, E p ≤ N) (hn : l+2 ≤ N)
    (j k : ℕ) (f : ℕ → Bool) {x y : ℕ} (h : x ≡ y [MOD Pair.modulus N s]) :
    (x ≡ 1 [MOD 2^(l+2)] ∧ Matches l j f T (table β s E N j (2^k)) (2^j*x)) ↔
      y ≡ 1 [MOD 2^(l+2)] ∧ Matches l j f T (table β s E N j (2^k)) (2^j*y) := by
  have hh := h.of_dvd ((Nat.pow_dvd_pow 2 hn).trans (dvd_mul_right ..))
  refine and_congr ⟨fun h => hh.symm.trans h,fun h => hh.trans h⟩ ?_
  simp only [Matches,table_mod he β (2^k) ((h.mul_left' (2^j)).add_right _)]

private theorem from_selection {C : ℝ} (hC : UniformTail C) (h₀ : JointCutoff l C A)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hA : 0 < A) (hT : 0 < T)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (he : ∀ p ∈ s, E p ≤ N)
    (S : Selection l (2^k) J (cutoff l J A T β) B) (f : ℕ → Bool)
    (hc : S.Retained (mark f J) (base l J A T β) s E)
    (hJ : 16*(A+T) ≤ J) (hj : J ≤ j) (hn : l+2 ≤ N) :
    1/2 ≤ S.step (mark f J) (base l J A T β) * density s E N j l k f T β := by
  let q := base l J A T β
  let a := mark f J
  let F := fun x => bit (x ≡ 1 [MOD 2^(l+2)] ∧ Matches l j f T (table β s E N j (2^k)) (2^j*x))
  obtain ⟨r,hr⟩ := S.prescribe a q
  have hf {i b} (h : i ≡ b [MOD 1 * Pair.modulus N s]) : F i = F b := by
    rw [one_mul] at h
    exact congrArg bit (propext (matches_mod (β := β) (T := T) he hn j k f h))
  have hh := avg_stride (Pair.pos N (fun _ h => (hs _ h).1)) one_pos
    (S.step_pos a q) hf (fun _ => bit_nonneg _) r
  simp only [one_mul,Nat.cast_one] at hh
  refine (good_frequency hC h₀ hs he S a q j r).trans (le_trans (avg_mono ?_) hh)
  intro z
  by_cases hz : Good l j A (residual S a q s E (S.step a q*z+r))
  · have ht := exact_pattern hβ hβ' hA hT hs S f hc (hr z) hJ hj hz N
    exact (bit_le _).trans_eq (bit_yes ⟨(hr z).1,ht⟩).symm
  rw [bit_no hz]
  exact bit_nonneg _

theorem retained (S : Selection l (2^k) J H B) (a : ℕ → Bool) (hq : 0 < q)
    (hn : B ≤ N) (hh : B^(B * peak l J q) ≤ N) :
    S.Retained a q (odds (N+1)) (fun p => Nat.log p N) where
  contains := fun i hi => odds_iff.mpr ⟨S.prime i hi,S.odd i hi,
    Nat.lt_succ_of_le ((S.bound i hi).trans hn)⟩
  deep := by
    intro i hi
    apply Nat.le_log_of_pow_le (S.prime i hi).one_lt
    refine le_trans (Nat.pow_le_pow_left (S.bound i hi) _) ?_
    have hB := (S.prime i hi).pos.trans_le (S.bound i hi)
    exact (Nat.pow_le_pow_right hB (Nat.mul_le_mul (S.bound i hi)
      (strength_le hi _ _ hq))).trans hh

/-- Uniform positive frequency for any finite word with no additional
points on arbitrarily fine intermediate grids. -/
theorem abundance (l : ℕ) (hβ : 0 < β) (hβ' : β ≤ 1) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J N : ℕ, ∀ j ≥ J, ∀ R ≥ N, ∀ k f,
      δ ≤ density (odds (R+1)) (fun p => Nat.log p R) R j l k f T β := by
  obtain ⟨C,hC,h⟩ := uniform_tail
  obtain ⟨A,hA,h₀⟩ := joint_cutoff l hC
  let J₀ := ⌈16*(A+T)⌉₊
  let next (J : ℕ) := cutoff l J A T β
  have hn (j : ℕ) : j ≤ next j := Nat.le_add_right ..
  obtain ⟨B,hB⟩ := select l J₀ next hn
  let I := ({J₀,next J₀} : Finset ℕ)
  let U (J : ℕ) := 2^(l+2)*(B^(B*peak l J (base l J A T β)))^(l*2^J+1)
  let V := 1 + I.sup U
  have hv : (0:ℝ) < V := by unfold V; positivity
  refine ⟨(1/2)/V,by positivity,?_⟩
  have hh (J : ℕ) (_ : J ∈ I) :
      ∀ᶠ R : ℕ in atTop, B^(B*peak l J (base l J A T β)) ≤ R := eventually_ge_atTop _
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop B).and
    ((eventually_all_finset I).mpr hh))
  refine ⟨next J₀,max N (l+2),fun j hj R hn' k f => ?_⟩
  obtain ⟨hR,hR'⟩ := hN R (le_of_max_le_left hn')
  obtain ⟨J,hJ,⟨S⟩⟩ := hB k
  have hb : 0 < B :=
    (S.prime 0 (mem_grid.mpr (Nat.zero_le _))).pos.trans_le (S.bound 0 (mem_grid.mpr (Nat.zero_le _)))
  have hu : S.step (mark f J) (base l J A T β) ≤ V :=
    (S.step_le _ (base_pos ..) hb).trans ((le_sup (f := U) hJ).trans (Nat.le_add_left ..))
  have hj' : J₀ ≤ J ∧ J ≤ j := by
    simp only [mem_insert,mem_singleton] at hJ
    have := hn J₀
    omega
  have ht := from_selection h h₀ hβ hβ' hA hT
    (fun _ hi => ⟨(odds_iff.mp hi).1,(odds_iff.mp hi).2.1⟩) (fun p _ => Nat.log_le_self p R)
    S f (retained S _ (base_pos ..) hR (hR' J hJ))
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj'.1)) hj'.2 (le_of_max_le_right hn')
  rw [div_le_iff₀' hv]
  refine ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) ?_)
  exact avg_nonneg fun _ => bit_nonneg _

end NumberTheory.Distribution.DyadicPatterns
