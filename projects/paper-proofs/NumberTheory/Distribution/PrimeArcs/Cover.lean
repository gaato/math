module

public import NumberTheory.Distribution.PrimeArcs.Cost
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering a short arc by one- and two-prime events

Every displacement of size 2/p has one of two explanations for
landing in the arc. Either the target distance is comparable to 1/p,
or later primes have moved the sum by at least 1/(2p).
The argument is deterministic.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

open scoped Classical

def Hit (δ x v : ℝ) := ∃ j : ℤ, |x - j - v| ≤ δ
def active (v : ℝ) := bit (v ≠ 0)
def repeated (p : ℕ) (v : ℝ) := bit (v ≠ 0 ∧ |v| ≠ 2/p)
def band (s : Finset ℕ) (x : ℝ) := s.filter (relevant |x - round x|)

theorem active_nonneg (v : ℝ) : 0 ≤ active v := bit_nonneg _

private theorem distance {v w : ℝ} (hp : 9 ≤ p)
    (hv : |v| = 2/p) (hw : |w| ≤ 1/(2*p))
    (hd : δ ≤ 1/(2*p)) (ht : Hit δ x (v+w)) :
    relevant |x - round x| p := by
  obtain ⟨j,h⟩ := ht
  have h₁ := abs_sub_abs_le_abs_sub (x-j) v
  have h₂ := abs_sub_abs_le_abs_sub v (x-j)
  rw [abs_sub_comm v] at h₂
  have h₃ : |x-j-v| ≤ 1/p := by
    rw [show x-j-v = x-j-(v+w)+w by ring]
    linarith only [abs_add_le (x-j-(v+w)) w,h,hd,hw,
      show 1/(2*(p:ℝ)) = 1/p/2 by ring]
  rw [show 2/(p:ℝ) = 2*(1/p) by ring] at hv
  have hl : 1/(p:ℝ) ≤ |x-j| := by linarith only [h₂,h₃,hv]
  have hu : |x-j| ≤ 4/(p:ℝ) := by
    rw [show 4/(p:ℝ) = 4*(1/p) by ring]
    have hh : (0:ℝ) ≤ 1/p := by positivity
    linarith only [h₁,h₃,hv,hh]
  have hp' : (9:ℝ) ≤ p := by exact_mod_cast hp
  have hc := abs_lt.mp (hu.trans_lt
    ((div_lt_iff₀ (by linarith : (0:ℝ)<p)).mpr (show (4:ℝ)<1/2*p by linarith)))
  have he : round x = j := round_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [he]
  exact ⟨hl,hu⟩

def pairs (s : Finset ℕ) (v : ℕ → ℝ) :=
  ∑ p ∈ s, ∑ q ∈ s with p < q, 4*(p:ℝ)/q * (active (v p) * active (v q))

theorem pairs_nonneg (s : Finset ℕ) (v : ℕ → ℝ) : 0 ≤ pairs s v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (mul_nonneg (active_nonneg _) (active_nonneg _))

private theorem charge_pairs {v : ℕ → ℝ} (hp : p ∈ s) (hp' : 0 < p) (hv : v p ≠ 0)
    (hg : ∀ q ∈ s, v q ≠ 0 → |v q| = 2/q)
    (hh : 1/(2*(p:ℝ)) < |∑ q ∈ s with p < q, v q|) : 1 ≤ pairs s v := by
  have ht := hh.le.trans (abs_sum_le_sum_abs ..)
  rw [div_le_iff₀ (by positivity),sum_mul] at ht
  apply ht.trans
  apply le_trans _ (single_le_sum (f := fun i =>
    ∑ q ∈ s with i < q, 4*(i:ℝ)/q * (active (v i) * active (v q)))
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (mul_nonneg (active_nonneg _) (active_nonneg _))) hp)
  refine sum_le_sum fun q hq => le_of_eq ?_
  unfold active
  rw [bit_yes hv,one_mul]
  by_cases h : v q = 0
  · simp [h]
  rw [bit_yes h,hg q (mem_filter.mp hq).1 h]
  ring

theorem cover (hs : ∀ p ∈ s, 9 ≤ p ∧ δ ≤ 1/(2*(p:ℝ)))
    (v : ℕ → ℝ) (ht : Hit δ x (∑ p ∈ s, v p)) :
    1 ≤ bit (∀ p ∈ s, v p = 0) + (∑ p ∈ s, repeated p (v p)) +
      (∑ p ∈ band s x, active (v p)) + pairs s v := by
  have h₀ := bit_nonneg (∀ p ∈ s, v p = 0)
  have h₁ : 0 ≤ ∑ p ∈ s, repeated p (v p) := sum_nonneg fun _ _ => bit_nonneg _
  have h₂ : 0 ≤ ∑ p ∈ band s x, active (v p) := sum_nonneg fun _ _ => active_nonneg _
  have h₃ := pairs_nonneg s v
  by_cases hz : ∀ p ∈ s, v p = 0
  · rw [bit_yes hz]
    linarith only [h₁,h₂,h₃]
  by_cases hg : ∀ p ∈ s, v p ≠ 0 → |v p| = 2/p
  · let t := s.filter (fun p => v p ≠ 0)
    have hn : t.Nonempty := by
      push Not at hz
      obtain ⟨p,hp,he⟩ := hz
      exact ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
    let p := t.min' hn
    obtain ⟨hp,hv⟩ := mem_filter.mp (min'_mem t hn)
    obtain ⟨hp',hd⟩ := hs p hp
    by_cases h : |∑ q ∈ s with p < q, v q| ≤ 1/(2*(p:ℝ))
    · have he : ∑ q ∈ s, v q = v p + ∑ q ∈ s with p < q, v q := by
        rw [←add_sum_erase _ v hp]
        refine congrArg (v p + ·) ?_
        symm
        refine sum_subset (fun q hq => mem_erase.mpr
          ⟨(mem_filter.mp hq).2.ne',(mem_filter.mp hq).1⟩) ?_
        intro q hq hle
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        by_contra! ha
        have hl : p ≤ q := min'_le t _ (mem_filter.mpr ⟨hq,ha⟩)
        exact hle (mem_filter.mpr ⟨hq,lt_of_le_of_ne hl hne.symm⟩)
      rw [he] at ht
      have hb : p ∈ band s x :=
        mem_filter.mpr ⟨hp,distance hp' (hg p hp hv) h hd ht⟩
      have hh := single_le_sum (f := fun q => active (v q))
        (fun _ _ => active_nonneg _) hb
      rw [active,bit_yes hv] at hh
      linarith only [hh,h₀,h₁,h₃]
    have hp₀ : 0 < p := lt_of_lt_of_le (by decide : 0 < 9) hp'
    linarith only [charge_pairs hp hp₀ hv hg (not_le.mp h),h₀,h₁,h₂]
  push Not at hg
  obtain ⟨p,hp,hv,he⟩ := hg
  have hh := single_le_sum (f := fun q => repeated q (v q))
    (fun _ _ => bit_nonneg _) hp
  rw [repeated,bit_yes (And.intro hv he)] at hh
  linarith only [hh,h₀,h₂,h₃]

end NumberTheory.Distribution.PrimeArcs
