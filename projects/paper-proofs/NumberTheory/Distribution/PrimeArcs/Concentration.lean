module

public import NumberTheory.Distribution.PrimeArcs.Deletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform concentration at the reciprocal of the largest prime

Normalize by the weight of choosing zero at every prime. For primes
above an absolute cutoff this one configuration already gives the
order of the largest mass in a short arc.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

variable {v w : ℕ → ℕ → ℝ}

private theorem group_add (N : ℕ) (v w : ℕ → ℕ → ℝ) (s : Finset ℕ) (δ x : ℝ) (f g : ℕ → ℝ) :
    group N v w s δ x (fun i => f i + g i) =
    group N v w s δ x f + group N v w s δ x g := by
  simp only [group,mul_add,avg_add]

private theorem group_sum (N : ℕ) (v w : ℕ → ℕ → ℝ) (s : Finset ℕ) (δ x : ℝ)
    (t : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    group N v w s δ x (fun i => ∑ p ∈ t, f p i) =
    ∑ p ∈ t, group N v w s δ x (f p) := by
  simp only [group,avg,mul_sum]
  rw [sum_comm,sum_div]

private theorem group_mul (N : ℕ) (v w : ℕ → ℕ → ℝ) (s : Finset ℕ) (δ x c : ℝ) (f : ℕ → ℝ) :
    group N v w s δ x (fun i => c*f i) = c * group N v w s δ x f := by
  simp only [group,avg,← mul_div_assoc,mul_sum]
  exact congrArg (· / _) (sum_congr rfl fun _ _ => mul_left_comm ..)

namespace Control

variable (h : Control N v w s δ)
include h

private theorem all_pairs (hb : ∀ t, t ⊂ s → ∀ y, mass N v w t δ y ≤ 2) :
    group N v w s δ x (fun n => pairs s (fun p => v p n)) ≤ 8192 * cost s := by
  unfold pairs
  simp only [group_sum,group_mul]
  rw [sum_comm',cost,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (h.prime q hq).pos
  have hn : #{p ∈ s | p < q} ≤ q.primeCounting :=
    le_trans (card_le_card (fun _ hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩)) (earlier h.prime q)
  calc
    _ ≤ ∑ _p ∈ s with _p < q, 8192/(q:ℝ)^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hlt⟩ := mem_filter.mp hp
      have := (h.prime p hp).pos
      apply (mul_le_mul_of_nonneg_left (h.double hp hq hlt hb) (by positivity)).trans_eq
      field_simp
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
        (by positivity : (0:ℝ) ≤ 8192/(q:ℝ)^2)).trans_eq (by ring)
  case h => intros; simp only [mem_filter]; tauto

open scoped Classical in
private theorem main_one (hb : ∀ t, t ⊂ s → ∀ y, mass N v w t δ y ≤ 2)
    (hc : cost s ≤ 1/1000000) :
    group N v w s δ x (fun n => ∑ p ∈ band s x, active (v p n)) ≤ 64/300 := by
  have h₁ : (∑ p ∈ band s x, 1/(p:ℝ))^2 ≤ 8*cost s := one_scale h.prime _
  have h₂ : (∑ p ∈ band s x, 1/(p:ℝ)) ≤ 1/300 := by
    nlinarith only [hc,h₁,sq_nonneg ((∑ p ∈ band s x, 1/(p:ℝ))-1/300)]
  rw [group_sum]
  apply le_trans _ ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 64)).trans_eq
    (show 64*((1:ℝ)/300) = 64/300 by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).1
  exact (h.single hp' active active_nonneg (hb _ (erase_ssubset hp'))).trans
    ((mul_le_mul_of_nonneg_right (h.first p hp') (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

private theorem higher (hb : ∀ t, t ⊂ s → ∀ y, mass N v w t δ y ≤ 2) :
    group N v w s δ x (fun n => ∑ p ∈ s, repeated p (v p n)) ≤ 64 * cost s := by
  rw [group_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (diagonal h.prime) (by norm_num : (0:ℝ) ≤ 64))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  exact (h.single hp (repeated p) (fun _ => bit_nonneg _) (hb _ (erase_ssubset hp))).trans
    ((mul_le_mul_of_nonneg_right (h.second p hp) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem concentration (hc : cost s ≤ 1/1000000) (x : ℝ) :
    mass N v w s δ x ≤ 2 := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    have hb : ∀ t, t ⊂ s → ∀ y, mass N v w t δ y ≤ 2 :=
      fun t ht => ih t ht (h.mono ht.1) ((cost_mono ht.1).trans hc)
    let F := fun n => bit (∀ p ∈ s, v p n = 0) + (∑ p ∈ s, repeated p (v p n)) +
      (∑ p ∈ band s x, active (v p n)) + pairs s (fun p => v p n)
    have hl : mass N v w s δ x ≤ group N v w s δ x F := by
      refine avg_mono fun i => ?_
      by_cases hh : Hit δ x (shift v s i)
      · exact mul_le_mul_of_nonneg_left (cover h.size _ hh)
          (mul_nonneg (h.tilt_nonneg i) (bit_nonneg _))
      simp only [bit_no hh,mul_zero,zero_mul,le_refl]
    apply hl.trans
    unfold F
    simp only [group_add]
    linarith only [h.none (x := x),h.all_pairs (x := x) hb,h.higher (x := x) hb,
      h.main_one (x := x) hb hc,hc]

end Control

end NumberTheory.Distribution.PrimeArcs
