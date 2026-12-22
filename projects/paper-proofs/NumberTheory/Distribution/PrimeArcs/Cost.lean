module

public import NumberTheory.PrimeSeries.Majorant
public import NumberTheory.Distribution.Density
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two estimates for a finite family of large primes

The sum of π(q)/q² controls pairs p ≤ q. Its square root also
controls the sum of 1/p in any interval with bounded endpoint ratio.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

/-- Budget for the contribution of two different primes, including
the diagonal for a repeated prime. -/
def cost (s : Finset ℕ) := ∑ q ∈ s, (q.primeCounting:ℝ)/(q:ℝ)^2

open PrimeSeries in
private theorem costs :
    Summable (fun n => ((PrimeSeries.p n).primeCounting:ℝ)/(PrimeSeries.p n:ℝ)^2) := by
  refine Summable.of_norm_bounded_eventually_nat
    (prime_majorant.mul_left (log 4+1)) ?_
  filter_upwards [p_top.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0:ℝ)<1))] with i h
  change (⌊(PrimeSeries.p i:ℝ)⌋₊.primeCounting:ℝ) ≤ (log 4+1)*PrimeSeries.p i/lp i at h
  rw [Nat.floor_natCast] at h
  rw [Real.norm_of_nonneg (by positivity)]
  apply (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq
  have := p_pos i
  have := lp_pos i
  field_simp

theorem small_cost {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ N < p) → cost s ≤ ε := by
  obtain ⟨t,ht⟩ := summable_iff_vanishing.mp costs (Set.Iio ε) (gt_mem_nhds he)
  let f := Nat.primeCounting'
  have hf (p : ℕ) (hp : p.Prime) : PrimeSeries.p (f p) = p := Nat.nth_count hp
  refine ⟨t.sup PrimeSeries.p,fun s hs => ?_⟩
  have hd : Disjoint (s.image f) t := by
    refine disjoint_left.mpr ?_
    intro i hi hit
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (hs p hp).2.not_ge ((hf p (hs p hp).1).symm.trans_le (le_sup hit))
  have hi : Set.InjOn f ↑s := by
    intro p hp q hq h
    simpa only [hf p (hs p hp).1,hf q (hs q hq).1] using congrArg PrimeSeries.p h
  have h := ht _ hd
  rw [sum_image hi] at h
  apply le_trans _ (le_of_lt (show _ < ε from h))
  exact le_of_eq (sum_congr rfl fun p hp => by rw [hf p (hs p hp).1])

theorem cost_mono (ht : t ⊆ s) : cost t ≤ cost s :=
  sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)

theorem earlier (hs : ∀ p ∈ s, Nat.Prime p) (q : ℕ) :
    #{p ∈ s | p ≤ q} ≤ q.primeCounting := by
  rw [Nat.primeCounting,←Nat.primesBelow_card_eq_primeCounting']
  refine card_le_card fun p h => ?_
  obtain ⟨hp,hq⟩ := mem_filter.mp h
  exact Nat.mem_primesBelow.mpr ⟨by omega,hs p hp⟩

theorem diagonal (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, 1/(p:ℝ)^2 ≤ cost s := by
  refine sum_le_sum fun p hp => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := earlier hs p
  have hp' : p ∈ {q ∈ s | q ≤ p} := mem_filter.mpr ⟨hp,le_rfl⟩
  exact_mod_cast (show 1 ≤ p.primeCounting from
    (card_pos.mpr ⟨_,hp'⟩).trans_le h)

/-- The possible leading displacements of size 2/p in a given arc.
The parameter d is the distance of the center to the nearest integer. -/
def relevant (d : ℝ) (p : ℕ) : Prop := 1/(p:ℝ) ≤ d ∧ d ≤ 4/(p:ℝ)

open scoped Classical in
theorem one_scale (hs : ∀ p ∈ s, Nat.Prime p) (d : ℝ) :
    (∑ p ∈ s with relevant d p, 1/(p:ℝ))^2 ≤ 8 * cost s := by
  let t := s.filter (relevant d)
  have hp (p : ℕ) (h : p ∈ t) : 0 < (p:ℝ) :=
    by exact_mod_cast (hs _ (mem_filter.mp h).1).pos
  let f := fun p q : ℕ => if p ≤ q then 4/(q:ℝ)^2 else 0
  have hb {p q : ℕ} (hi : p ∈ t) (hj : q ∈ t) (hle : p ≤ q) :
      1/(p:ℝ) * (1/q) ≤ f p q + f q p := by
    have hh := (mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.2
    have := hp p hi
    have := hp q hj
    apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 1/q)).trans
    unfold f
    rw [show 4/(q:ℝ)*(1/q) = 4/(q:ℝ)^2 by ring,ite_eq_left hle]
    exact le_add_of_nonneg_right (by split <;> positivity)
  have he (p : ℕ) (hi : p ∈ t) (q : ℕ) (hj : q ∈ t) :
      1/(p:ℝ)*(1/q) ≤ f p q + f q p := by
    rcases le_total p q with h|h
    · exact hb hi hj h
    rw [mul_comm,add_comm]
    exact hb hj hi h
  have hh : (∑ q ∈ t, ∑ p ∈ t, f p q) ≤ 4 * cost t := by
    rw [cost,mul_sum]
    refine sum_le_sum fun q _ => ?_
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul]
    have h := earlier (s := t) (fun p h => hs p (mem_filter.mp h).1) q
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (by positivity : (0:ℝ) ≤ 4/(q:ℝ)^2)).trans_eq (by ring)
  rw [sq,sum_mul]
  simp_rw [mul_sum]
  apply (sum_le_sum fun p hi => sum_le_sum (he p hi)).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f := f)]
  linarith only [hh,cost_mono (show t ⊆ s from filter_subset _ _)]

end NumberTheory.Distribution.PrimeArcs
