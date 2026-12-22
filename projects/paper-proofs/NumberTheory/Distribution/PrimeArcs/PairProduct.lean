module

public import NumberTheory.Distribution.PrimeArcs.PairSwap
public import NumberTheory.Distribution.PrimeArcs.MomentProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the product of the local experiments

The prime-by-prime comparison works for arbitrary shifts of the two
thresholds. This lets us condition on the other primes in either order.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Finset Real
variable {N p : ℕ} {E : ℕ → ℕ} {s : Finset ℕ} {β : ℝ}

def localSum (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (u : Bool) (n : ℕ) :=
  ∑ p ∈ s, localScore β p (E p) u n

def experiment (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (x y : ℝ) (u : Bool) (n : ℕ) :=
  hit (x + localSum β s E u n) (y + localSum β s E u (n+1))

theorem sum_mod (he : ∀ p ∈ s, E p ≤ N) (β : ℝ) (u : Bool) {i j : ℕ}
    (h : i ≡ j [MOD period N s]) : localSum β s E u i = localSum β s E u j :=
  sum_congr rfl fun p hp => local_mod
    (h.of_dvd ((Nat.pow_dvd_pow p (he p hp)).trans (dvd_prod_of_mem (fun p => p^N) hp))) β u

theorem sum_eq (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (u : Bool) (n : ℕ) :
    localSum β s E u n =
      cappedSum s E (n+1) - β * cappedSum s E (offset u n) := by
  simp only [localSum,localScore,cappedSum,mul_sum,← sum_sub_distrib,sub_div,mul_div_assoc]

theorem experiment_mod (he : ∀ p ∈ s, E p ≤ N) (β x y : ℝ) (u : Bool) {i j : ℕ}
    (h : i ≡ j [MOD period N s]) :
    experiment β s E x y u i = experiment β s E x y u j := by
  rw [experiment,experiment,sum_mod he β u h,sum_mod he β u (h.add_right 1)]

theorem insert_avg (hs : ∀ p ∈ s, Nat.Prime p) (he : ∀ p ∈ s, E p ≤ N)
    (hp : p.Prime) (hn : p ∉ s) (hep : E p ≤ N) (β x y : ℝ) (u : Bool) :
    avg (period N (insert p s)) (experiment β (insert p s) E x y u) =
      avg (p^N) (fun i => avg (period N s) (experiment β s E
        (x+localScore β p (E p) u i) (y+localScore β p (E p) u (i+1)) u)) := by
  let f := fun i j => experiment β s E (x+localScore β p (E p) u i)
    (y+localScore β p (E p) u (i+1)) u j
  have h := avg_crt (pow_pos hp.pos N) (period_pos N hs) (coprime N hs hp hn) f (by
    intro n i j hi hj
    have h' := hi.of_dvd (Nat.pow_dvd_pow p hep)
    unfold f
    rw [local_mod h' β u,local_mod (h'.add_right 1) β u,experiment_mod he _ _ _ u hj])
  rw [show period N (insert p s) = p^N * period N s from prod_insert hn]
  refine Eq.trans ?_ h
  apply avg_congr
  intro n
  simp only [f,experiment,localSum,sum_insert hn,add_assoc]

theorem swap_last (hs : ∀ p ∈ s, Nat.Prime p) (he : ∀ p ∈ s, E p ≤ N)
    (h : p.Prime) (hn : p ∉ s) (hep : E p ≤ N) (x y : ℝ)
    (ih : ∀ x y : ℝ, avg (period N s) (experiment β s E x y false) ≤
      avg (period N s) (experiment β s E x y true)) :
    avg (period N s) (fun n =>
      avg (p^N) (trial β p (E p) (x+localSum β s E true n) (y+localSum β s E true (n+1)) true) -
      avg (p^N) (trial β p (E p) (x+localSum β s E true n) (y+localSum β s E true (n+1)) false)) ≤
      avg (period N (insert p s)) (experiment β (insert p s) E x y true) -
      avg (period N (insert p s)) (experiment β (insert p s) E x y false) := by
  have hf (u : Bool) :
      avg (period N s) (fun n =>
        avg (p^N) (trial β p (E p) (x+localSum β s E true n) (y+localSum β s E true (n+1)) u)) =
        avg (p^N) (fun i => avg (period N s) (experiment β s E
          (x+localScore β p (E p) u i) (y+localScore β p (E p) u (i+1)) true)) := by
    rw [avg_comm]
    apply avg_congr
    intro i
    apply avg_congr
    intro n
    unfold trial experiment
    rw [add_right_comm x,add_right_comm y]
  rw [avg_sub,hf,hf,insert_avg hs he h hn hep,insert_avg hs he h hn hep]
  exact sub_le_sub le_rfl (avg_mono fun _ => ih _ _)

/-- Joint success probability is monotone under any number of local swaps. -/
theorem swap_all (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (he : ∀ p ∈ s, E p ≤ N)
    (hβ : 0 ≤ β) (x y : ℝ) :
    avg (period N s) (experiment β s E x y false) ≤
      avg (period N s) (experiment β s E x y true) := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simp [avg,experiment,localSum]
  | @insert p s hn ih =>
    have ht := subset_insert p s
    have hs' : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p := fun _ h => hs _ (ht h)
    have he' : ∀ p ∈ s, E p ≤ N := fun _ h => he _ (ht h)
    obtain ⟨h,hp⟩ := hs p (mem_insert_self ..)
    have hep := he p (mem_insert_self ..)
    rw [← sub_nonneg]
    exact le_trans (avg_nonneg fun _ => sub_nonneg.mpr (swap h hp hβ hep _ _))
      (swap_last (fun p hp => (hs' p hp).1) he' h hn hep x y (ih hs' he'))

end NumberTheory.Distribution.PrimeArcs.Pair
