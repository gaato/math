module

public import NumberTheory.Distribution.DyadicPatterns.Residual
public import NumberTheory.Distribution.PrimeArcs.GapComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two comparisons of periodic averages

Restricting to a residue class of step W can increase the average
of a nonnegative function by at most W. The step need not be coprime
to the period.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {P D W N : ℕ} {f : ℕ → ℝ}

theorem avg_repeat (hD : 0 < D) (hf : ∀ {i j}, i ≡ j [MOD P] → f i = f j) :
    avg (D*P) f = avg P f := by
  rw [avg,avg,mul_comm D P,Pair.blocks_sum]
  have h (x : ℕ) : ∑ i ∈ range P, f (P*x+i) = ∑ i ∈ range P, f i := by
    refine sum_congr rfl fun i _ => hf ?_
    simp [Nat.ModEq]
  simp only [h,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  rw [mul_comm (P:ℝ),mul_div_mul_left _ _ (by positivity)]

theorem avg_stride (hP : 0 < P) (hD : 0 < D) (hW : 0 < W)
    (hf : ∀ {i j}, i ≡ j [MOD D*P] → f i = f j) (hn : ∀ x, 0 ≤ f x) (r : ℕ) :
    avg P (fun z => f (D*(W*z+r))) ≤ W * (D * avg (D*P) f) := by
  have h := avg_translate (Nat.mul_pos hD hP) hf (D*r)
  rw [← h,← avg_repeat hW (f := fun x => f (x+D*r)) (fun h => hf (h.add_right _)),
    ← mul_assoc W D P,mul_comm W D,avg,avg,Pair.blocks_sum]
  have he : ∀ z, f (D*(W*z+r)) ≤ ∑ i ∈ range (D*W), f (D*W*z+i+D*r) := by
    intro z
    have h' := single_le_sum (f := fun i => f (D*W*z+i+D*r)) (fun _ _ => hn _)
      (mem_range.mpr (Nat.mul_pos hD hW))
    simpa only [add_zero,mul_add,← mul_assoc] using h'
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ => he i)
    (Nat.cast_nonneg _)) (le_of_eq ?_)
  push_cast
  field_simp

def UniformTail (C : ℝ) : Prop :=
  ∀ {s : Finset ℕ} {E F : ℕ → ℕ} {N d : ℕ},
    (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ s, Exact d p (F p)) →
    (∀ p ∈ s, E p ≤ N) → ∀ (b : ℕ) (T : ℝ),
    avg (Pair.modulus N s) (fun z => bit (T ≤ excess s E F (d*z+b))) ≤
      C * exp (-(log 16 * T))

theorem uniform_tail : ∃ C : ℝ, 0 < C ∧ UniformTail C := by
  obtain ⟨C,hC,h⟩ := excess_moment
  refine ⟨C,hC,?_⟩
  intro s E F N d hs hd he b T
  have hm {i j} (hi : i ≡ j [MOD period N s]) :
      excess s E F (d*i+b) = excess s E F (d*j+b) := by
    refine sum_congr rfl fun p hp => ?_
    have hl : p^(E p) ∣ period N s :=
      (Nat.pow_dvd_pow p (he p hp)).trans (dvd_prod_of_mem (fun p => p^N) hp)
    rw [cap_mod (((hi.of_dvd hl).mul_left d).add_right b)]
  rw [Pair.modulus,avg_repeat (by positivity : 0 < 2^N) (fun hi => by rw [hm hi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h hs hd he b) (exp_pos _).le)
  rw [← avg_mul]
  apply avg_mono
  intro z
  rw [← exp_add]
  by_cases hz : T ≤ excess s E F (d*z+b)
  · rw [bit_yes hz]
    exact one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz (log_nonneg (by norm_num))))
  rw [bit_no hz]
  exact (exp_pos _).le

end NumberTheory.Distribution.DyadicPatterns
