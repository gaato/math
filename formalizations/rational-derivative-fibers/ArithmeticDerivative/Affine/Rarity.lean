module

public import ArithmeticDerivative.Affine.Completions
public import NumberTheory.Counting.Rarity

/-!
# Counting all slopes of the negative unit offset
-/

@[expose] public section
namespace ArithmeticDerivative.Affine

open NumberTheory NumberTheory.Counting

noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable {w : ℝ}

theorem minus_moments (hw : 1 ≤ w) (k : ℕ) :
    Summable (({n | n ∣ D n + 1} : Set ℕ).indicator (cost w k)) := by
  refine ((completion (by decide : 1+0 = 1)).moments hw k).congr_atTop ?_
  filter_upwards [eventually_gt_atTop 2] with n hn
  have he : UnitFamily 1 0 n ↔ n ∣ D n+1 := by
    simp only [UnitFamily,PrimeCongruences,Nat.modEq_zero_iff_dvd,← minus_one_local]
    refine ⟨fun h => h.2.2,fun hd => ⟨by omega,fun hp => ?_,hd⟩⟩
    rw [D_prime hp] at hd
    exact hn.not_ge (Nat.le_of_dvd (by decide) hd)
  simp [Set.indicator,he]

theorem minus_count (k : ℕ) :
    Tendsto (fun N : ℕ => count (fun n => n ∣ D n + 1) N * (log N ^ k / (N:ℝ)))
      atTop (𝓝 0) :=
  rare_of_moments k (minus_moments le_rfl _)

end

end ArithmeticDerivative.Affine
