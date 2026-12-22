module

public import DerivativeATG.Injective
public import DerivativeATG.Pasten
public import ArithmeticDerivative.Pasten.FiniteObstructions
import Mathlib.Tactic.NormNum

/-!
# Supplying the asymptotic hypothesis in the finiteness corollary

The effective bound takes a loss strictly below one half. A smaller
positive loss gives the required inequality for any larger one.
-/

namespace ArithmeticDerivative.Pasten.ATG

open Real

public theorem finite_obstructions {ε : ℝ} (hε : 0 < ε) :
    {c : ℕ | Obstruction ε c}.Finite := by
  refine finite_obstructions_of_asymptotic_abc ?_ hε
  intro η hη
  let δ := min η (1/3)
  have hd : 0 < δ := lt_min hη (by norm_num)
  have hd' : δ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨ArithmeticDerivative.ATG.radicalThreshold δ, ?_⟩
  intro a b ha hb hab hc
  have hlog : 0 ≤ log ↑(a+b : ℕ) := log_nonneg (by exact_mod_cast (show 1 ≤ a+b by omega))
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left η (1/3)) 1) hlog).trans
    (ArithmeticDerivative.ATG.radical_bound hd hd' ha hb hab hc)

end ArithmeticDerivative.Pasten.ATG
