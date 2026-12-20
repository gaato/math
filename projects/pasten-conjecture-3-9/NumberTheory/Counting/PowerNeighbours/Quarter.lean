module

public import NumberTheory.Counting.PowerNeighbours.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fourth-root bound for the number of neighbouring sums
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.PowerNeighbours
open Finset
open scoped Classical

open Real

variable {X : ℕ} {s : ℝ}

private theorem cutoff (hX : 0 < X) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ 2*(X:ℝ)^((1:ℝ)/4) ∧ X ≤ K^4 ∧ K^4 ≤ 16*X := by
  let K := ⌈(X:ℝ)^((1:ℝ)/4)⌉₊
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X from hX)
  have hi : 1 ≤ (X:ℝ)^((1:ℝ)/4) := one_le_rpow hx (by norm_num)
  have hl : (X:ℝ)^((1:ℝ)/4) ≤ K := Nat.le_ceil _
  have hu : (K:ℝ) ≤ 2*(X:ℝ)^((1:ℝ)/4) := by
    have : (K:ℝ) < (X:ℝ)^((1:ℝ)/4)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have he : ((X:ℝ)^((1:ℝ)/4))^4 = X := by
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨K,Nat.ceil_pos.mpr (by positivity),hu,?_,?_⟩
  · exact_mod_cast he.symm.trans_le (pow_le_pow_left₀ (by positivity) hl 4)
  have ht := pow_le_pow_left₀ (by positivity) hu 4
  rw [mul_pow,he] at ht
  norm_num at ht
  exact_mod_cast ht

/-- Both signs, every exponent and composite bases are included.
Each larger member of a pair is counted once. -/
theorem quarter_count (hs : 1/4 < s) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    ((candidates X).card:ℝ) ≤ C * (X:ℝ)^s := by
  let σ := (s-1/4)/2
  have hσ : 0 < σ := by unfold σ; linarith
  obtain ⟨A,hA,ha⟩ := divisor_bound hσ
  obtain ⟨B,hB,hb⟩ := mass_bound hσ
  refine ⟨240*(A*16^σ)*(B*16^σ+1),by positivity,fun X => ?_⟩
  rcases eq_or_ne X 0 with rfl|hn
  · rw [show (candidates 0).card = 0 by simp [candidates],Nat.cast_zero]
    positivity
  have hx := Nat.pos_of_ne_zero hn
  obtain ⟨K,hK,hc,hl,hu⟩ := cutoff hx
  let D := (Icc 1 (K^4)).sup fun n => n.divisors.card
  have hd (n : ℕ) (hp : 0 < n) (hm : n ≤ K^4) : n.divisors.card ≤ D :=
    le_sup (f := fun n => n.divisors.card) (mem_Icc.mpr ⟨hp,hm⟩)
  have hp (n : ℕ) (h : n ≤ K^4) : (n:ℝ)^σ ≤ 16^σ * (X:ℝ)^σ := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by exact_mod_cast h.trans hu) hσ.le
  have ht : (D:ℝ) ≤ A * 16^σ * (X:ℝ)^σ := by
    obtain ⟨n,h,e⟩ := exists_mem_eq_sup (s := Icc 1 (K^4))
      (nonempty_Icc.mpr (show 1 ≤ K^4 from (by positivity : 0 < K^4)))
      (fun n => n.divisors.card)
    obtain ⟨hn',hk⟩ := mem_Icc.mp h
    rw [show D = n.divisors.card from e,mul_assoc]
    exact (ha n hn').trans (mul_le_mul_of_nonneg_left (hp n hk) hA.le)
  have hmass : mass K + 1 ≤ (B*16^σ+1)*(X:ℝ)^σ := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add ((hb K).trans (mul_le_mul_of_nonneg_left (hp (K^4) le_rfl) hB.le))
      (one_le_rpow (by exact_mod_cast (show 1 ≤ X from hx)) hσ.le)
  apply (fourth_bound hK hl hd).trans
  apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 120))
    ht (by positivity) (by positivity)) hmass
      (add_nonneg (mass_nonneg K) zero_le_one) (by positivity)).trans
  exact le_of_eq (by
    have he : (X:ℝ)^s = (X:ℝ)^((1:ℝ)/4) * (X:ℝ)^σ * (X:ℝ)^σ := by
      rw [← rpow_add (by positivity),← rpow_add (by positivity),
        show (1:ℝ)/4+σ+σ = s by unfold σ; ring]
    rw [he]
    ring)

end NumberTheory.Counting.PowerNeighbours
