module

public import NumberTheory.Reciprocals.PrimeBounds
public import NumberTheory.PrimeSeries.Majorant
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subpower bounds for weighted finite Euler products

The convergent prime series used for the natural boundary controls
the tail after removing a fixed finite set.
-/

@[expose] public section
namespace NumberTheory.Counting

noncomputable section
open Finset Filter Topology Real PrimeSeries

variable {w δ : ℝ}

theorem prime_sum_bound (hw : 0 < w) (hd : 0 < δ) :
    ∃ C : ℝ, ∀ q : ℕ, 0 < q →
      (∑ r ∈ primesBelow q, w/(r:ℝ)) ≤ C + log q * δ := by
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp (prime_majorant.mul_left w) δ hd
  refine ⟨∑ i ∈ S, w/(p i:ℝ),fun q hq => ?_⟩
  let T := (range q).filter fun i => p i < q
  have hm : (∑ r ∈ primesBelow q, w/(r:ℝ)) ≤ ∑ i ∈ T, w/(p i:ℝ) := by
    refine sum_le_sum_of_injOn (Nat.count Nat.Prime) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro a ha b hb he
      have hf := congrArg (Nat.nth Nat.Prime) he
      rwa [Nat.nth_count (mem_primesBelow.mp ha).2,Nat.nth_count (mem_primesBelow.mp hb).2] at hf
    · intro i hi
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
      obtain ⟨hl,hp⟩ := mem_primesBelow.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.count_le _).trans_lt hl),
        by rwa [p,Nat.nth_count hp]⟩
    intro r hr
    rw [p,Nat.nth_count (mem_primesBelow.mp hr).2]
  rw [← sum_inter_add_sum_sdiff T S] at hm
  apply hm.trans
  have ht := hS (T \ S) sdiff_disjoint
  have hh := (le_abs_self _).trans_lt (show |∑ i ∈ T \ S, w * (1 / ((p i:ℝ) * lp i))| < δ by
    simpa only [Real.norm_eq_abs] using ht)
  refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => by positivity)) (le_trans ?_ (mul_le_mul_of_nonneg_left hh.le (log_natCast_nonneg q)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hlt := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hl : lp i ≤ log q := log_le_log (p_pos i) (by exact_mod_cast hlt.le)
  have hp := p_pos i
  have hlp := lp_pos i
  calc
    _ = lp i * (w * (1 / ((p i:ℝ)*lp i))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

def eulerSum (w : ℝ) (q : ℕ) : ℝ :=
  ∑ s ∈ (primesBelow q).powerset, w^s.card / (∏ r ∈ s, (r:ℝ))

/-- Every fixed exponential weight on the number of primes gives a
finite Euler product growing more slowly than any positive power. -/
theorem euler_bound (hw : 0 < w) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → eulerSum w q ≤ C * (q:ℝ)^δ := by
  obtain ⟨C,hC⟩ := prime_sum_bound hw hd
  refine ⟨exp C,exp_pos _,fun q hq => ?_⟩
  rw [rpow_def_of_pos (by positivity),← exp_add]
  apply le_trans _ (exp_le_exp.mpr (hC q hq))
  rw [exp_sum]
  have he : eulerSum w q = ∏ r ∈ primesBelow q, (w/(r:ℝ)+1) := by
    rw [prod_add_one,eulerSum]
    simp [prod_div_distrib]
  rw [he]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => add_one_le_exp _)

def scale (k q : ℕ) := (log q)^k / (q:ℝ)^2

theorem sum_product (hw : 0 < w) (k : ℕ) :
    Summable (fun q : ℕ => scale k q * eulerSum w q) := by
  obtain ⟨C,hC,h⟩ := euler_bound hw (show (0:ℝ) < 1/4 by norm_num)
  have ht := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (show (0:ℝ) < 1/4 by norm_num)).bound
    (by norm_num : (0:ℝ)<1)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)).mul_left C) ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht] with q hq hlog
  have hqp : (0:ℝ) < q := by positivity
  have hq' := log_natCast_nonneg q
  have hℓ : log q ^ k ≤ (q:ℝ)^((1:ℝ)/4) := by
    simpa only [one_mul,Real.rpow_natCast,Real.norm_of_nonneg (by positivity : 0 ≤ log q ^ k),
      Real.norm_of_nonneg (by positivity : 0 ≤ (q:ℝ)^((1:ℝ)/4))] using hlog
  have he : 0 ≤ eulerSum w q := by
    apply sum_nonneg
    intro s hs
    exact div_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  rw [scale,Real.norm_of_nonneg (by positivity)]
  have hv := mul_le_mul (div_le_div_of_nonneg_right hℓ (by positivity : 0 ≤ (q:ℝ)^2))
    (h q hq) he (by positivity)
  refine hv.trans (le_of_eq ?_)
  rw [← rpow_natCast (q:ℝ) 2,← Real.rpow_sub hqp,mul_left_comm,← Real.rpow_add hqp,
    one_div ((q:ℝ)^(3/2:ℝ)),← Real.rpow_neg hqp.le]
  congr 2; norm_num

end

end NumberTheory.Counting
