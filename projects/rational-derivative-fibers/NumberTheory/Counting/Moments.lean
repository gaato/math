module

public import NumberTheory.Counting.Product
public import NumberTheory.Counting.Encoding

/-!
# Logarithmic moments of families with unique prime completion
-/

@[expose] public section
namespace NumberTheory.Counting

noncomputable section
open Finset Filter Topology Real

def cost (w : ℝ) (k n : ℕ) := w^n.primeFactors.card * log n ^ k / (n:ℝ)

def allowance (w : ℝ) (k : ℕ) (z : Code) :=
  scale k z.1 * ((2*w)^z.2.card / ∏ r ∈ z.2, (r:ℝ))

variable {n q k : ℕ} {s : Finset ℕ} {w C : ℝ}

theorem cost_nonneg (hw : 1 ≤ w) (k n : ℕ) : 0 ≤ cost w k n := by
  have := log_natCast_nonneg n
  unfold cost
  positivity

theorem allowance_nonneg (hw : 1 ≤ w) (k : ℕ) (z : Code) : 0 ≤ allowance w k z := by
  have := log_natCast_nonneg z.1
  have : 0 ≤ ∏ r ∈ z.2, (r:ℝ) := prod_nonneg fun _ _ => by positivity
  unfold allowance scale
  positivity

theorem polynomial_cost (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, (↑(j+1:ℕ)*3:ℝ)^k ≤ C * 2^j := by
  obtain ⟨C,hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).bddAbove_range
  refine ⟨(|C|+1)*2*3^k,by positivity,fun j => ?_⟩
  have h : (↑(j+1:ℕ):ℝ)^k / 2^(j+1) ≤ C := hC (Set.mem_range_self _)
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(j+1))).mp
    (h.trans (show C ≤ |C|+1 by linarith [le_abs_self C]))
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 3^k)).trans ?_
  exact le_of_eq (by ring)

theorem Encodes.cost_le (h : Encodes n ⟨q,s⟩) (hw : 1 ≤ w)
    (hC : ∀ j : ℕ, (↑(j+1:ℕ)*3:ℝ)^k ≤ C * 2^j) :
    cost w k n ≤ (w^2*C) * allowance w k ⟨q,s⟩ := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from h.1.pos)
  have hs : 0 < ∏ r ∈ s, (r:ℝ) := prod_pos fun r hr => by exact_mod_cast (h.primes r hr).pos
  have hl : (q:ℝ)^2 * (∏ r ∈ s, (r:ℝ)) ≤ n := by rw [← Nat.cast_prod]; exact_mod_cast h.lower
  have hn := lt_of_lt_of_le (by positivity) hl
  have hlog := log_le_log hn (show (n:ℝ) ≤ (q:ℝ)^((s.card+1)*3:ℕ) by exact_mod_cast h.upper)
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
  have hl' := pow_le_pow_left₀ (log_natCast_nonneg n) hlog k
  rw [mul_pow] at hl'
  have h₁ := hl'.trans (mul_le_mul_of_nonneg_right (hC s.card)
    (pow_nonneg (log_natCast_nonneg q) k))
  have h₂ := mul_le_mul (pow_le_pow_right₀ hw h.count) h₁
    (pow_nonneg (log_natCast_nonneg n) k) (by positivity)
  have hn0 := log_natCast_nonneg n
  refine (div_le_div₀ (le_trans (by positivity) h₂) h₂ (by positivity) hl).trans (le_of_eq ?_)
  simp only [allowance,scale]
  field_simp
  ring

theorem sum_allowance (hw : 1 ≤ w) (k : ℕ) (s : Finset ℕ) :
    (∑ z ∈ s.sigma (fun q => (primesBelow q).powerset), allowance w k z) ≤
      ∑' q, scale k q * eulerSum (2*w) q := by
  rw [sum_sigma]
  have h : ∀ q, (∑ s ∈ (primesBelow q).powerset, allowance w k ⟨q,s⟩) =
      scale k q * eulerSum (2*w) q := fun q => by rw [eulerSum,mul_sum]; rfl
  simp_rw [h]
  refine (sum_product (by positivity) k).sum_le_tsum _ fun q _ => ?_
  rw [← h]
  exact sum_nonneg fun _ _ => allowance_nonneg hw _ _

variable {P : ℕ → Prop}

theorem UniqueCompletion.moments (h : UniqueCompletion P) (hw : 1 ≤ w) (k : ℕ) :
    Summable (({n | P n} : Set ℕ).indicator (cost w k)) := by
  classical
  obtain ⟨C,hC,hb⟩ := polynomial_cost k
  have hp : 0 ≤ w^2*C := by positivity
  refine summable_of_sum_le (c := (w^2*C)*(∑' q, scale k q * eulerSum (2*w) q))
    (fun n => Set.indicator_nonneg (fun _ _ => cost_nonneg hw _ _) _) ?_
  intro U
  rw [sum_indicator_eq_sum_filter]
  let T := U.filter P
  have he : ∀ n ∈ T, ∃ z, Encodes n z := fun n hn => h.encode (mem_filter.mp hn).2
  choose! e he' using he
  let R := T.image fun n => (e n).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_allowance hw k R) hp)
  rw [mul_sum]
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun _ _ _ => mul_nonneg hp (allowance_nonneg hw _ _))
  · intro x hx y hy hxy
    exact h.decode (mem_filter.mp hx).2 (mem_filter.mp hy).2 (he' x hx) (hxy.symm ▸ he' y hy)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_powerset.mpr (he' x hx).2.1⟩
  intro n hn
  exact (he' n hn).cost_le hw hb

end

end NumberTheory.Counting
