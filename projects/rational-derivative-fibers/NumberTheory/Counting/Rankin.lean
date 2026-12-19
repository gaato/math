module

public import NumberTheory.Counting.Product

/-!
# A finite Rankin bound for sets closed under prime power removal

The numerator and denominator of a reduced rational use different
exponents in the same estimate.
-/

@[expose] public section
namespace NumberTheory.Rankin

noncomputable section
open Finset Filter Real Topology
open scoped Classical

variable {P : ℕ → Prop} {e : ℕ → ℕ} {p n N : ℕ} {s : Finset ℕ} {δ : ℝ}

/-- The smallest block of a prime that we may remove within a family. -/
def Removes (P : ℕ → Prop) (e : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 < e p ∧ ∀ n, P n → p ∣ n → p^(e p) ∣ n ∧ P (n / p^(e p))

def supported (P : ℕ → Prop) (s : Finset ℕ) (N : ℕ) :=
  (Ioc 0 N).filter fun n : ℕ => P n ∧ n.primeFactors ⊆ s

def series (P : ℕ → Prop) (δ : ℝ) (s : Finset ℕ) (N : ℕ) :=
  ∑ n ∈ supported P s N, (n:ℝ)^(-δ)

/-- Logarithm of the factor 1/(1-exp(-x)), for positive x. -/
def loss (x : ℝ) := log (1 + 1/(exp x - 1))

theorem loss_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ loss x :=
  log_nonneg (le_add_of_nonneg_right (by have := sub_pos.mpr (one_lt_exp_iff.mpr hx); positivity))

theorem loss_le {x : ℝ} (hx : 0 < x) : loss x ≤ 1/(exp x-1) := by
  have he : 0 < exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  exact (log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(exp x-1))).trans (by linarith)

theorem loss_majorant {x : ℝ} (hx : 0 < x) : loss x ≤ 1/x :=
  (loss_le hx).trans (div_le_div_of_nonneg_left zero_le_one hx (by linarith [add_one_le_exp x]))

theorem series_insert (h : Removes P e) (hp : p.Prime) (s : Finset ℕ) (δ : ℝ) (N : ℕ) :
    series P δ (insert p s) N ≤ series P δ s N +
      ((p^e p:ℕ):ℝ)^(-δ) * series P δ (insert p s) N := by
  let T := supported P (insert p s) N
  have hh : ∀ n ∈ T.filter (p ∣ ·), p^(e p) ∣ n ∧ P (n / p^(e p)) := fun n hn =>
    (h p hp).2 _ (mem_filter.mp (mem_filter.mp hn).1).2.1 (mem_filter.mp hn).2
  have hsub : T.filter (fun n => ¬p ∣ n) ⊆ supported P s N := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn,he,hs⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn,he,fun q hq => (mem_insert.mp (hs hq)).resolve_left ?_⟩
    rintro rfl
    exact hd (Nat.dvd_of_mem_primeFactors hq)
  unfold series
  conv_lhs => rw [← sum_filter_add_sum_filter_not T (p ∣ ·),add_comm]
  rw [mul_sum]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine sum_le_sum_of_injOn (·/(p^e p)) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb he
    exact (Nat.div_mul_cancel (hh a ha).1).symm.trans
      ((congrArg (·*p^e p) he).trans (Nat.div_mul_cancel (hh b hb).1))
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    obtain ⟨hd,hP⟩ := hh n hn
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd)
      (pow_pos hp.pos _),(Nat.div_le_self _ _).trans hu⟩,hP,?_⟩
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hl.ne').trans
      (mem_filter.mp (mem_filter.mp hn).1).2.2
  intro n hn
  rw [← mul_rpow (by positivity) (by positivity),← Nat.cast_mul,Nat.mul_div_cancel' (hh n hn).1]

theorem remove_estimate {x a b : ℝ} (hx : 0 < x) (ha : a ≤ b + exp (-x) * a) :
    a ≤ exp (loss x) * b := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [loss,exp_log (by positivity)]
  rw [exp_neg,inv_mul_eq_div] at ha
  field_simp at ha ⊢
  linarith

theorem series_bound (h : Removes P e) (hs : PrimeSet s) (hd : 0 < δ) (N : ℕ) :
    series P δ s N ≤ exp (∑ p ∈ s, loss (e p * log p * δ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have hsub : supported P ∅ N ⊆ {1} := by
      intro n hn
      obtain ⟨hn,_,hh⟩ := mem_filter.mp hn
      rw [mem_singleton]
      by_contra h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      exact notMem_empty p (hh (Nat.mem_primeFactors.mpr ⟨hp,hd,(mem_Ioc.mp hn).1.ne'⟩))
    simpa [series] using sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)^(-δ)) hsub
      (fun _ _ _ => by positivity)
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self ..)
    have ht : PrimeSet s := fun r h => hs r (mem_insert_of_mem h)
    have hl := log_pos (show (1:ℝ) < p by exact_mod_cast hpr.one_lt)
    have hp0 := hpr.pos
    have he := (h p hpr).1
    have hi := series_insert h hpr s δ N
    rw [rpow_def_of_pos (by positivity),Nat.cast_pow,log_pow,mul_neg] at hi
    rw [sum_insert hp,exp_add]
    exact (remove_estimate (by positivity) hi).trans
      (mul_le_mul_of_nonneg_left (ih ht) (exp_pos _).le)

/-- The estimate also holds for arbitrary finite subsets of this family. -/
theorem card_bound (h : Removes P e) (hs : PrimeSet s) (hd : 0 < δ) (hN : 0 < N)
    {S : Finset ℕ} (hS : S ⊆ supported P s N) :
    (S.card:ℝ) ≤ exp (log N * δ + ∑ p ∈ s, loss (e p * log p * δ)) := by
  rw [exp_add,← rpow_def_of_pos (by positivity),← div_le_iff₀' (by positivity)]
  rw [div_eq_mul_inv,← rpow_neg (by positivity),← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (series_bound h hs hd N)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS
    (f := fun i : ℕ => (i:ℝ)^(-δ)) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp (hS hi)).1
  exact rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hu) (by linarith)

end

end NumberTheory.Rankin
