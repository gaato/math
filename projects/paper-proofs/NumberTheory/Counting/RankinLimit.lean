module

public import NumberTheory.Counting.Rankin

/-!
# Sharpness of the finite Rankin product

If a family contains one and is closed under both removal and multiplication
by its prime blocks, its partial Dirichlet sums with a fixed prime support
increase to the product. No infinite product or unique parameterization of
the ambient family is needed.
-/

@[expose] public section
namespace NumberTheory.Rankin

noncomputable section
open Finset Filter Real Topology
open scoped Classical

variable {P : ℕ → Prop} {e : ℕ → ℕ} {p : ℕ} {s : Finset ℕ} {δ : ℝ}

def Inserts (P : ℕ → Prop) (e : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n, P n → P (p ^ e p * n)

private theorem series_extend (h : Inserts P e) (hp : p.Prime) (he : 0 < e p)
    (hs : p ∉ s) (δ : ℝ) (N : ℕ) :
    series P δ s N + ((p ^ e p : ℕ) : ℝ) ^ (-δ) * series P δ (insert p s) N ≤
      series P δ (insert p s) (p ^ e p * N) := by
  let T := supported P (insert p s) (p ^ e p * N)
  have hb := pow_pos hp.pos (e p)
  have hsub : supported P s N ⊆ T.filter (fun n => ¬p ∣ n) := by
    intro n hn
    obtain ⟨hn,hP,ht⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (Nat.le_mul_of_pos_left _ hb)⟩,
      hP,ht.trans (subset_insert ..)⟩,fun hd =>
        hs (ht (Nat.mem_primeFactors.mpr ⟨hp,hd,hl.ne'⟩))⟩
  unfold series
  conv_rhs => rw [← sum_filter_add_sum_filter_not T (p ∣ ·),add_comm]
  rw [mul_sum]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine sum_le_sum_of_injOn (p ^ e p * ·) (fun _ _ _ _ h => Nat.mul_left_cancel hb h)
    ?_ ?_ (fun _ _ _ => by positivity)
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hP,ht⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hb hl,
      Nat.mul_le_mul_left _ hu⟩,h p hp _ hP,?_⟩,dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _⟩
    rw [Nat.primeFactors_mul hb.ne' hl.ne', Nat.primeFactors_prime_pow he.ne' hp]
    exact union_subset (singleton_subset_iff.mpr (mem_insert_self ..)) ht
  · intro n _
    rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity)]

private theorem series_mono (P : ℕ → Prop) (δ : ℝ) (s : Finset ℕ) :
    Monotone (series P δ s) := by
  intro N M h
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right h))
    (fun _ _ _ => by positivity)

private theorem series_bdd (h : Removes P e) (hs : PrimeSet s) (hd : 0 < δ) :
    BddAbove (Set.range (series P δ s)) := by
  refine ⟨exp (∑ p ∈ s, loss (e p * log p * δ)),?_⟩
  rintro _ ⟨N,rfl⟩
  exact series_bound h hs hd N

private theorem series_sup (h : Removes P e) (hi : Inserts P e) (h1 : P 1)
    (hs : PrimeSet s) (hd : 0 < δ) :
    exp (∑ p ∈ s, loss (e p * log p * δ)) ≤ ⨆ N, series P δ s N := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, exp_zero]
    refine le_trans ?_ (le_ciSup (series_bdd h hs hd) 1)
    have hmem : 1 ∈ supported P ∅ 1 := by simp [supported,h1]
    simpa [series] using single_le_sum (f := fun n : ℕ => (n : ℝ)^(-δ))
      (fun _ _ => by positivity) hmem
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self ..)
    have ht : PrimeSet s := fun r hr => hs r (mem_insert_of_mem hr)
    have hl := log_pos (show (1:ℝ) < p by exact_mod_cast hpr.one_lt)
    have hp0 := hpr.pos
    have he := (h p hpr).1
    have bs := series_bdd h hs hd
    have hlim := (tendsto_atTop_ciSup (series_mono ..) (series_bdd h ht hd)).add
      ((tendsto_atTop_ciSup (series_mono ..) bs).const_mul (((p ^ e p : ℕ) : ℝ) ^ (-δ)))
    have hu := le_of_tendsto hlim (b := ⨆ N, series P δ (insert p s) N) (Eventually.of_forall
      fun N => (series_extend hi hpr he hp δ N).trans (le_ciSup bs _))
    rw [rpow_def_of_pos (by positivity),Nat.cast_pow,log_pow,mul_neg,exp_neg,inv_mul_eq_div] at hu
    rw [sum_insert hp,exp_add]
    refine (mul_le_mul_of_nonneg_left (ih ht) (exp_pos _).le).trans ?_
    have hx := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < e p * log p * δ))
    rw [loss,exp_log (by positivity)]
    field_simp at hu ⊢
    linarith

theorem series_limit (h : Removes P e) (hi : Inserts P e) (h1 : P 1)
    (hs : PrimeSet s) (hd : 0 < δ) :
    Tendsto (series P δ s) atTop (𝓝 (exp (∑ p ∈ s, loss (e p * log p * δ)))) := by
  rw [le_antisymm (series_sup h hi h1 hs hd) (ciSup_le (series_bound h hs hd))]
  exact tendsto_atTop_ciSup (series_mono ..) (series_bdd h hs hd)

end
end NumberTheory.Rankin
