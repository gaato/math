module

public import NumberTheory.Counting.Moments
public import NumberTheory.Counting.Smooth
public import NumberTheory.Reciprocals.Congruences

/-!
# Counting Giuga numbers and primary pseudoperfect numbers
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting

open Finset Real Filter Topology
open scoped Classical

variable {P : ℕ → Prop} {w : ℝ}

variable {x y : ℕ}

theorem completion (hu : x+y = 1) : UniqueCompletion (UnitFamily x y) where
  composite h := ⟨h.1,h.2.1⟩
  squarefree h := h.2.2.squarefree hu
  bound := by
    intro m p hm hp h
    exact (h.2.2.completion_bound hm hp hu).trans (by nlinarith)
  unique := by
    intro m p q hm hp hq h g
    have hs := (Nat.squarefree_mul_iff.mp (h.2.2.squarefree hu)).2.1
    have he : p ≡ q [MOD m] := by
      apply (squarefree_modEq hs).mpr
      intro r hr hd
      have hp' := h.2.2 r hr (dvd_mul_of_dvd_left hd p)
      have hq' := g.2.2 r hr (dvd_mul_of_dvd_left hd q)
      rw [Nat.mul_div_right_comm hd] at hp' hq'
      have hc : r.Coprime (m / r) := hr.coprime_iff_not_dvd.mpr
        (fun hdiv => Nat.squarefree_iff_prime_squarefree.mp hs r hr
          ((Nat.dvd_div_iff_mul_dvd hd).mp hdiv))
      exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) (hp'.trans hq'.symm))
    have := h.2.2.completion_bound hm hp hu
    have := g.2.2.completion_bound hm hq hu
    have := hp.two_le
    have := hq.two_le
    exact he.eq_of_abs_lt (by rw [abs_lt]; omega)

theorem giuga_moments (hw : 1 ≤ w) (k : ℕ) :
    Summable (({n | Giuga n} : Set ℕ).indicator (cost w k)) := by
  have he : UnitFamily 0 1 = Giuga := by ext; simp [UnitFamily,PrimeCongruences,Giuga]
  exact he ▸ (completion (by decide : 0+1 = 1)).moments hw k

theorem primary_moments (hw : 1 ≤ w) (k : ℕ) :
    Summable (({n | PrimaryPseudoperfect n} : Set ℕ).indicator (cost w k)) := by
  have h₁ := (completion (by decide : 1+0 = 1)).moments hw k
  refine Summable.of_norm_bounded_eventually_nat h₁ ?_
  filter_upwards [Filter.eventually_gt_atTop 2] with n hn
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => cost_nonneg hw _ _) _)]
  by_cases ht : PrimaryPseudoperfect n
  · have he : UnitFamily 1 0 n := by
      refine ⟨ht.1,fun hp => ?_,primary_congruences ht⟩
      have h := primary_congruences ht n hp (dvd_refl _)
      rw [Nat.div_self hp.pos,Nat.modEq_zero_iff_dvd] at h
      exact hn.not_ge (Nat.le_of_dvd (by decide) h)
    simp [ht,he]
  rw [Set.indicator_of_notMem (show n ∉ {n | PrimaryPseudoperfect n} from ht)]
  exact Set.indicator_nonneg (fun _ _ => cost_nonneg hw _ _) _

/-- The same estimate holds for either sign and is uniform over them. -/
theorem family_count {C : ℝ} (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℕ, x+y = 1 → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0 < n ∧ n ≤ N ∧ UnitFamily x y n) →
      (S.card:ℝ) ≤ N * exp (-(C*Rankin.rootLog N)) := by
  filter_upwards [Rankin.uniform hc] with N hN
  intro x y hu S h
  refine hN _ S ?_ h
  intro m p q hm hp hq _ _ h₁ h₂
  by_cases h : m = 1
  · subst m
    exact False.elim (h₁.2.1 (by simpa using hp))
  exact (completion hu).unique (by omega) hp hq h₁ h₂

def count (P : ℕ → Prop) (N : ℕ) := ((Ioc 0 N).filter P).card

private theorem tail_bound {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) (hs : N < n*n) (k : ℕ) :
    log N ^ (k+1) / (N:ℝ) ≤ 2^(k+1) * cost 1 (k+1) n := by
  have hv : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le hle
  have ht := log_le_log hp (show (N:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast (by rw [sq]; exact hs.le : N ≤ n^2))
  rw [log_pow,Nat.cast_ofNat] at ht
  rw [cost,one_pow,one_mul,← mul_div_assoc,← mul_pow]
  have hlog := pow_le_pow_left₀ (log_natCast_nonneg N) ht (k+1)
  exact div_le_div₀ ((pow_nonneg (log_natCast_nonneg N) _).trans hlog) hlog hv (by exact_mod_cast hle)

theorem count_bound (k N : ℕ) (h : Summable (({n | P n} : Set ℕ).indicator (cost 1 (k+1)))) :
    count P N * (log N ^ (k+1) / (N:ℝ)) ≤
      Nat.sqrt N * (log N ^ (k+1) / (N:ℝ)) +
      2^(k+1) * ∑' n, ({n | P n} : Set ℕ).indicator (cost 1 (k+1)) n := by
  let S := (Ioc 0 N).filter P
  let U := Ioc 0 (Nat.sqrt N)
  let f := ({n | P n} : Set ℕ).indicator (cost 1 (k+1))
  have hf (n : ℕ) : 0 ≤ f n :=
    Set.indicator_nonneg (fun _ _ => cost_nonneg le_rfl _ _) _
  have hh : (0:ℝ) ≤ log N ^ (k+1) / (N:ℝ) :=
    div_nonneg (pow_nonneg (log_natCast_nonneg N) _) (Nat.cast_nonneg N)
  rw [count,← nsmul_eq_mul,← sum_const,← sum_inter_add_sum_sdiff _ U]
  apply add_le_add
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card inter_subset_right).trans (by simp [U,Nat.card_Ioc]))) hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_le_tsum (S \ U)
    (fun _ _ => hf _)) (by positivity : (0:ℝ) ≤ 2^(k+1)))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hs,hu⟩ := mem_sdiff.mp hn
  obtain ⟨hn,hp⟩ := mem_filter.mp hs
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  have ht : N < n*n := lt_of_not_ge fun he => hu (mem_Ioc.mpr ⟨hl,Nat.le_sqrt.mpr he⟩)
  rw [Set.indicator_of_mem (show n ∈ {n | P n} from hp)]
  exact tail_bound hl hr ht k

theorem rare_of_moments (k : ℕ) (h : Summable (({n | P n} : Set ℕ).indicator (cost 1 (k+1)))) :
    Tendsto (fun N : ℕ => count P N * (log N ^ k / (N:ℝ))) atTop (𝓝 0) := by
  let A := 2^(k+1) * ∑' n, ({n | P n} : Set ℕ).indicator (cost 1 (k+1)) n
  have ht : Tendsto (fun N : ℕ => log N ^ ((k+1)*2) / (N:ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,Function.comp_def] using
      ((tendsto_pow_log_div_mul_add_atTop 1 0 ((k+1)*2) one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := (ht.sqrt.add_const A).div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (pow_nonneg (log_natCast_nonneg _) _) (Nat.cast_nonneg _))) ?_
  filter_upwards [eventually_gt_atTop 1] with N hn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  rw [Function.comp_apply,le_div_iff₀ (log_pos hn'),mul_assoc,div_mul_eq_mul_div,← pow_succ]
  refine (count_bound k N h).trans (add_le_add (le_sqrt_of_sq_le ?_) le_rfl)
  have hs : (Nat.sqrt N:ℝ)^2 ≤ N := by
    exact_mod_cast (by rw [sq]; exact Nat.sqrt_le _ : (Nat.sqrt N)^2 ≤ N)
  rw [mul_pow,div_pow,pow_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ (log N^(k+1))^2/(N:ℝ)^2)).trans (le_of_eq ?_)
  field_simp

theorem giuga_count (k : ℕ) :
    Tendsto (fun N : ℕ => count Giuga N * (log N ^ k / (N:ℝ))) atTop (𝓝 0) :=
  rare_of_moments k (giuga_moments le_rfl _)

theorem primary_count (k : ℕ) :
    Tendsto (fun N : ℕ => count PrimaryPseudoperfect N * (log N ^ k / (N:ℝ))) atTop (𝓝 0) :=
  rare_of_moments k (primary_moments le_rfl _)

end NumberTheory.Counting
