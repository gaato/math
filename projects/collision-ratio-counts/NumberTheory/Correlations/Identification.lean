module

public import NumberTheory.Correlations.Increments

/-!
# The coefficient determines the nonnegative shift

At the largest prime where two shifts differ, the denominator of one
remaining contribution contains a strictly larger power of that prime.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Filter Topology Real PrimeSeries Distribution

/-- Smaller primes have a common denominator prime to q. -/
private theorem below {q : ℕ} (hq : q.Prime) (e : ℕ → ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, 1 < r ∧ r < q) :
    ∃ a b : ℕ, ¬q ∣ b ∧ ∑ r ∈ S, remaining r (e r) = a / (b:ℝ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,hq.not_dvd_one,by simp⟩
  | @insert r S hr ih =>
    obtain ⟨hl,hu⟩ := hs r (mem_insert_self _ _)
    obtain ⟨a,b,hb,he⟩ := ih (fun x hx => hs x (mem_insert_of_mem hx))
    let d := (r-1)^2*r^(e r+2)
    have hd : ¬ q ∣ d := by
      rw [show d = _ from rfl,hq.dvd_mul]
      rintro (h|h)
      · exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < r-1) (by omega) (hq.dvd_of_dvd_pow h)
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < r) hu (hq.dvd_of_dvd_pow h)
    have hn : 0 < b := Nat.pos_of_ne_zero (fun h => hb (h ▸ dvd_zero q))
    have ht : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero q))
    refine ⟨(r+1)*b+a*d,d*b,mt hq.dvd_mul.mp (not_or.mpr ⟨hd,hb⟩),?_⟩
    rw [sum_insert hr,he]
    change ((r+1:ℕ):ℝ)/(d:ℝ) + a / (b:ℝ) = _
    rw [Nat.cast_mul d b,Nat.cast_add ((r+1)*b) (a*d),Nat.cast_mul (r+1) b,Nat.cast_mul a d]
    field_simp

private theorem separate {q e f a b c d : ℕ} (hq : q.Prime) (hb : ¬q ∣ b) (hd : ¬q ∣ d)
    (hlt : e < f) :
    remaining q e + a / (b:ℝ) ≠ remaining q f + c / (d:ℝ) := by
  intro he
  have hn : 0 < b := Nat.pos_of_ne_zero (fun h => hb (h ▸ dvd_zero q))
  have ht : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero q))
  let m := (q-1)^2*q^(e+2)
  let k := q^(f-e)
  have hm : 0 < m := by
    have := hq.one_lt
    have h : 0 < q-1 := by omega
    unfold m
    positivity
  have hk : 0 < k := pow_pos hq.pos _
  have hf : (q-1)^2*q^(f+2) = m*k := by
    rw [show m = _ from rfl,show k = _ from rfl,mul_assoc,← pow_add,show e+2+(f-e) = f+2 by omega]
  unfold remaining at he
  rw [hf,Nat.cast_mul m k] at he
  change ((q+1:ℕ):ℝ) / m + a / (b:ℝ) = _ at he
  have hu : (q+1)*k*b*d + a*m*k*d = (q+1)*b*d + c*m*k*b := by
    field_simp at he
    exact_mod_cast (show ((q+1:ℕ):ℝ)*k*b*d + a*m*k*d =
        ((q+1:ℕ):ℝ)*b*d + c*m*k*b by linear_combination he)
  have hv : q ∣ k := dvd_pow_self q (by omega : f-e ≠ 0)
  have hdv : q ∣ (q+1)*k*b*d + a*m*k*d := dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _)
  rw [hu,Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _),
    hq.dvd_mul,hq.dvd_mul,Nat.dvd_add_right (dvd_refl q)] at hdv
  exact (not_or.mpr ⟨not_or.mpr ⟨hq.not_dvd_one,hb⟩,hd⟩) hdv

theorem coefficient_inj_pos {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : coefficient a = coefficient b) : a = b := by
  let S := a.primeFactors ∪ b.primeFactors
  have h₁ : a.primeFactors ⊆ S := subset_union_left
  have h₂ : b.primeFactors ⊆ S := subset_union_right
  have hp (r) (hr : r ∈ S) : r.Prime :=
    (mem_union.mp hr).elim (fun h => (Nat.mem_primeFactors.mp h).1)
      (fun h => (Nat.mem_primeFactors.mp h).1)
  have hu := coefficient_formula ha h₁
  rw [he,coefficient_formula hb h₂,sum_sub_distrib,sum_sub_distrib] at hu
  let T := S.filter fun r => a.factorization r ≠ b.factorization r
  have hv : ∑ r ∈ T, remaining r (a.factorization r) =
      ∑ r ∈ T, remaining r (b.factorization r) := by
    rw [← sub_eq_zero,← sum_sub_distrib]
    refine (sum_subset (filter_subset _ _) ?_).trans ?_
    · intro r hr ht
      have h := not_not.mp (fun hn => ht (mem_filter.mpr ⟨hr,hn⟩))
      simp [h]
    rw [sum_sub_distrib]
    linarith
  by_contra hab
  have ht : T.Nonempty := by
    by_contra hn
    apply hab
    apply Nat.eq_of_factorization_eq ha hb
    intro r
    by_cases hr : r ∈ S
    · exact not_not.mp (fun hf => hn ⟨r,mem_filter.mpr ⟨hr,hf⟩⟩)
    have hm : r ∉ a.factorization.support := by rw [Nat.support_factorization]; exact fun h => hr (h₁ h)
    have hn' : r ∉ b.factorization.support := by rw [Nat.support_factorization]; exact fun h => hr (h₂ h)
    rw [Finsupp.notMem_support_iff.mp hm,Finsupp.notMem_support_iff.mp hn']
  let q := T.max' ht
  have hmem : q ∈ T := max'_mem T ht
  obtain ⟨hq',hneq⟩ := mem_filter.mp hmem
  have hq := hp q hq'
  have hs : ∀ r ∈ T.erase q, 1 < r ∧ r < q := by
    intro r hr
    obtain ⟨hr',hr⟩ := mem_erase.mp hr
    exact ⟨(hp _ (mem_filter.mp hr).1).one_lt,lt_of_le_of_ne (le_max' T r hr) hr'⟩
  obtain ⟨u,v,hv',hx⟩ := below hq a.factorization _ hs
  obtain ⟨w,y,hy',hy⟩ := below hq b.factorization _ hs
  rw [← add_sum_erase T _ hmem,← add_sum_erase T (fun r => remaining r (b.factorization r)) hmem,
    hx,hy] at hv
  rcases lt_or_gt_of_ne hneq with h|h
  · exact separate hq hv' hy' h hv
  exact separate hq hy' hv' h hv.symm

theorem coefficient_mono {a b : ℕ} (h : a ∣ b) : coefficient a ≤ coefficient b := by
  refine hasSum_le (fun z => ?_) (pair_series a) (pair_series b)
  unfold entry
  split
  · refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
      (pairMass_pos _).le
    exact (by
      by_cases hv : (modulus z.1).gcd (modulus z.2) ∣ a
      · rw [bit_yes hv,bit_yes (hv.trans h)]
      rw [bit_no hv]
      exact bit_nonneg _)
  exact le_rfl

theorem coefficient_strict {a b : ℕ} (h : a ∣ b) (hne : a ≠ b) :
    coefficient a < coefficient b := by
  have ha : a ≠ 0 := fun hz => hne (hz.trans (Nat.eq_zero_of_zero_dvd (hz ▸ h)).symm)
  by_cases hb : b = 0
  · rw [hb]
    have hv := prime_increment Nat.prime_two ha
    have ht := gain_pos Nat.prime_two (a.factorization 2 + 1)
    exact lt_of_lt_of_le (by linarith : coefficient a < coefficient (2*a))
      (coefficient_mono (dvd_zero _))
  exact lt_of_le_of_ne (coefficient_mono h) (fun he => hne (coefficient_inj_pos ha hb he))

/-- A single limiting second-order statistic distinguishes all nonnegative shifts. -/
theorem coefficient_injective : Function.Injective coefficient := by
  intro a b he
  by_cases ha : a = 0
  · by_contra hn
    exact (coefficient_strict (ha ▸ dvd_zero b : b ∣ a) (Ne.symm hn)).ne he.symm
  by_cases hb : b = 0
  · exact False.elim ((coefficient_strict (hb ▸ dvd_zero a : a ∣ b) (hb ▸ ha)).ne he)
  exact coefficient_inj_pos ha hb he

end NumberTheory.Correlations
