module

public import NumberTheory.ValuationEquations.Levels
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Upper bounds and exact counts for two integer valuation equations
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

variable {p q : ℕ} {A B T U t u v : ℤ}

/-- Nonzero integer solutions to the two simultaneous equations. -/
def nodes (p q : ℕ) (A B T U : ℤ) :=
  {t : ℤ | t ≠ 0 ∧ A*t + (padicValInt p t : ℤ) = T ∧ B*t + (padicValInt q t : ℤ) = U}

/-- For a positive first weight, even the first equation bounds t.
This avoids imposing a coprimality condition on the two weights. -/
theorem nodes_finite (hp : p.Prime) (hA : 0 < A) (T U : ℤ) :
    (nodes p q A B T U).Finite := by
  refine (Set.finite_Icc (min 0 (2*T)) (max 0 T)).subset ?_
  rintro t ⟨ht,he,_⟩
  have hv := Int.natAbs_dvd_natAbs.mpr (padicValInt_dvd (p := p) t)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hv
  have h := (twice_le_pow hp.one_lt _).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ht) hv)
  rw [Set.mem_Icc]
  rcases ht.lt_or_gt with hn|hn
  · have := mul_le_mul_of_nonpos_right (show 1 ≤ A from hA) hn.le
    rw [one_mul] at this
    omega
  have := le_mul_of_one_le_left hn.le (show 1 ≤ A from hA)
  omega

private theorem jump {z : ℤ} (hp : p.Prime) (htu : t < u) (h₁ : z ≤ (padicValInt p t : ℤ))
    (h₂ : z ≤ (padicValInt p u : ℤ)) : z < u-t := by
  by_cases h : 0 ≤ z
  · have hd := dvd_sub ((pow_dvd_pow _ (show z.toNat ≤ padicValInt p u by omega)).trans
      (padicValInt_dvd u)) ((pow_dvd_pow _ (show z.toNat ≤ padicValInt p t by omega)).trans
      (padicValInt_dvd t))
    have he := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow,Int.natAbs_natCast] at he
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr htu.ne')) he
    have := Nat.lt_pow_self hp.one_lt (n := z.toNat)
    omega
  omega

/-- With opposite weights, each of the two adjacent gaps would have to
be strictly larger than the other. -/
theorem no_three (hp : p.Prime) (hq : q.Prime) (hA : 0 < A) (hB : B < 0)
    (ht : t ∈ nodes p q A B T U) (hu : u ∈ nodes p q A B T U)
    (hv : v ∈ nodes p q A B T U) (htu : t < u) (huv : u < v) : False := by
  obtain ⟨_,htp,htq⟩ := ht
  obtain ⟨_,hup,huq⟩ := hu
  obtain ⟨_,hvp,hvq⟩ := hv
  have h₁ : u-t ≤ A*u - A*t := by
    rw [← mul_sub]; exact le_mul_of_one_le_left (sub_nonneg.mpr htu.le) hA
  have h₂ : v-u ≤ A*v - A*u := by
    rw [← mul_sub]; exact le_mul_of_one_le_left (sub_nonneg.mpr huv.le) hA
  have h₃ : u-t ≤ B*t - B*u := by
    rw [← mul_sub,← neg_sub u t,← neg_mul_eq_mul_neg,← neg_mul]
    exact le_mul_of_one_le_left (sub_nonneg.mpr htu.le) (show 1 ≤ -B by omega)
  have h₄ : v-u ≤ B*u - B*v := by
    rw [← mul_sub,← neg_sub v u,← neg_mul_eq_mul_neg,← neg_mul]
    exact le_mul_of_one_le_left (sub_nonneg.mpr huv.le) (show 1 ≤ -B by omega)
  have hl := jump (z := v-u) hp htu (by omega) (by omega)
  have hr := jump (z := u-t) hq huv (by omega) (by omega)
  omega

theorem nodes_two (hp : p.Prime) (hq : q.Prime) (hA : 0 < A) (hB : B < 0)
    (T U : ℤ) : (nodes p q A B T U).ncard ≤ 2 := by
  by_contra! h
  have hf : (nodes p q A B T U).Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨t,u,v,ht,hu,hv,h₁,h₂,h₃⟩ := (Set.two_lt_ncard_iff hf).mp h
  rcases h₁.lt_or_gt with hh|hh
  · rcases h₃.lt_or_gt with hg|hg
    · exact no_three hp hq hA hB ht hu hv hh hg
    rcases h₂.lt_or_gt with hs|hs
    · exact no_three hp hq hA hB ht hv hu hs hg
    exact no_three hp hq hA hB hv ht hu hs hh
  rcases h₂.lt_or_gt with hg|hg
  · exact no_three hp hq hA hB hu ht hv hh hg
  rcases h₃.lt_or_gt with hs|hs
  · exact no_three hp hq hA hB hu hv ht hs hg
  exact no_three hp hq hA hB hv hu ht hs hh

private theorem crt_val {r n : ℕ} (hp : p.Prime)
    (h : n ≡ p^r [MOD p^(r+1)]) : n ≠ 0 ∧ padicValInt p (n:ℤ) = r := by
  have hd := (h.dvd_iff (pow_dvd_pow p (Nat.le_succ r))).mpr (dvd_refl _)
  have hn : ¬p^(r+1) ∣ n := by
    rw [h.dvd_iff (dvd_refl _),Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  have hv : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have ha := ((hp.pow_dvd_iff_le_factorization hv).mp hd)
  have hb := mt (hp.pow_dvd_iff_le_factorization hv).mpr hn
  rw [padicValInt.of_nat,← Nat.factorization_def _ hp]
  exact ⟨hv,by omega⟩

/-- Two consecutive indices with the required valuations in opposite order. -/
theorem consecutive {m n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : 0 < m) (hn : 0 < n) :
    ∃ t : ℤ, t ≠ 0 ∧ t+1 ≠ 0 ∧ padicValInt p t = m ∧ padicValInt q t = 0 ∧
      padicValInt p (t+1) = 0 ∧ padicValInt q (t+1) = n := by
  obtain ⟨t,ht,hu⟩ := Nat.chineseRemainder
    ((((Nat.coprime_primes hp hq).mpr hpq).pow_left (m+1)).pow_right (n+1)) (p^m) (q^n-1)
  have he := hu.add_right 1
  rw [Nat.sub_add_cancel (pow_pos hq.pos n)] at he
  obtain ⟨ht',hpt⟩ := crt_val hp ht
  obtain ⟨_,hqu⟩ := crt_val hq he
  have hd : p ∣ t := (ht.dvd_iff (dvd_pow_self _ (Nat.succ_ne_zero _))).mpr
    (dvd_pow_self _ hm.ne')
  have hd' : q ∣ t+1 := (he.dvd_iff (dvd_pow_self _ (Nat.succ_ne_zero _))).mpr
    (dvd_pow_self _ hn.ne')
  refine ⟨t,by exact_mod_cast ht',by omega,hpt,?_,?_,by exact_mod_cast hqu⟩
  · apply padicValInt.eq_zero_of_not_dvd
    intro h
    exact hq.not_dvd_one (by simpa using Nat.dvd_sub hd' (Int.natCast_dvd_natCast.mp h))
  apply padicValInt.eq_zero_of_not_dvd
  intro h
  have h' : p ∣ t+1 := by exact_mod_cast h
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub h' hd)

theorem opposite_attain (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hA : 0 < A) (hB : B < 0) :
    ∃ T U : ℤ, (nodes p q A B T U).ncard = 2 := by
  obtain ⟨t,ht,hu,hpt,hqt,hpu,hqu⟩ := consecutive hp hq hpq
    (show 0 < A.toNat by omega) (show 0 < (-B).toNat by omega)
  let T := A*(t+1)
  let U := B*t
  have he : t ∈ nodes p q A B T U := by
    refine ⟨ht,?_,?_⟩
    · unfold T; rw [mul_add,mul_one]; omega
    unfold U; omega
  have he' : t+1 ∈ nodes p q A B T U := by
    refine ⟨hu,?_,?_⟩
    · unfold T; omega
    unfold U; rw [mul_add,mul_one]; omega
  refine ⟨T,U,le_antisymm (nodes_two hp hq hA hB T U) ?_⟩
  rw [← Set.ncard_pair (show t ≠ t+1 by omega)]
  exact Set.ncard_le_ncard (Set.insert_subset he (Set.singleton_subset_iff.mpr he'))
    (nodes_finite hp hA _ _)

theorem opposite_spectrum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hA : 0 < A) (hB : B < 0) (k : ℕ) :
    (∃ T U : ℤ, (nodes p q A B T U).ncard = k) ↔ k ≤ 2 := by
  refine ⟨fun ⟨T,U,hk⟩ => hk ▸ nodes_two hp hq hA hB T U,fun hk => ?_⟩
  have h₁ (t : ℤ) (ht : 1 < t) : A < A*t := by
    simpa using mul_lt_mul_of_pos_left ht hA
  have h₂ (t : ℤ) (ht : t < 1) : B < B*t := by
    simpa using mul_lt_mul_of_neg_left ht hB
  match k with
  | 0 =>
    refine ⟨0,0,?_⟩
    have he : nodes p q A B 0 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro t ⟨ht,h₃,h₄⟩
      rcases ht.lt_or_gt with h'|h'
      · have := mul_pos_of_neg_of_neg hB h'; omega
      have := mul_pos hA h'; omega
    rw [he,Set.ncard_empty]
  | 1 =>
    refine ⟨A,B,?_⟩
    have he : nodes p q A B A B = {1} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨by simp [nodes],?_⟩
      rintro t ⟨_,ht,hu⟩
      rcases lt_trichotomy t 1 with h'|h'|h'
      · have := h₂ t h'; omega
      · exact h'
      have := h₁ t h'; omega
    rw [he,Set.ncard_singleton]
  | 2 => exact opposite_attain hp hq hpq hA hB
  | _+3 => omega

end NumberTheory.ValuationEquations
