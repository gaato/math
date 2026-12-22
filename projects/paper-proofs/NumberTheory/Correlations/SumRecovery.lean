module

public import NumberTheory.Correlations.Increments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering prime exponents from sums of correlations

In a sum of k correlations at positive shifts, each prime q ≥ k reveals
the unordered multiset of the k valuations. The largest prime comes first.
The contribution from smaller primes has denominator prime to q. At q
we can therefore read a sum of k powers modulo a larger power of q.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset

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

private theorem align {q e m : ℕ} (hq : q.Prime) (he : e ≤ m) :
    remaining q e = ((q+1:ℕ):ℝ) * ↑(q^(m-e):ℕ) / ↑((q-1)^2*q^(m+2):ℕ) := by
  have hs : (q-1)^2*q^(m+2) = (q-1)^2*q^(e+2)*q^(m-e) := by
    rw [mul_assoc,← pow_add,show e+2+(m-e) = m+2 by omega]
  have hp := hq.pos
  rw [remaining,hs,Nat.cast_mul _ (q^(m-e))]
  exact (mul_div_mul_right _ _ (by positivity : ((q^(m-e) : ℕ) : ℝ) ≠ 0)).symm

private theorem small_residues {q m u v a b c d : ℕ} (hq : q.Prime)
    (hb : ¬q ∣ b) (hd : ¬q ∣ d) (hu : u < q^(m+2)) (hv : v < q^(m+2))
    (h : ((q+1:ℕ):ℝ) * u / ↑((q-1)^2*q^(m+2):ℕ) + a/(b:ℝ) =
      ((q+1:ℕ):ℝ) * v / ↑((q-1)^2*q^(m+2):ℕ) + c/(d:ℝ)) :
    u = v := by
  let D := (q-1)^2*q^(m+2)
  let B := (q+1)*b*d
  have hn : 0 < b := Nat.pos_of_ne_zero (fun h => hb (h ▸ dvd_zero q))
  have ht : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero q))
  have hD : 0 < D := by
    have := hq.one_lt
    have h : 0 < q-1 := by omega
    unfold D
    positivity
  have hB : q.Coprime B := by
    rw [hq.coprime_iff_not_dvd]
    unfold B
    rw [hq.dvd_mul,hq.dvd_mul,Nat.dvd_add_right (dvd_refl q)]
    exact not_or.mpr ⟨not_or.mpr ⟨hq.not_dvd_one,hb⟩,hd⟩
  have he : u*B + a*d*D = v*B + c*b*D := by
    change ((q+1:ℕ):ℝ)*u/D + a/(b:ℝ) = ((q+1:ℕ):ℝ)*v/D + c/(d:ℝ) at h
    field_simp at h
    unfold B
    exact_mod_cast (show (u:ℝ)*(((q+1:ℕ):ℝ)*b*d) + a*d*D =
        v*(((q+1:ℕ):ℝ)*b*d) + c*b*D by linear_combination h)
  apply Nat.ModEq.eq_of_lt_of_lt _ hu hv
  apply Nat.ModEq.cancel_right_of_coprime (hB.pow_left (m+2))
  have aux (x y : ℕ) : x + y*D ≡ x [MOD q^(m+2)] := by
    have hy : y*D ≡ 0 [MOD q^(m+2)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
    simpa using (Nat.ModEq.refl x).add hy
  exact (aux _ (a*d)).symm.trans (he ▸ aux (v*B) (c*b))

private def digits (q m : ℕ) (s : Multiset ℕ) := (s.map fun e => q^(m-e)).sum

private theorem digits_le {q m j : ℕ} {s : Multiset ℕ} (hq : q.Prime)
    (h : ∀ x ∈ s, j ≤ x) : digits q m s ≤ s.card * q^(m-j) := by
  have hl := (s.map fun e => q^(m-e)).sum_le_card_nsmul (q^(m-j)) (by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hn
    exact (pow_right_strictMono₀ hq.one_lt).monotone (Nat.sub_le_sub_left (h _ hx) m))
  simpa only [digits,Multiset.card_map,smul_eq_mul] using hl

/-- If the smallest exponents differ, the largest summand on one side
already dominates the other sum. At equality of the cardinal and base,
there is at least one more positive term. -/
private theorem digits_lt {q m i j : ℕ} {s t : Multiset ℕ} (hq : q.Prime)
    (hk : t.card = (i ::ₘ s).card) (h : t.card ≤ q) (hij : i < j) (hjm : j ≤ m)
    (ht : ∀ x ∈ t, j ≤ x) : digits q m t < digits q m (i ::ₘ s) := by
  have hle := digits_le (m := m) hq ht
  have hs : q * q^(m-j) ≤ q^(m-i) := by
    rw [← pow_succ']
    exact (pow_right_strictMono₀ hq.one_lt).monotone (by omega)
  change _ < ((i ::ₘ s).map fun e => q^(m-e)).sum
  rw [Multiset.map_cons,Multiset.sum_cons]
  by_cases he : s = 0
  · rw [Multiset.card_cons,he,Multiset.card_zero] at hk
    rw [hk,zero_add,one_mul] at hle
    exact lt_add_of_lt_of_nonneg (hle.trans_lt ((pow_right_strictMono₀ hq.one_lt)
      (by omega : m-j < m-i))) (Nat.zero_le _)
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero he
  have hpos : 0 < (s.map fun e => q^(m-e)).sum := lt_of_lt_of_le (pow_pos hq.pos (m-x))
    (Multiset.le_sum_of_mem ((Multiset.mem_map (f := fun e => q^(m-e))).mpr
      ⟨_,hx,rfl⟩))
  exact lt_of_le_of_lt (hle.trans ((Nat.mul_le_mul_right _ h).trans hs))
    (Nat.lt_add_of_pos_right hpos)

private theorem pop_min {s : Multiset ℕ} (hne : s ≠ 0) :
    ∃ i t, s = i ::ₘ t ∧ ∀ x ∈ s, i ≤ x := by
  obtain ⟨i,hi,hl⟩ := exists_min_image s.toFinset id (Multiset.toFinset_nonempty.mpr hne)
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hi)
  exact ⟨i,t,ht,fun x hx => hl x (Multiset.mem_toFinset.mpr hx)⟩

private theorem digits_unique {q m k : ℕ} (hq : q.Prime) (hk : k ≤ q)
    {s t : Multiset ℕ} (hs : s.card = k) (ht : t.card = k)
    (hsm : ∀ x ∈ s, x ≤ m) (htm : ∀ x ∈ t, x ≤ m)
    (he : digits q m s = digits q m t) : s = t := by
  induction k generalizing s t with
  | zero => rw [Multiset.card_eq_zero.mp hs,Multiset.card_eq_zero.mp ht]
  | succ k ih =>
    obtain ⟨i,s,rfl,hmin⟩ := pop_min (s := s) (Multiset.card_pos.mp (by omega))
    obtain ⟨j,t,rfl,hmin'⟩ := pop_min (s := t) (Multiset.card_pos.mp (by omega))
    have hi : i ≤ m := hsm i (Multiset.mem_cons_self ..)
    have hj : j ≤ m := htm j (Multiset.mem_cons_self ..)
    rcases lt_trichotomy i j with h|rfl|h
    · exact False.elim ((digits_lt hq (ht.trans hs.symm) (ht.trans_le hk) h hj hmin').ne he.symm)
    · rw [Multiset.card_cons,Nat.succ.injEq] at hs ht
      simp only [digits,Multiset.map_cons,Multiset.sum_cons,add_right_inj] at he
      rw [ih (by omega) hs ht (fun x hx => hsm x (Multiset.mem_cons_of_mem hx))
        (fun x hx => htm x (Multiset.mem_cons_of_mem hx)) he]
    · exact False.elim ((digits_lt hq (hs.trans ht.symm) (hs.trans_le hk) h hi hmin).ne he)

private def localSum (q : ℕ) (s : Multiset ℕ) := (s.map (remaining q)).sum

private theorem align_sum {q m : ℕ} (hq : q.Prime)
    {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≤ m) :
    localSum q s = ((q+1:ℕ):ℝ)*↑(digits q m s)/↑((q-1)^2*q^(m+2):ℕ) := by
  induction s using Multiset.induction_on with
  | empty => simp [localSum,digits]
  | cons x s ih =>
    have h := align hq (hs x (Multiset.mem_cons_self ..))
    have hi := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    unfold localSum digits at hi ⊢
    rw [Multiset.map_cons,Multiset.sum_cons,h,hi,← add_div,← mul_add,
      Multiset.map_cons,Multiset.sum_cons,Nat.cast_add (q^(m-x))]

private theorem digits_small {q : ℕ} (hq : q.Prime) {s : Multiset ℕ}
    (h : s.card ≤ q) (m : ℕ) : digits q m s < q^(m+2) := by
  have hl := digits_le (s := s) (m := m) (j := 0) hq (fun _ _ => Nat.zero_le _)
  rw [Nat.sub_zero] at hl
  refine lt_of_le_of_lt (hl.trans (Nat.mul_le_mul_right _ h)) ?_
  rw [← pow_succ']
  exact pow_right_strictMono₀ hq.one_lt (by omega)

private theorem separate_sum {q a b c d : ℕ} (hq : q.Prime)
    (hb : ¬q ∣ b) (hd : ¬q ∣ d) {s t : Multiset ℕ} (hc : s.card = t.card)
    (hk : s.card ≤ q) (he : localSum q s + a / (b:ℝ) = localSum q t + c / (d:ℝ)) :
    s = t := by
  let m := (s.toFinset ∪ t.toFinset).sup id
  have hs (x) (hx : x ∈ s) : x ≤ m :=
    Finset.le_sup (f := id) (mem_union_left _ (Multiset.mem_toFinset.mpr hx))
  have ht (x) (hx : x ∈ t) : x ≤ m :=
    Finset.le_sup (f := id) (mem_union_right _ (Multiset.mem_toFinset.mpr hx))
  rw [align_sum hq hs,align_sum hq ht] at he
  exact digits_unique hq hk rfl hc.symm hs ht
    (small_residues hq hb hd (digits_small hq hk _) (digits_small hq (hc ▸ hk) _) he)

/-- All exponents of p in the shifts, including zero, with multiplicity. -/
def exponents (A : Multiset ℕ) (p : ℕ) := A.map (fun x => x.factorization p)

private def contribution (A : Multiset ℕ) (p : ℕ) := localSum p (exponents A p)

private theorem contribution_below {q : ℕ} (hq : q.Prime) (A : Multiset ℕ)
    (S : Finset ℕ) (hs : ∀ r ∈ S, 1 < r ∧ r < q) :
    ∃ a b : ℕ, ¬q ∣ b ∧ ∑ r ∈ S, contribution A r = a / (b:ℝ) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,1,hq.not_dvd_one,by simp [contribution,localSum,exponents]⟩
  | cons x A ih =>
    obtain ⟨a,b,hb,he⟩ := below hq x.factorization S hs
    obtain ⟨c,d,hd,hf⟩ := ih
    have hn : 0 < b := Nat.pos_of_ne_zero (fun h => hb (h ▸ dvd_zero q))
    have ht : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero q))
    refine ⟨a*d+c*b,b*d,mt hq.dvd_mul.mp (not_or.mpr ⟨hb,hd⟩),?_⟩
    simp only [contribution,exponents,localSum,Multiset.map_cons,
      Multiset.sum_cons,sum_add_distrib,he,Nat.cast_mul,Nat.cast_add] at hf ⊢
    rw [hf]
    field_simp

private theorem contribution_eq {A B : Multiset ℕ} (hc : A.card = B.card)
    {S : Finset ℕ} (hp : ∀ r ∈ S, r.Prime)
    (he : ∑ r ∈ S, contribution A r = ∑ r ∈ S, contribution B r) :
    ∀ r ∈ S, A.card ≤ r → exponents A r = exponents B r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r hr hk
    let q := S.max' ⟨r,hr⟩
    have hq : q ∈ S := max'_mem ..
    have hpr := hp q hq
    have hs : ∀ r ∈ S.erase q, 1 < r ∧ r < q := by
      intro t ht
      obtain ⟨hn,hm⟩ := mem_erase.mp ht
      exact ⟨(hp _ hm).one_lt,lt_of_le_of_ne (le_max' _ _ hm) hn⟩
    obtain ⟨a,b,hb,hx⟩ := contribution_below hpr A _ hs
    obtain ⟨c,d,hd,hy⟩ := contribution_below hpr B _ hs
    rw [← add_sum_erase S _ hq,← add_sum_erase S (contribution B) hq,hx,hy] at he
    have heq : exponents A q = exponents B q :=
      separate_sum hpr hb hd (by simpa [exponents] using hc)
        (by simpa [exponents] using hk.trans (le_max' S r hr)) he
    by_cases h : r = q
    · exact h ▸ heq
    have he' : contribution A q = contribution B q := by rw [contribution,contribution,heq]
    rw [he'] at he
    exact ih (S.erase q) (erase_ssubset hq) (fun t ht => hp _ (mem_of_mem_erase ht))
      (hx.trans ((add_left_cancel he).trans hy.symm)) r (mem_erase.mpr ⟨h,hr⟩) hk

private def primesOf (A : Multiset ℕ) := A.toFinset.biUnion Nat.primeFactors

private theorem prime_of_mem {A : Multiset ℕ} {p : ℕ} (hp : p ∈ primesOf A) : p.Prime := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp h).1

private theorem sum_formula {A : Multiset ℕ} (ha : 0 ∉ A)
    {S : Finset ℕ} (hs : primesOf A ⊆ S) :
    (A.map coefficient).sum =
      A.card * (coefficient 1 + ∑ p ∈ S, remaining p 0) - ∑ p ∈ S, contribution A p := by
  induction A using Multiset.induction_on with
  | empty => simp [contribution,localSum,exponents]
  | cons x A ih =>
    simp only [Multiset.mem_cons,not_or] at ha
    simp only [primesOf,Multiset.toFinset_cons,biUnion_insert,union_subset_iff] at hs
    have hf := coefficient_formula (Ne.symm ha.1) hs.1
    rw [sum_sub_distrib] at hf
    rw [Multiset.map_cons,Multiset.sum_cons,ih ha.2 hs.2,Multiset.card_cons]
    simp only [contribution,exponents,localSum,Multiset.map_cons,Multiset.sum_cons,
      sum_add_distrib,Nat.cast_add,Nat.cast_one]
    linarith

/-- A sum of k correlations determines the k valuations, including zeros
and repetitions, at every prime at least k. Smaller primes may divide the
shifts and need not be specified in advance. -/
theorem coefficient_exponents {A B : Multiset ℕ} (ha : 0 ∉ A) (hb : 0 ∉ B)
    (hc : A.card = B.card) (he : (A.map coefficient).sum = (B.map coefficient).sum)
    {p : ℕ} (hp : p.Prime) (hk : A.card ≤ p) : exponents A p = exponents B p := by
  let S := insert p (primesOf A ∪ primesOf B)
  have hs (r) (hr : r ∈ S) : r.Prime := by
    rcases mem_insert.mp hr with rfl|h
    · exact hp
    exact (mem_union.mp h).elim prime_of_mem prime_of_mem
  have hsub : primesOf A ∪ primesOf B ⊆ S := subset_insert ..
  rw [sum_formula ha (subset_union_left.trans hsub),
    sum_formula hb (subset_union_right.trans hsub),hc,sub_right_inj] at he
  exact contribution_eq hc hs he p (mem_insert_self ..) hk

/-- Once the exponents at primes below the length agree, equality of
sums is equivalent to equality of all the valuation multisets. -/
theorem coefficient_sum_iff {A B : Multiset ℕ} (ha : 0 ∉ A) (hb : 0 ∉ B)
    (hc : A.card = B.card)
    (low : ∀ p : ℕ, p.Prime → p < A.card → exponents A p = exponents B p) :
    (A.map coefficient).sum = (B.map coefficient).sum ↔
      ∀ p : ℕ, p.Prime → exponents A p = exponents B p := by
  constructor
  · exact fun he p hp => (lt_or_ge p A.card).elim (low p hp)
      (coefficient_exponents ha hb hc he hp)
  · intro h
    let S := primesOf A ∪ primesOf B
    rw [sum_formula ha (show primesOf A ⊆ S from subset_union_left),
      sum_formula hb (show primesOf B ⊆ S from subset_union_right),hc]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [contribution,contribution,h p ((mem_union.mp hp).elim prime_of_mem prime_of_mem)]

variable {a p q : ℕ}

private theorem power_at (ha : IsPrimePow a) (hp : p.Prime)
    (h : a.factorization p ≠ 0) : a = p ^ a.factorization p := by
  obtain ⟨q,i,hq,_,rfl⟩ := (isPrimePow_nat_iff a).mp ha
  have hd : p ∣ q^i := by
    by_contra hh
    exact h (Nat.factorization_eq_zero_of_not_dvd hh)
  have he := ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
  subst q
  rw [hp.factorization_pow,Finsupp.single_eq_same]

/-- In a k-term sum on prime powers, bases at least k allow unique
recovery even against competitors with smaller bases. -/
theorem power_sum_injective {A B : Multiset ℕ}
    (ha : ∀ a ∈ A, IsPrimePow a) (hb : ∀ b ∈ B, IsPrimePow b)
    (hk : ∀ a ∈ A, ∀ p ∈ a.primeFactors, A.card ≤ p) (hc : A.card = B.card)
    (he : (A.map coefficient).sum = (B.map coefficient).sum) : A = B := by
  induction A using Multiset.induction_on generalizing B with
  | empty => exact (Multiset.card_eq_zero.mp hc.symm).symm
  | cons a A ih =>
    have h := ha a (Multiset.mem_cons_self ..)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.one_lt.ne'
    have hp' : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,h.ne_zero⟩
    have hu : a.factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff,Nat.support_factorization]
    have heq := coefficient_exponents (fun hx => (ha 0 hx).ne_zero rfl)
      (fun hx => (hb 0 hx).ne_zero rfl) hc he hp (hk _ (Multiset.mem_cons_self ..) p hp')
    have hm : a.factorization p ∈ exponents B p := by
      rw [← heq,exponents,Multiset.map_cons]
      exact Multiset.mem_cons_self ..
    obtain ⟨b,hb',he'⟩ := Multiset.mem_map.mp hm
    have hab : b = a := by
      have hu' : b.factorization p ≠ 0 := by rwa [he']
      exact (power_at (hb b hb') hp hu').trans (by rw [he',← power_at h hp hu])
    subst b
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hb'
    rw [Multiset.cons_inj_right]
    rw [Multiset.card_cons,Multiset.card_cons,Nat.succ.injEq] at hc
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      add_right_inj] at he
    refine ih (fun x hx => ha _ (Multiset.mem_cons_of_mem hx))
      (fun x hx => hb _ (Multiset.mem_cons_of_mem hx)) ?_ hc he
    intro x hx q hq
    exact (Nat.le_succ A.card).trans (by
      simpa only [Multiset.card_cons] using hk _ (Multiset.mem_cons_of_mem hx) q hq)

/-- The threshold is exact. Allowing q as a base in a sum of q+1 terms
already gives a collision on three successive powers of q. -/
theorem coefficient_carry (hq : q.Prime) (e : ℕ) :
    q * coefficient (q^(e+2)) + coefficient (q^e) = ((q:ℝ)+1) * coefficient (q^(e+1)) := by
  have step (i : ℕ) : coefficient (q^(i+1)) - coefficient (q^i) = gain q (i+1) := by
    rw [pow_succ',prime_increment hq (pow_ne_zero _ hq.ne_zero),Nat.factorization_pow_self hq]
  have h : (q:ℝ) * gain q (e+1+1) = gain q (e+1) := by
    have hq0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    unfold gain
    rw [pow_succ _ (e+1+2),← mul_assoc,← mul_div_assoc,
      mul_comm (q:ℝ) ((q:ℝ)+1),mul_div_mul_right _ _ hq0]
  rw [← step,← step] at h
  linarith

end NumberTheory.Correlations
