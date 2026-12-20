module

public import NumberTheory.ValuationEquations.Nodes
public import NumberTheory.PrimeSets

/-!
# Simultaneous valuation equations with coefficients of both signs

Two coordinates of opposite signs give the upper bound. To realize the
bound with all coordinates present, use indices t and t+2. At a prime
with coefficient zero both indices can be units, even at the prime 2.
-/

@[expose] public section
namespace NumberTheory.ValuationEquations
open Finset

variable {s : Finset ℕ} {p q : ℕ} {A : ℕ → ℤ}

private theorem val_of_exact {t e : ℕ} (hp : p.Prime) (hd : p^e ∣ t)
    (hn : ¬ p^(e+1) ∣ t) : padicValInt p (t:ℤ) = e := by
  have ht : t ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  rw [padicValInt.of_nat,← Nat.factorization_def _ hp]
  have := (hp.pow_dvd_iff_le_factorization ht).mp hd
  have := mt (hp.pow_dvd_iff_le_factorization ht).mpr hn
  omega

/-- Local congruence imposing a difference of twice the desired weight. -/
private theorem local_pair (hp : p.Prime) (a : ℤ) :
    ∃ r e : ℕ, ∀ t : ℕ, t ≡ r [MOD p^e] →
      (padicValInt p (t:ℤ) : ℤ) - padicValInt p (↑(t+2:ℕ) : ℤ) = 2*a := by
  by_cases hz : a = 0
  · refine ⟨p-1,1,fun t ht => ?_⟩
    rw [pow_one] at ht
    have hd : p ∣ t+1 := by
      apply ((ht.add_right 1).dvd_iff (dvd_refl _)).mpr
      rw [Nat.sub_add_cancel hp.one_lt.le]
    have h₁ : ¬p ∣ t := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hd h)
    have h₂ : ¬p ∣ t+2 := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub h hd)
    rw [padicValInt.of_nat,padicValInt.of_nat,multiplicity_eq_zero_of_not_dvd h₁,
      multiplicity_eq_zero_of_not_dvd h₂,hz]
    simp
  let d := Nat.factorization 2 p
  let n := d + 2*a.natAbs
  have hlt : d < n := by dsimp [n]; omega
  have h₂ : p^d ∣ 2 := (hp.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).mpr le_rfl
  have hn : ¬p^(d+1) ∣ 2 :=
    mt (hp.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).mp (Nat.not_succ_le_self d)
  have aux {y : ℕ} (hy : y ≡ p^n [MOD p^(n+1)]) : p^(d+1) ∣ y :=
    (hy.dvd_iff (pow_dvd_pow _ (by omega))).mpr (pow_dvd_pow _ hlt)
  rcases Ne.lt_or_gt hz with h|h
  · refine ⟨p^n-2,n+1,fun t ht => ?_⟩
    have hi := ht.add_right 2
    rw [Nat.sub_add_cancel (hp.two_le.trans (Nat.le_pow (by omega : 0 < n)))] at hi
    have hl := aux hi
    have h₁ : p^d ∣ t := (Nat.dvd_add_left h₂).mp
      ((pow_dvd_pow _ (Nat.le_succ d)).trans hl)
    have h₀ : ¬p^(d+1) ∣ t := fun h' => hn ((Nat.dvd_add_right h').mp hl)
    rw [val_of_exact hp h₁ h₀,(crt_val hp hi).2]
    dsimp [n]
    omega
  refine ⟨p^n,n+1,fun t ht => ?_⟩
  have hl := aux ht
  have h₁ : p^d ∣ t+2 := dvd_add ((pow_dvd_pow _ (Nat.le_succ d)).trans hl) h₂
  have h₀ : ¬p^(d+1) ∣ t+2 := mt (Nat.dvd_add_right hl).mp hn
  rw [(crt_val hp ht).2,val_of_exact hp h₁ h₀]
  dsimp [n]
  omega

/-- Two different nonzero indices give the same vector. The construction
also works for lists of weights of just one sign. -/
theorem simultaneous_pair (hs : PrimeSet s) (A : ℕ → ℤ) :
    ∃ t : ℤ, t ≠ 0 ∧ t+2 ≠ 0 ∧ ∀ p ∈ s,
      A p*t + padicValInt p t = A p*(t+2) + padicValInt p (t+2) := by
  choose! r e he using fun p hp => local_pair (hs p hp) (A p)
  let m (p : ℕ) := p ^ e p
  have pair : Set.Pairwise (↑s : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne).pow _ _
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset r m s
    (fun p hp => pow_ne_zero _ (hs p hp).ne_zero) pair
  let v := ∏ p ∈ s, m p
  have hv : 0 < v := Finset.prod_pos fun p hp => pow_pos (hs p hp).pos _
  refine ⟨↑(t+v:ℕ),by omega,by omega,fun p hp => ?_⟩
  have hu : t+v ≡ r p [MOD m p] := by
    have hz : v ≡ 0 [MOD m p] := Nat.modEq_zero_iff_dvd.mpr (dvd_prod_of_mem m hp)
    simpa using (ht p hp).add hz
  have h := he p hp (t+v) hu
  rw [Nat.cast_add (t+v) 2,Nat.cast_ofNat] at h
  rw [mul_add]
  linarith

/-- Integer solutions over a finite set of primes. -/
def jointNodes (s : Finset ℕ) (A T : ℕ → ℤ) :=
  {t : ℤ | t ≠ 0 ∧ ∀ p ∈ s, A p*t + padicValInt p t = T p}

theorem mixed_bound (hs : PrimeSet s) (hp : p ∈ s) (hq : q ∈ s)
    (hA : 0 < A p) (hB : A q < 0) (T : ℕ → ℤ) :
    (jointNodes s A T).Finite ∧ (jointNodes s A T).ncard ≤ 2 := by
  have hsub : jointNodes s A T ⊆ nodes p q (A p) (A q) (T p) (T q) :=
    fun _ ht => ⟨ht.1,ht.2 p hp,ht.2 q hq⟩
  have hf := nodes_finite (hs p hp) hA (B := A q) (q := q) (T p) (T q)
  exact ⟨hf.subset hsub,(Set.ncard_le_ncard hsub hf).trans
    (nodes_two (hs p hp) (hs q hq) hA hB _ _)⟩

theorem mixed_spectrum (hs : PrimeSet s) (hp : p ∈ s) (hq : q ∈ s)
    (hA : 0 < A p) (hB : A q < 0) (k : ℕ) :
    (∃ T : ℕ → ℤ, (jointNodes s A T).ncard = k) ↔ k ≤ 2 := by
  refine ⟨fun ⟨T,hk⟩ => hk ▸ (mixed_bound hs hp hq hA hB T).2,fun hk => ?_⟩
  match k with
  | 0 =>
    refine ⟨0,?_⟩
    suffices jointNodes s A 0 = ∅ by simp [this]
    apply Set.eq_empty_of_forall_notMem
    rintro t ⟨ht,he⟩
    rcases ht.lt_or_gt with h|h
    · have := mul_pos_of_neg_of_neg hB h
      have hu := he q hq
      simp only [Pi.zero_apply] at hu
      omega
    have := mul_pos hA h
    have hu := he p hp
    simp only [Pi.zero_apply] at hu
    omega
  | 1 =>
    refine ⟨A,Set.ncard_eq_one.mpr ⟨1,Set.eq_singleton_iff_unique_mem.mpr ?_⟩⟩
    refine ⟨by simp [jointNodes],?_⟩
    rintro t ⟨_,he⟩
    rcases lt_trichotomy t 1 with h|h|h
    · have hl : A q < A q*t := by simpa using mul_lt_mul_of_neg_left h hB
      have := he q hq
      omega
    · exact h
    have hl : A p < A p*t := by simpa using mul_lt_mul_of_pos_left h hA
    have := he p hp
    omega
  | 2 =>
    obtain ⟨t,ht,hu,he⟩ := simultaneous_pair hs A
    let T (p : ℕ) : ℤ := A p*t + padicValInt p t
    obtain ⟨hf,hl⟩ := mixed_bound hs hp hq hA hB T
    refine ⟨T,le_antisymm hl ?_⟩
    rw [← Set.ncard_pair (show t ≠ t+2 by omega)]
    exact Set.ncard_le_ncard (Set.insert_subset ⟨ht,fun _ _ => rfl⟩
      (Set.singleton_subset_iff.mpr ⟨hu,fun r hr => (he r hr).symm⟩)) hf
  | _+3 => omega

end NumberTheory.ValuationEquations
