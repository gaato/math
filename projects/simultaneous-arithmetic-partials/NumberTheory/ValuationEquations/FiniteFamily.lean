module

public import NumberTheory.ValuationEquations.Mixed
public import NumberTheory.ValuationEquations.Composite
public import NumberTheory.ValuationEquations.Congruent
import Mathlib.Combinatorics.Pigeonhole

/-!
# Nonnegative weights with any number of zero coordinates

Use a composite base for the positive coordinates. For the other primes
choose a single residue class of the target so that at least k levels
survive the required unit conditions. Truncate to the first record at
which k survive, then shift the target into that class.
-/

@[expose] public section
namespace NumberTheory.ValuationEquations
open Finset

variable {s z : Finset ℕ} {N : ℕ} {A : ℕ → ℤ}

private def units (z : Finset ℕ) (b r : ℕ) : Prop :=
  ∀ p ∈ z, ¬(p:ℤ) ∣ (b:ℤ)-r

private theorem select_levels (hN : 1 < N) (hz : PrimeSet z) (k : ℕ) :
    ∃ i b : ℕ, Set.ncard {r : ℕ | r ∈ levels N (record N i) ∧ units z b r} = k := by
  classical
  let m := ∏ p ∈ z, p
  have hm : 0 < m := prod_pos fun p hp => (hz p hp).pos
  let L (i : ℕ) := levels N (record N i)
  obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := L (m*k)) (t := range m) (f := fun r => r % m) (n := k)
    (fun r _ => mem_range.mpr (Nat.mod_lt r hm)) (nonempty_range_iff.mpr hm.ne')
    (by simp [L,record_card hN])
  let S (i : ℕ) := (L i).filter (units z (b+1))
  have hsub : ((L (m*k)).filter fun r => r % m = b) ⊆ S (m*k) := by
    intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hr,fun p hp hd => (hz p hp).not_dvd_one ?_⟩
    have h : r ≡ b [MOD m] := he ▸ Nat.mod_modEq r m |>.symm
    have hu : (p:ℤ) ∣ (b:ℤ)-r :=
      Nat.modEq_iff_dvd.mp (h.of_dvd (dvd_prod_of_mem id hp))
    have := dvd_sub hd hu
    apply Int.natCast_dvd_natCast.mp
    simpa using this
  have he : ∃ i, k ≤ (S i).card := ⟨m*k,hb.trans (card_le_card hsub)⟩
  let j := Nat.find he
  have hle : k ≤ (S j).card := Nat.find_spec he
  have hge : (S j).card ≤ k := by
    cases hj : j with
    | zero => simp [S,L,record,zero_levels hN]
    | succ i =>
      have hl := lt_of_not_ge (Nat.find_min he (show i < j by omega))
      have h₁ : L (i+1) = insert (record N i) (L i) := step_levels hN _
      have hu : S (i+1) ⊆ insert (record N i) (S i) := by
        intro r hr
        obtain ⟨hr,hu⟩ := mem_filter.mp hr
        rw [h₁,mem_insert] at hr
        exact mem_insert.mpr (hr.imp_right fun h => mem_filter.mpr ⟨h,hu⟩)
      exact ((card_le_card hu).trans (card_insert_le _ _)).trans hl
  refine ⟨j,b+1,?_⟩
  rw [show {r : ℕ | r ∈ levels N (record N j) ∧ units z (b+1) r} =
    (S j : Set ℕ) by ext; simp [S,L],Set.ncard_coe_finset]
  exact le_antisymm hge hle

/-- The simultaneous positive equations and any list of unit conditions
at primes off the base attain every finite multiplicity. -/
theorem common_with_units (hN : 1 < N) (hz : PrimeSet z)
    (hc : ∀ p ∈ z, ¬p ∣ N) (k L : ℕ) :
    ∃ T : ℕ, L < T ∧ {t ∈ common N T | ∀ p ∈ z, ¬(p:ℤ) ∣ t}.ncard = k := by
  obtain ⟨i,b,hk⟩ := select_levels hN hz k
  let m := ∏ p ∈ z, p
  have hm : 0 < m := prod_pos fun p hp => (hz p hp).pos
  have hcop : N.Coprime m := Nat.Coprime.prod_right fun p hp =>
    ((hz p hp).coprime_iff_not_dvd.mpr (hc p hp)).symm
  obtain ⟨T,hlt,ht,he,hd⟩ := prescribe hN hm hcop (record N i) b L
  have hcom : common N T = (fun r : ℕ => (T:ℤ)-r) '' (levels N (record N i) : Set ℕ) := by
    rw [← he]
    exact common_eq hN fun _ hp _ hr => shifted_record hN hp hd (he ▸ hr)
  have hu (r : ℕ) (p : ℕ) (hp : p ∈ z) :
      (p:ℤ) ∣ (T:ℤ) - r ↔ (p:ℤ) ∣ (b:ℤ) - r :=
    ((Int.natCast_modEq_iff.mpr (ht.of_dvd (dvd_prod_of_mem id hp))).sub_right (r:ℤ)).dvd_iff
  have heq : {t ∈ common N T | ∀ p ∈ z, ¬(p:ℤ) ∣ t} =
      (fun r : ℕ => (T:ℤ)-r) '' {r : ℕ | r ∈ levels N (record N i) ∧ units z b r} := by
    rw [hcom]
    ext t
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,hv⟩
      exact ⟨r,⟨hr,fun p hp => mt (hu r p hp).mpr (hv p hp)⟩,rfl⟩
    rintro ⟨r,⟨hr,hv⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,fun p hp => mt (hu r p hp).mp (hv p hp)⟩
  refine ⟨T,hlt,?_⟩
  rw [heq,Set.ncard_image_of_injective _ (by intro r t h; simpa using h),hk]

private theorem base_exists (hs : PrimeSet s) (hn : ∃ p ∈ s, 0 < A p)
    (ha : ∀ p ∈ s, 0 ≤ A p) :
    ∃ N : ℕ, 1 < N ∧ N.primeFactors = s.filter (fun p => 0 < A p) ∧
      ∀ p ∈ s, (N.factorization p:ℤ) = A p := by
  let N := ∏ p ∈ s, p^(A p).toNat
  have hne (p : ℕ) (hp : p ∈ s) := pow_ne_zero (A p).toNat (hs p hp).ne_zero
  have hf (p : ℕ) : N.factorization p = if p ∈ s then (A p).toNat else 0 := by
    rw [show N = _ from rfl,Nat.factorization_prod_apply hne]
    by_cases hp : p ∈ s
    · rw [ite_eq_left hp,sum_eq_single_of_mem p hp]
      · simp [(hs p hp).factorization_pow]
      intro q hq he
      simp [(hs q hq).factorization_pow,Ne.symm he]
    rw [ite_eq_right hp]
    exact sum_eq_zero fun q hq => by
      simp [(hs q hq).factorization_pow,show p ≠ q by rintro rfl; contradiction]
  obtain ⟨p,hp,h⟩ := hn
  have hl := (Nat.one_lt_pow (by omega : (A p).toNat ≠ 0) (hs p hp).one_lt).trans_le
    (Nat.le_of_dvd (prod_pos fun q hq => pow_pos (hs q hq).pos (A q).toNat)
      (dvd_prod_of_mem (fun q => q^(A q).toNat) hp))
  refine ⟨N,hl,?_,fun p hp => by rw [hf,ite_eq_left hp,Int.toNat_of_nonneg (ha p hp)]⟩
  ext q
  rw [← Nat.support_factorization,Finsupp.mem_support_iff,hf,mem_filter]
  by_cases hq : q ∈ s
  · rw [ite_eq_left hq, and_iff_right hq]
    omega
  simp [hq]

/-- The same sign allows arbitrarily many solutions, even with additional
zero coordinates. All right sides can use the same scalar T. -/
theorem nonnegative_spectrum (hs : PrimeSet s) (hn : ∃ p ∈ s, 0 < A p)
    (ha : ∀ p ∈ s, 0 ≤ A p) (k L : ℕ) :
    ∃ T : ℕ, L < T ∧ (jointNodes s A (fun p => A p * T)).ncard = k := by
  obtain ⟨N,hN,hf,he⟩ := base_exists hs hn ha
  let z := s.filter (fun p => A p = 0)
  have hz : PrimeSet z := fun p hp => hs p (mem_filter.mp hp).1
  have hc (p) (hp : p ∈ z) : ¬p ∣ N := by
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨hz p hp,hd,(Nat.zero_lt_of_lt hN).ne'⟩
    rw [hf,mem_filter] at hm
    exact hm.2.ne' (mem_filter.mp hp).2
  obtain ⟨T,hlt,hk⟩ := common_with_units hN hz hc k L
  refine ⟨T,hlt,?_⟩
  suffices jointNodes s A (fun p => A p * T) =
      {t ∈ common N T | ∀ p ∈ z, ¬(p:ℤ) ∣ t} by rwa [this]
  ext t
  simp only [jointNodes,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht,hu⟩
    refine ⟨⟨ht,fun p hp => ?_⟩,fun p hp => ?_⟩
    · rw [hf,mem_filter] at hp
      rw [he p hp.1,mul_sub]
      have := hu p hp.1
      omega
    have hv := hu p (mem_filter.mp hp).1
    rw [(mem_filter.mp hp).2,zero_mul,zero_mul,zero_add] at hv
    simpa [padicValInt.eq_zero_iff,(hz p hp).ne_one,ht] using hv
  rintro ⟨⟨ht,hu⟩,hv⟩
  refine ⟨ht,fun p hp => ?_⟩
  rcases (ha p hp).eq_or_lt with h|h
  · have hm : p ∈ z := mem_filter.mpr ⟨hp,h.symm⟩
    simp [← h,padicValInt.eq_zero_of_not_dvd (hv p hm)]
  have hw := hu p (by rw [hf]; exact mem_filter.mpr ⟨hp,h⟩)
  rw [he p hp,mul_sub] at hw
  omega

end NumberTheory.ValuationEquations
