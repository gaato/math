module

public import NumberTheory.ValuationEquations.Records

/-!
# Simultaneous valuation constraints from a composite base

A single record sequence handles an arbitrary list of positive weights.
Use the integer whose prime exponents encode the weights as the base.
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

open Finset

variable {p N r k : ℕ} {t : ℤ}

theorem whole_power (hN : 1 < N) (ht : t ≠ 0)
    (he : ∀ p ∈ N.primeFactors, padicValInt p t = N.factorization p * r) :
    (N:ℤ)^r ∣ t ∧ ¬(N:ℤ)^(r+1) ∣ t := by
  have hn := (Nat.zero_lt_of_lt hN).ne'
  have hz := (Int.natAbs_pos.mpr ht).ne'
  have hf (p : ℕ) (hp : p ∈ N.primeFactors) :
      t.natAbs.factorization p = N.factorization p * r := by
    rw [Nat.factorization_def _ (Nat.mem_primeFactors.mp hp).1]
    exact he p hp
  rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs (a := (N : ℤ)^(r+1)),
    Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,
    ← Nat.factorization_le_iff_dvd (pow_ne_zero _ hn) hz,
    ← Nat.factorization_le_iff_dvd (pow_ne_zero _ hn) hz,
    Finsupp.le_def,Finsupp.le_def,Nat.factorization_pow,Nat.factorization_pow]
  constructor
  · intro p
    rw [smul_apply,smul_eq_mul,mul_comm]
    by_cases hp : p ∈ N.primeFactors
    · exact (hf p hp).ge
    have h : N.factorization p = 0 := by
      by_contra h; exact hp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h)
    simp [h]
  intro h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hN.ne'
  have he' := h p
  rw [smul_apply,smul_eq_mul,mul_comm,mul_add,mul_one,
    hf p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)] at he'
  have := hp.factorization_pos_of_dvd hn hd
  omega

/-- Every earlier index in the record sequence achieves the required
valuation at *each* prime of the base. -/
theorem record_val (hN : 1 < N) (hp : p ∈ N.primeFactors)
    (hr : r ∈ levels N (record N k)) :
    padicValInt p ((record N k:ℤ)-r) = N.factorization p * r := by
  obtain ⟨hp',hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hp'.factorization_pos_of_dvd hn hd
  induction k with
  | zero => simp [record,zero_levels hN] at hr
  | succ k ih =>
    let s := record N k
    rw [record,step_levels hN,mem_insert] at hr
    rcases hr with rfl|hr
    · rw [record,step,Nat.cast_add,add_sub_cancel_left,padicValInt.of_nat,
        ← Nat.factorization_def _ hp',Nat.factorization_pow,smul_apply,
        smul_eq_mul,mul_comm]
    have hlt : r < s := below hN hr
    let e := N.factorization p * r
    have hb : Eligible p ((s:ℤ)-r+e) e := by
      rw [eligible_iff hp',add_sub_cancel_right]
      exact ⟨by omega,ih hr⟩
    have hd' : (p:ℤ)^(e+1) ∣ (N:ℤ)^s := by
      rw [← Nat.cast_pow,← Nat.cast_pow,Int.natCast_dvd_natCast,
        hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hn),Nat.factorization_pow,
        smul_apply,smul_eq_mul,mul_comm]
      exact Nat.mul_lt_mul_of_pos_left hlt hpos
    have hc : Eligible p ((step N s:ℤ)-r+e) e := by
      apply hb.shift
      simpa [step,sub_sub_sub_cancel_right] using hd'
    rw [eligible_iff hp',add_sub_cancel_right] at hc
    exact hc.2

/-- Positive weights encoded in the prime factorization of N. -/
def common (N : ℕ) (T : ℤ) : Set ℤ :=
  {t | t ≠ 0 ∧ ∀ p ∈ N.primeFactors,
    (padicValInt p t : ℤ) = N.factorization p * (T-t)}

theorem common_eq (hN : 1 < N) {R : ℕ}
    (hv : ∀ p ∈ N.primeFactors, ∀ r ∈ levels N R,
      padicValInt p ((R:ℤ)-r) = N.factorization p * r) :
    common N R =
      (fun r : ℕ => (R:ℤ)-r) '' (levels N R : Set ℕ) := by
  let T : ℤ := R
  ext t
  constructor
  · rintro ⟨ht,he⟩
    have h₀ : 0 ≤ T-t := by
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hN.ne'
      have hn := (Nat.zero_lt_of_lt hN).ne'
      apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < N.factorization p by
        exact_mod_cast hp.factorization_pos_of_dvd hn hd)
      rw [← he p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)]
      omega
    let r := (T-t).toNat
    have hr : T-r = t := by unfold r; omega
    refine ⟨r,(mem_levels hN).mpr ?_,hr⟩
    change Eligible N T r
    rw [Eligible,hr]
    apply whole_power hN ht
    intro p hp
    have he' : (padicValInt p t : ℤ) = N.factorization p * (r : ℤ) :=
      (he p hp).trans (by rw [show (r:ℤ) = T-t by omega])
    exact_mod_cast he'
  rintro ⟨r,hr,rfl⟩
  change r ∈ levels N R at hr
  refine ⟨((mem_levels hN).mp hr).ne,fun p hp => ?_⟩
  rw [sub_sub_cancel,hv p hp r hr,Nat.cast_mul]

theorem common_record (hN : 1 < N) (k : ℕ) :
    common N (record N k) =
      (fun r : ℕ => (record N k:ℤ)-r) '' (levels N (record N k) : Set ℕ) :=
  common_eq hN (fun _ hp _ hr => record_val hN hp hr)

theorem common_card (hN : 1 < N) (k : ℕ) :
    (common N (record N k)).ncard = k := by
  rw [common_record hN,Set.ncard_image_of_injective _ (by intro x y h; simpa using h),
    Set.ncard_coe_finset,record_card hN]

variable {T : ℕ}

/-- A congruent target has the very same valuations on each old level. -/
theorem shifted_record {N i r : ℕ} (hN : 1 < N) (hp : p ∈ N.primeFactors)
    (hd : (N:ℤ)^(record N i + 1) ∣ (T:ℤ)-record N i)
    (hr : r ∈ levels N (record N i)) :
    padicValInt p ((T:ℤ)-r) = N.factorization p * r := by
  obtain ⟨hp',hdiv,hn⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hp'.factorization_pos_of_dvd hn hdiv
  let e := N.factorization p * r
  have he : Eligible p ((record N i:ℤ)-r+e) e := by
    rw [eligible_iff hp',add_sub_cancel_right]
    exact ⟨((mem_levels hN).mp hr).ne,record_val hN hp hr⟩
  have hl : (p:ℤ)^(e+1) ∣ (N:ℤ)^(record N i + 1) := by
    rw [← Nat.cast_pow,← Nat.cast_pow,Int.natCast_dvd_natCast,
        hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hn),Nat.factorization_pow,
        smul_apply,smul_eq_mul,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt (below hN hr)) hpos
  have ht : Eligible p ((T:ℤ)-r+e) e := by
    apply he.shift
    rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    exact hl.trans hd
  rw [eligible_iff hp',add_sub_cancel_right] at ht
  exact ht.2

end NumberTheory.ValuationEquations
