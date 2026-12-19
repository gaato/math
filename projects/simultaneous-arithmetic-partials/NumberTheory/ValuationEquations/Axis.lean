module

public import NumberTheory.ValuationEquations.Nodes
public import NumberTheory.ValuationEquations.Composite
public import NumberTheory.ValuationEquations.Congruent

/-!
# Prescribing the number of solutions with one zero coefficient
-/

@[expose] public section
namespace NumberTheory.ValuationEquations

open Finset

variable {p q T : ℕ}

def selected (p q T : ℕ) := (levels p T).filter (fun r => ¬q ∣ r)

theorem axis_nodes (hp : p.Prime) (hq : q.Prime) (hd : q ∣ T) :
    nodes p q 1 0 T 0 = (fun r : ℕ => (T:ℤ) - r) '' (selected p q T : Set ℕ) := by
  have hd' := Int.natCast_dvd_natCast.mpr hd
  ext t
  constructor
  · rintro ⟨ht,hp',hq'⟩
    let r := padicValInt p t
    have he : (T:ℤ) - r = t := by unfold r; omega
    refine ⟨r,mem_filter.mpr ⟨(mem_levels hp.one_lt).mpr ?_,?_⟩,he⟩
    · rw [eligible_iff hp,he]; exact ⟨ht,rfl⟩
    intro hs
    have hv := dvd_sub hd' (Int.natCast_dvd_natCast.mpr hs)
    rw [he] at hv
    have h : padicValInt q t = 0 := by omega
    simp [padicValInt.eq_zero_iff,hq.ne_one,ht,hv] at h
  rintro ⟨r,hr,rfl⟩
  obtain ⟨he,hs⟩ := mem_filter.mp hr
  obtain ⟨ht,hp'⟩ := (eligible_iff hp).mp ((mem_levels hp.one_lt).mp he)
  refine ⟨ht,by simp [hp'],?_⟩
  have hu : ¬ (q:ℤ) ∣ (T:ℤ) - r := by
    intro h
    exact hs (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hd' h))
  rw [padicValInt.eq_zero_of_not_dvd hu]
  simp

theorem select_step (hp : 1 < p) (q T : ℕ) :
    (selected p q (step p T)).card = (selected p q T).card + (if q ∣ T then 0 else 1) := by
  rw [selected,selected,step_levels hp,filter_insert]
  split
  · rename_i h
    rw [card_insert_of_notMem (fun hn => (below hp (mem_filter.mp hn).1).false)]
  rename_i h
  rw [ite_eq_left (not_not.mp h),add_zero]

/-- At each step the count increases by zero or one, and a zero
increment is always followed by a one. -/
theorem select_exact (hp : 1 < p) (hq : q.Prime) (hc : p.Coprime q) (k : ℕ) :
    ∃ i, (selected p q (record p i)).card = k := by
  induction k with
  | zero => exact ⟨0,by simp [selected,record,zero_levels hp]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    by_cases hd : q ∣ record p i
    · have h : ¬ q ∣ step p (record p i) := by
        rw [step,Nat.dvd_add_right hd]
        exact fun he => hq.not_dvd_one ((Nat.dvd_gcd (hq.dvd_of_dvd_pow he) dvd_rfl).trans
          (dvd_of_eq hc.gcd_eq_one))
      exact ⟨i+2,by rw [record,record,select_step hp q (step p (record p i)),
        select_step hp,hi,ite_eq_left hd,ite_eq_right h,add_zero]⟩
    exact ⟨i+1,by rw [record,select_step hp,hi,ite_eq_right hd]⟩

variable {A : ℤ}

/-- On the axis, prescribe arbitrarily large targets with an exact count,
even if the first coefficient has a common factor with one of the primes. -/
theorem axis_spectrum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hA : 0 < A)
    (k L : ℕ) : ∃ T : ℕ, L < T ∧ (nodes p q A 0 (A*T) 0).encard = k := by
  let N := p^A.toNat
  have h₁ : A.toNat ≠ 0 := by omega
  have hn : 1 < N := Nat.one_lt_pow h₁ hp.one_lt
  have hc : N.Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left _
  have hs : N.primeFactors = {p} := Nat.primeFactors_prime_pow h₁ hp
  have hf : (N.factorization p:ℤ) = A := by simp [N,hp.factorization_pow,hA.le]
  obtain ⟨i,hi⟩ := select_exact hn hq hc k
  obtain ⟨T,hlt,ht,he,hd⟩ := prescribe hn hq.pos hc (record N i) 0 L
  have htd := Int.natCast_dvd_natCast.mpr (Nat.modEq_zero_iff_dvd.mp ht)
  have hcom : common N T = (fun r : ℕ => (T:ℤ)-r) '' (levels N T : Set ℕ) := by
    apply common_eq hn
    intro a ha r hr
    exact shifted_record hn ha hd (he ▸ hr)
  have heq : nodes p q A 0 (A*T) 0 = {t ∈ common N T | ¬ (q:ℤ) ∣ t} := by
    ext t
    by_cases hzero : t = 0
    · simp [nodes,common,hzero]
    by_cases hqdiv : (q:ℤ) ∣ t
    · simp [nodes,common,padicValInt.eq_zero_iff,hq.ne_one,hzero,hqdiv]
    simp [nodes,common,hs,hf,mul_sub,padicValInt.eq_zero_iff,hq.ne_one,hzero,hqdiv]
    omega
  have hs' : nodes p q A 0 (A*T) 0 =
      (fun r : ℕ => (T:ℤ)-r) '' (selected N q T : Set ℕ) := by
    rw [heq,hcom]
    ext t
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,ht'⟩
      exact ⟨r,mem_filter.mpr ⟨hr,fun h => ht' (dvd_sub htd (Int.natCast_dvd_natCast.mpr h))⟩,rfl⟩
    rintro ⟨r,hr,rfl⟩
    obtain ⟨hl,hd'⟩ := mem_filter.mp hr
    refine ⟨⟨r,hl,rfl⟩,fun h => hd' (Int.natCast_dvd_natCast.mp ?_)⟩
    simpa using dvd_sub htd h
  refine ⟨T,hlt,?_⟩
  rw [← (nodes_finite hp hA _ _).cast_ncard_eq,hs',
    Set.ncard_image_of_injective _ (by intro r s h; simpa using h),Set.ncard_coe_finset,
    selected,he,← selected,hi]

end NumberTheory.ValuationEquations
