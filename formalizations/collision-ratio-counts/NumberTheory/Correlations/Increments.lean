module

public import NumberTheory.Correlations.Series

/-!
# Exact increments of the shift coefficient
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Filter Topology Real PrimeSeries Distribution

theorem same_prime (i a b h : ℕ) (ha : 0 < a) (hb : 0 < b) :
    entry h ((i,a),(i,b)) = bit (p i^min a b ∣ h) * (1/(p i:ℝ))^(max a b+2) := by
  have hg : (p i^a).gcd (p i^b) = p i^min a b := by
    rcases le_total a b with he|he
    · rw [Nat.gcd_eq_left (pow_dvd_pow _ he),min_eq_left he]
    rw [Nat.gcd_eq_right (pow_dvd_pow _ he),min_eq_right he]
  have hl : (p i^a).lcm (p i^b) = p i^max a b := by
    rcases le_total a b with he|he
    · rw [Nat.lcm_eq_right (pow_dvd_pow _ he),max_eq_right he]
    rw [Nat.lcm_eq_left (pow_dvd_pow _ he),max_eq_left he]
  simp only [entry,ha,hb,and_self,↓reduceIte,pairMass,mass,chance,overlap,modulus,hg,hl,
    Nat.cast_pow,div_pow,one_pow,pow_add]
  have := p_pos i
  field_simp

theorem entry_increment (i : ℕ) {h : ℕ} (hh : h ≠ 0) (z : Index × Index) :
    entry (p i*h) z - entry h z = layer i (h.factorization (p i)+1) z := by
  rcases z with ⟨⟨u,a⟩,⟨v,b⟩⟩
  by_cases hpos : 0 < a ∧ 0 < b
  case neg =>
    have hn : min a b ≠ h.factorization (p i)+1 := by omega
    simp [entry,hpos,layer,hn]
  by_cases huv : u = v
  case neg =>
    have hc := ((Nat.coprime_primes (PrimeSeries.prime u) (PrimeSeries.prime v)).mpr
      (p_strict.injective.ne huv)).pow a b
    have hn : ¬ (u = i ∧ v = i ∧ min a b = h.factorization (p i)+1) := by
      rintro ⟨rfl,rfl,_⟩; contradiction
    simp only [entry,hpos,↓reduceIte,chance,overlap,modulus,hc.gcd_eq_one,one_dvd,sub_self,layer,hn]
  subst v
  rw [same_prime _ _ _ _ hpos.1 hpos.2,same_prime _ _ _ _ hpos.1 hpos.2]
  have hp := PrimeSeries.prime i
  have hu := PrimeSeries.prime u
  rw [hu.pow_dvd_iff_le_factorization (mul_ne_zero hp.ne_zero hh),
    hu.pow_dvd_iff_le_factorization hh,Nat.factorization_mul hp.ne_zero hh,
    add_apply,hp.factorization]
  by_cases he : u = i
  · subst u
    rw [Finsupp.single_eq_same]
    by_cases he : min a b = h.factorization (p i)+1
    · have ht : min a b ≤ 1 + h.factorization (p i) := by omega
      have hn : ¬ min a b ≤ h.factorization (p i) := by omega
      rw [bit_yes ht,bit_no hn]
      simp [he,layer]
    have ht : min a b ≤ 1 + h.factorization (p i) ↔ min a b ≤ h.factorization (p i) := by omega
    simp [ht,he,layer]
  simp [Finsupp.single_eq_of_ne (p_strict.injective.ne he),layer,he]

theorem prime_increment {q h : ℕ} (hq : q.Prime) (hh : h ≠ 0) :
    coefficient (q*h) - coefficient h = gain q (h.factorization q+1) := by
  let i := Nat.count Nat.Prime q
  have he : p i = q := Nat.nth_count hq
  rw [← he]
  exact (((pair_series _).sub (pair_series _)).congr_fun
    (fun z => (entry_increment i hh z).symm)).unique (layer_series _ _)

/-- The uncollected contribution at a prime after its first e powers. -/
def remaining (q e : ℕ) : ℝ := ((q+1:ℕ):ℝ) / (↑((q-1)^2*q^(e+2):ℕ):ℝ)

theorem remaining_step {q : ℕ} (hq : q.Prime) (e : ℕ) :
    remaining q e - remaining q (e+1) = gain q (e+1) := by
  have hp : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have ht := sub_pos.mpr hp
  unfold remaining gain
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq.one_lt.le]
  push_cast
  rw [show e+1+2 = e+2+1 by omega,pow_succ _ (e+2)]
  field_simp

theorem coefficient_formula {h : ℕ} (hh : h ≠ 0) {S : Finset ℕ} (hs : h.primeFactors ⊆ S) :
    coefficient h - coefficient 1 =
      ∑ q ∈ S, (remaining q 0 - remaining q (h.factorization q)) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases h₁ : h = 1
    · simp [h₁]
    let q := h.minFac
    have hq : q.Prime := Nat.minFac_prime h₁
    have hq' : q ∣ h := Nat.minFac_dvd h
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hq,hq',hh⟩)
    obtain ⟨a,ha⟩ := hq'
    have ha' : a ≠ 0 := fun ht => hh (by simp [ha,ht])
    have hl : a < h := by
      rw [ha]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ha') hq.one_lt
    have he := ih a hl ha' ((Nat.primeFactors_mono (show a ∣ h by rw [ha]; exact dvd_mul_left _ _)
      hh).trans hs)
    have hplus := prime_increment hq ha'
    rw [← ha] at hplus
    rw [show coefficient h - coefficient 1 = coefficient h - coefficient a +
      (coefficient a - coefficient 1) by ring,hplus,he,eq_comm,← sub_eq_iff_eq_add]
    rw [← sum_sub_distrib,sum_eq_single_of_mem q hmem]
    · rw [ha,Nat.factorization_mul hq.ne_zero ha',add_apply,hq.factorization_self,add_comm 1,
        ← remaining_step hq]
      ring
    intro r _ hr
    have hsame : h.factorization r = a.factorization r := by
      rw [ha,Nat.factorization_mul hq.ne_zero ha',add_apply,hq.factorization]
      simp [hr]
    simp [hsame]

end NumberTheory.Correlations
