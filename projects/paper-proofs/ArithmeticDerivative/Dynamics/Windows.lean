module

public import ArithmeticDerivative.Dynamics.Divisibility
public import NumberTheory.PrimeSupport.Products

/-!
# Runs of arbitrary prime powers

Multiples of p in the exponent are thresholds at which divisibility
becomes permanent. Other exponents force one more copy per step.
-/

@[expose] public section
namespace ArithmeticDerivative

open Function

variable {p n j : ℕ}

open Finset NumberTheory.PrimeSupport

/-- Least starting multiple ensuring j+1 consecutive multiples of d. -/
def windowMod (d j : ℕ) :=
  ∏ p ∈ d.primeFactors, p^(d.factorization p + min j (padding p (d.factorization p)))

theorem window_iff {d : ℕ} (hd : d ≠ 0) :
    (∀ i ≤ j, d ∣ D^[i] n) ↔ windowMod d j ∣ n := by
  unfold windowMod
  rw [prime_product_dvd _ (fun _ => Nat.prime_of_mem_primeFactors)]
  constructor
  · exact fun h p hp => (power_window (Nat.prime_of_mem_primeFactors hp)).mp
      fun i hi => (dvd_iff_primeFactors hd).mp (h i hi) p hp
  exact fun h i hi => (dvd_iff_primeFactors hd).mpr fun p hp =>
    (power_window (Nat.prime_of_mem_primeFactors hp)).mpr (h p hp) i hi

/-- Least multiple of d that divides its own derivative. -/
def stableMod (d : ℕ) :=
  ∏ p ∈ d.primeFactors, p^(d.factorization p + padding p (d.factorization p))

theorem stableMod_pos (d : ℕ) : 0 < stableMod d :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem permanent_dvd_iff {d : ℕ} (hd : d ≠ 0) :
    (∀ i, d ∣ D^[i] n) ↔ stableMod d ∣ n := by
  unfold stableMod
  rw [prime_product_dvd _ (fun _ => Nat.prime_of_mem_primeFactors)]
  constructor
  · intro h p hp
    have h' := (power_window (k := d.factorization p) (j := p)
      (Nat.prime_of_mem_primeFactors hp)).mp
      (fun i _ => (dvd_iff_primeFactors hd).mp (h i) p hp)
    rwa [min_eq_right (padding_lt (Nat.prime_of_mem_primeFactors hp).pos).le] at h'
  intro h i
  apply (window_iff hd (j := i)).mpr _ i le_rfl
  unfold windowMod
  rw [prime_product_dvd _ (fun _ => Nat.prime_of_mem_primeFactors)]
  exact fun p hp => Nat.pow_dvd_of_le_of_pow_dvd (Nat.add_le_add_left (min_le_right _ _) _) (h p hp)


variable {d m : ℕ}

theorem windowMod_pos (d j : ℕ) : 0 < windowMod d j :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem factorization_windowMod (h : p ∈ d.primeFactors) (j : ℕ) :
    (windowMod d j).factorization p =
      d.factorization p + min j (padding p (d.factorization p)) := by
  unfold windowMod
  rw [Nat.factorization_prod_apply (fun q hq =>
    (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _).ne'),
    sum_eq_single_of_mem p h, (Nat.prime_of_mem_primeFactors h).factorization_pow,
    Finsupp.single_eq_same]
  intro q hq hn
  rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
    Finsupp.single_eq_of_ne (Ne.symm hn)]

theorem dvd_stableMod (hd : d ≠ 0) : d ∣ stableMod d :=
  (permanent_dvd_iff hd).mpr (dvd_refl _) 0

theorem stableMod_dvd_D (hd : d ≠ 0) : stableMod d ∣ D (stableMod d) :=
  (permanent_dvd_iff hd).mp fun i => (permanent_dvd_iff hd).mpr (dvd_refl _) (i+1)

theorem stableMod_dvd_iff (hd : d ≠ 0) (hm : m ∣ D m) :
    stableMod d ∣ m ↔ d ∣ m :=
  ⟨(dvd_stableMod hd).trans, fun h =>
    (permanent_dvd_iff hd).mp fun i => h.trans (stable_dvd_iterate hm i)⟩

/-- The earliest step after which the common modulus no longer grows. -/
def saturation (d : ℕ) := d.primeFactors.sup fun p => padding p (d.factorization p)

theorem saturation_le (d : ℕ) : saturation d ≤ d-1 := by
  refine Finset.sup_le_iff.mpr fun p h => ?_
  have h₁ := padding_lt (k := d.factorization p) (Nat.prime_of_mem_primeFactors h).pos
  obtain ⟨_,hp,hd⟩ := Nat.mem_primeFactors.mp h
  have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hp
  omega

theorem windowMod_eq_stable_iff :
    windowMod d j = stableMod d ↔ saturation d ≤ j := by
  rw [saturation, Finset.sup_le_iff]
  constructor
  · intro h p hp
    have he : p^(d.factorization p+padding p (d.factorization p)) ∣ windowMod d j := by
      rw [h]
      exact dvd_prod_of_mem (fun q => q^(d.factorization q+padding q (d.factorization q))) hp
    rw [(Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (windowMod_pos d j).ne', factorization_windowMod hp] at he
    omega
  intro h
  exact prod_congr rfl fun p hp => by rw [min_eq_right (h p hp)]

/-- Windows compose additively even before stabilization. -/
theorem windowMod_add (hd : d ≠ 0) (j k : ℕ) :
    windowMod d (j+k) = windowMod (windowMod d j) k := by
  suffices ∀ n, windowMod d (j+k) ∣ n ↔ windowMod (windowMod d j) k ∣ n from
    Nat.dvd_antisymm ((this _).mpr (dvd_refl _)) ((this _).mp (dvd_refl _))
  intro n
  rw [← window_iff hd, ← window_iff (windowMod_pos d j).ne']
  constructor
  · exact fun h b hb => (window_iff hd).mp fun a ha => by
      rw [← iterate_add_apply]; exact h _ (by omega)
  intro h i hi
  obtain ⟨b,hb,a,ha,rfl⟩ : ∃ b ≤ k, ∃ a ≤ j, i = a+b :=
    ⟨i-j,by omega,min i j,by omega,by omega⟩
  rw [iterate_add_apply]
  exact (window_iff hd).mpr (h b hb) a ha

end ArithmeticDerivative
