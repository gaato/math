module

public import NumberTheory.Counting.RadicalValues.PowerFibre

/-!
# Counting roots of minus one in a full period
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

private theorem root_dvd {k r : ℕ} (hr : r ∈ classes squarePlusOne k) :
    k ∣ r^2 + 1 := by
  obtain ⟨_, n, rfl, hd⟩ := mem_filter.mp hr
  exact (((Nat.mod_modEq n k).pow 2).add_right 1).dvd_iff (dvd_refl k) |>.mpr hd

private theorem split_root {k u v : ℕ} (hk : 0 < k) (hu : k ∣ u^2 + 1)
    (hv : k ∣ v^2 + 1) (hle : u ≤ v) :
    let d := k.gcd (v-u)
    k / d ∣ v+u ∧ d.Coprime (k / d) := by
  let d := k.gcd (v-u)
  have hd : d ∣ k := Nat.gcd_dvd_left ..
  have hdiff : d ∣ v-u := Nat.gcd_dvd_right ..
  have hsum : k / d ∣ v+u := by
    have hp := Nat.gcd_pos_of_pos_left (v-u) hk
    apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left hp.ne').mp
    rw [← mul_assoc, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hdiff, mul_comm,
      ← Nat.pow_two_sub_pow_two]
    simpa only [show v^2+1-(u^2+1) = v^2-u^2 by omega] using Nat.dvd_sub hv hu
  refine ⟨hsum, ?_⟩
  -- Any common divisor divides 2u, hence 2. A common factor 2 would force 4 ∣ k.
  let g := d.gcd (k / d)
  have hl : g ∣ d := Nat.gcd_dvd_left ..
  have hr : g ∣ k / d := Nat.gcd_dvd_right ..
  have hc : k.Coprime u := Nat.Coprime.of_dvd hu (dvd_pow_self u (by decide : 2 ≠ 0))
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  have hg : g ∣ 2 := by
    apply (hc.of_dvd_left (hl.trans hd)).dvd_of_dvd_mul_left
    rw [show u*2 = v+u-(v-u) by omega]
    exact Nat.dvd_sub (hr.trans hsum) (hl.trans hdiff)
  change g = 1
  rcases (Nat.dvd_prime Nat.prime_two).mp hg with h | h
  · exact h
  have h4 := mul_dvd_mul hl hr
  rw [h, Nat.mul_div_cancel' hd] at h4
  have hz := Nat.mod_eq_zero_of_dvd (h4.trans hu)
  change (u^2+1) % 4 = 0 at hz
  rw [Nat.add_mod, Nat.pow_mod] at hz
  exact absurd hz ((by decide : ∀ r : Fin 4, (r.val^2 % 4 + 1 % 4) % 4 ≠ 0)
    ⟨u%4, Nat.mod_lt _ (by decide)⟩)

/-- Relative to the least root u, gcd(k,v-u) determines v modulo k. -/
theorem classes_sharp {k : ℕ} (hk : 0 < k) :
    (classes squarePlusOne k).card ≤ k.divisors.card := by
  let S := classes squarePlusOne k
  obtain hs | hs := S.eq_empty_or_nonempty
  · change S.card ≤ _
    simp [hs]
  let u := S.min' hs
  have hu : u ∈ S := S.min'_mem _
  let key (v : ℕ) := k.gcd (v-u)
  have unique (v w : ℕ) (hv : v ∈ S) (hw : w ∈ S) (he : key v = key w) : v ≤ w := by
    have huv : u ≤ v := S.min'_le _ hv
    have huw : u ≤ w := S.min'_le _ hw
    obtain ⟨hsum, hc⟩ := split_root hk (root_dvd hu) (root_dvd hv) huv
    have hs' : k / key v ∣ w+u := by
      rw [he]
      exact (split_root hk (root_dvd hu) (root_dvd hw) huw).1
    have hd' : key v ∣ w-u := by rw [he]; exact Nat.gcd_dvd_right ..
    have hd : key v ∣ v-w := by
      rw [show v-w = v-u-(w-u) by omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_right ..) hd'
    have hq : k / key v ∣ v-w := by
      rw [show v-w = v+u-(w+u) by omega]
      exact Nat.dvd_sub hsum hs'
    have h := hc.mul_dvd_of_dvd_of_dvd hd hq
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h
    have hl := mem_range.mp (mem_filter.mp hv).1
    by_contra! hn
    have := Nat.le_of_dvd (by omega) h
    omega
  refine card_le_card_of_injOn key (fun _ _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hk.ne'⟩) ?_
  intro v hv w hw he
  exact le_antisymm (unique v w hv hw he) (unique w v hw hv he.symm)

end NumberTheory.Counting.RadicalValues
