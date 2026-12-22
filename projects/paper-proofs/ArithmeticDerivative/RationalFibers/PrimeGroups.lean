module

public import ArithmeticDerivative.RationalFibers.Hierarchy

/-!
# The number of competitors at a prime self-power numerator

At height n^n the second group contains exactly twice the number of
odd primes at most n. The same formula works for any fixed prime
self-power numerator once it lies in the ball.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers
open Finset UnitPreimages
open scoped Classical

variable {a n p q : ℕ} {t : ℚ}

private theorem self_lt (hp : 0 < p) (h : p < q) : p^p < q^q :=
  (Nat.pow_lt_pow_left h hp.ne').trans_le (Nat.pow_le_pow_right (hp.trans h) h.le)

private theorem self_le (hp : 0 < p) (hq : 0 < q) : p^p ≤ q^q ↔ p ≤ q := by
  exact ⟨fun h => le_of_not_gt (fun hl => h.not_gt (self_lt hq hl)),
    fun h => h.eq_or_lt.elim (fun he => by rw [he]) fun hl => (self_lt hp hl).le⟩

/-- A single prime self-power on one side forces one on the other. -/
theorem mem_prime_group (hp : p.Prime) (hn : p ≤ n) :
    t ∈ stratum (p^p) (n^n) ↔ t.num.natAbs = p^p ∧
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≤ n ∧ t.den = q^q := by
  have h₀ := hp.pos.trans_le hn
  rw [mem_stratum ((self_le hp.pos h₀).mpr hn)]
  have hf : D (p^p) = p^p := (fixed_iff (pow_ne_zero _ hp.ne_zero)).mpr ⟨p,hp,rfl⟩
  have hpos := pow_pos hp.pos p
  constructor
  · rintro ⟨ht,hd,he⟩
    obtain ⟨k,hu,hv⟩ := (active_iff_products ht.1).mp ht
    rw [selfPowers_iff,he,hf] at hu
    have hk : k = 1 := mul_left_cancel₀ hpos.ne' (hu.2.symm.trans (mul_one _).symm)
    rw [selfPowers_iff,hk,mul_one] at hv
    obtain ⟨q,hq,hq'⟩ := (fixed_iff t.den_nz).mp hv.2
    refine ⟨he,q,hq,?_,(self_le hq.pos h₀).mp (hq' ▸ hd),hq'⟩
    rintro rfl
    have hr := t.reduced
    rw [he,hq',Nat.coprime_self] at hr
    exact (Nat.one_lt_pow hq.ne_zero hq.one_lt).ne' hr
  rintro ⟨he,q,hq,_,hq₁,hq₂⟩
  have ht : t ≠ 0 := Rat.num_ne_zero.mp (Int.natAbs_pos.mp (he ▸ hpos))
  refine ⟨(active_iff_products ht).mpr ⟨1,?_,?_⟩,hq₂ ▸ (self_le hq.pos h₀).mpr hq₁,he⟩
  · rw [selfPowers_iff,he,mul_one]
    exact ⟨hpos,hf⟩
  rw [selfPowers_iff,hq₂,mul_one]
  exact ⟨pow_pos hq.pos _,(fixed_iff (pow_ne_zero _ hq.ne_zero)).mpr ⟨q,hq,rfl⟩⟩

theorem prime_group_card (hp : p.Prime) (hn : p ≤ n) :
    (stratum (p^p) (n^n)).card = 2 * ((primes 1 n).card - 1) := by
  let S : Finset ℤ := {↑(p^p:ℕ),-↑(p^p:ℕ)}
  let P := (primes 1 n).erase p
  let E := P.image (fun q => q^q)
  have hs (a : ℤ) : a ∈ S ↔ a.natAbs = p^p := by simp [S,Int.natAbs_eq_iff]
  have hm (q : ℕ) : q ∈ P ↔ q ≠ p ∧ q.Prime ∧ q ≤ n := by
    simp [P,mem_primes (by decide : 0 < 1)]
  have h : (stratum (p^p) (n^n)).card = (S ×ˢ E).card := by
    apply card_bij (fun t _ => (t.num,t.den))
    · intro t ht
      obtain ⟨he,q,hq,hne,hq₁,hq₂⟩ := (mem_prime_group hp hn).mp ht
      exact mem_product.mpr ⟨(hs _).mpr he,
        mem_image.mpr ⟨q,(hm q).mpr ⟨hne,hq,hq₁⟩,hq₂.symm⟩⟩
    · intro t _ u _ htu
      exact Rat.ext (congrArg Prod.fst htu) (congrArg Prod.snd htu)
    rintro ⟨a,d⟩ had
    obtain ⟨hu,hv⟩ := mem_product.mp had
    have ha := (hs a).mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (show d ∈ E from hv)
    obtain ⟨hne,hq,hqn⟩ := (hm q).mp hq
    let t : ℚ := ⟨a,q^q,pow_ne_zero _ hq.ne_zero,by
      rw [ha]
      exact ((Nat.coprime_primes hp hq).mpr hne.symm).pow _ _⟩
    exact ⟨t,(mem_prime_group hp hn).mpr ⟨ha,q,hq,hne,hqn,rfl⟩,rfl⟩
  have he : E.card = P.card := by
    apply card_image_of_injOn
    intro q hq r hr he
    have hq' := ((hm q).mp hq).2.1.pos
    have hr' := ((hm r).mp hr).2.1.pos
    exact le_antisymm ((self_le hq' hr').mp he.le) ((self_le hr' hq').mp he.ge)
  have hmem : p ∈ primes 1 n := (mem_primes (by decide)).mpr ⟨hp,by simpa⟩
  have ht : (0:ℤ) < ↑(p^p:ℕ) := by exact_mod_cast pow_pos hp.pos p
  have hS : S.card = 2 := card_pair (by omega)
  rw [h,card_product,hS,he,show P = _ from rfl,card_erase_of_mem hmem]

theorem second_block_card (hn : 2 ≤ n) :
    (stratum 4 (n^n)).card = 2 * ((primes 1 n).card - 1) :=
  prime_group_card Nat.prime_two hn

end ArithmeticDerivative.RationalFibers
