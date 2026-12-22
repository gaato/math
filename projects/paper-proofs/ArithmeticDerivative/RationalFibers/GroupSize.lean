module

public import ArithmeticDerivative.RationalFibers.Hierarchy
public import NumberTheory.Counting.SelfPowers.Squeeze

/-!
# The number of targets in every group of large fibers

For a fixed numerator magnitude a with D(a)=ak the denominators are
the products of k prime self-powers coprime to a. Either sign is
possible for every one of these denominators.
-/

@[expose] public section
namespace ArithmeticDerivative.RationalFibers
open Finset Filter Topology UnitPreimages NumberTheory.Counting.SelfPowers
open scoped Classical

variable {t : ℚ} {N a k : ℕ}

theorem stratum_products (ha : 0 < a) (he : D a = a*k) (hN : a ≤ N) :
    t ∈ stratum a N ↔ t.num.natAbs = a ∧ t.den ∈ products a k N := by
  rw [mem_stratum hN,mem_products]
  constructor
  · rintro ⟨ht,hd,hn⟩
    obtain ⟨j,hj,h⟩ := (active_iff_products ht.1).mp ht
    rw [selfPowers_iff,hn,he] at hj
    have hk : k = j := Nat.eq_of_mul_eq_mul_left ha hj.2
    exact ⟨hn,hd,hn ▸ t.reduced,hk ▸ h⟩
  rintro ⟨hn,hd,_,hf⟩
  have hp : 0 < t.num.natAbs := hn ▸ ha
  have ht := Rat.num_ne_zero.mp (Int.natAbs_pos.mp hp)
  exact ⟨(active_iff_products ht).mpr ⟨k,selfPowers_iff.mpr ⟨hp,by rw [hn,he]⟩,hf⟩,hd,hn⟩

theorem stratum_card (ha : 0 < a) (he : D a = a*k) (hN : a ≤ N) :
    (stratum a N).card = 2 * (products a k N).card := by
  let S : Finset ℤ := {↑a,-↑a}
  have hs (x : ℤ) : x ∈ S ↔ x.natAbs = a := by simp [S,Int.natAbs_eq_iff]
  have hc : S.card = 2 := card_pair (by omega)
  rw [← hc,← card_product]
  apply card_bij (fun t _ => (t.num,t.den))
  · intro t ht
    rw [mem_product,hs]
    exact (stratum_products ha he hN).mp ht
  · intro t _ u _ h
    exact Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rintro ⟨x,d⟩ h
  obtain ⟨hx,hd⟩ := mem_product.mp h
  have hx' : x.natAbs = a := (hs x).mp hx
  have hd' : d ∈ products a k N := hd
  let t : ℚ := ⟨x,d,(mem_Ioc.mp (mem_filter.mp hd').1).1.ne',by
    rw [hx']
    exact (mem_products.mp hd').2.1⟩
  exact ⟨t,(stratum_products ha he hN).mpr ⟨hx',hd'⟩,rfl⟩

/-- For a fixed active numerator magnitude, the size of the group
divided by (log N / (log log N)²)^k tends to 2/(k!)². -/
theorem stratum_size (ha : 0 < a) (he : D a = a*k) :
    Tendsto (fun N => ((stratum a N).card:ℝ) / size N ^ k) atTop
      (𝓝 (2 / (k.factorial:ℝ)^2)) := by
  have h := (products_limit ha k).const_mul 2
  rw [← mul_div_assoc,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with N hN
  rw [stratum_card ha he hN,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

end ArithmeticDerivative.RationalFibers
