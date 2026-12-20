module

public import ArithmeticDerivative.Pasten.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# A box avoiding the degenerate sublattice

The values at one prime from each of two different terms have full
width. At all remaining primes with a nonzero logarithmic residue
we take at most one representative per residue class. If a difference
has zero Wronskian and preserves the sum, the latter coordinates vanish.
The untouched third term then forces the common slope to vanish.
-/

@[expose] public section
namespace ArithmeticDerivative.Pasten

open Finset Generalized

variable {a b x y z n p q r B : ℕ} {f : ℕ → ℤ}

/-- The terms of a primitive sum, in any order. -/
structure Layout (a b x y z : ℕ) : Prop where
  posX : 0 < x
  posY : 0 < y
  posZ : 0 < z
  xy : x.Coprime y
  xz : x.Coprime z
  yz : y.Coprime z
  prod : x*y*z = a*b*(a+b)
  sum : x+y+z = a+b+(a+b)
  top : x = a+b ∨ y = a+b ∨ z = a+b
  terms : ∀ P : ℕ → Prop, P a → P b → P (a+b) → P x ∧ P y ∧ P z

theorem layout (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Layout a b a b (a+b) :=
  ⟨ha,hb,by omega,hab,by simpa using hab,by simpa using hab.symm,rfl,rfl,.inr (.inr rfl),
    fun _ h₁ h₂ h₃ => ⟨h₁,h₂,h₃⟩⟩

theorem Layout.swap (t : Layout a b x y z) : Layout a b y x z :=
  ⟨t.posY,t.posX,t.posZ,t.xy.symm,t.yz,t.xz,by rw [mul_comm y,t.prod],
    by rw [add_comm y,t.sum],by have := t.top; omega,
    fun P h₁ h₂ h₃ =>
      let h := t.terms P h₁ h₂ h₃
      ⟨h.2.1,h.1,h.2.2⟩⟩

theorem Layout.flip (t : Layout a b x y z) : Layout a b x z y :=
  ⟨t.posX,t.posZ,t.posY,t.xz,t.xy,t.yz.symm,by rw [mul_right_comm,t.prod],
    by rw [add_right_comm,t.sum],by have := t.top; omega,
    fun P h₁ h₂ h₃ =>
      let h := t.terms P h₁ h₂ h₃
      ⟨h.1,h.2.2,h.2.1⟩⟩

theorem excluded (hp : p ∈ x.primeFactors) (h : x.Coprime y) : ¬p ∣ y := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact hp.coprime_iff_not_dvd.mp (h.coprime_dvd_left hd)

private theorem isolated (hp : p ∈ n.primeFactors) (hq : ¬q ∣ n)
    (hf : ∀ r, r ≠ p → r ≠ q → f r = 0) (hd : deriv f n = 0) : f p = 0 := by
  rw [deriv,sum_eq_single_of_mem p hp] at hd
  · exact (mul_eq_zero.mp hd).resolve_left (coeff_pos hp).ne'
  intro r hr hrp
  rw [hf r hrp (fun he => hq (he ▸ Nat.dvd_of_mem_primeFactors hr)),mul_zero]

theorem Layout.vanish (t : Layout a b x y z) (hp : p ∈ x.primeFactors)
    (hq : q ∈ y.primeFactors) (hf : ∀ r, r ≠ p → r ≠ q → f r = 0)
    {k : ℤ} (ha : deriv f a = a*k) (hb : deriv f b = b*k)
    (hc : deriv f (a+b) = (↑(a+b : ℕ):ℤ)*k) : f = 0 := by
  obtain ⟨hx,hy,hz⟩ := t.terms (fun n => deriv f n = (n:ℤ)*k) ha hb hc
  have he : deriv f z = 0 := by
    refine sum_eq_zero fun r hr => ?_
    have hd := Nat.dvd_of_mem_primeFactors hr
    rw [hf r (fun h => excluded hp t.xz (h ▸ hd)) (fun h => excluded hq t.yz (h ▸ hd)),
      mul_zero]
  rw [he] at hz
  have hk := (mul_eq_zero.mp hz.symm).resolve_left (Int.natCast_ne_zero.mpr t.posZ.ne')
  rw [hk,mul_zero] at hx hy
  funext r
  by_cases hr : r = p
  · exact hr.symm ▸ isolated hp (excluded hq t.xy.symm) hf hx
  by_cases hr' : r = q
  · exact hr'.symm ▸ isolated hq (excluded hp t.xy) (fun i hi hj => hf i hj hi) hy
  exact hf r hr hr'

def freePrimes (n p q : ℕ) : Finset ℕ :=
  {r ∈ n.primeFactors | r ≠ p ∧ r ≠ q ∧ ¬ r ∣ n.factorization r}

def total (a b : ℕ) : ℕ := D a + D b + D (a+b)

private theorem interval (hf : ∀ p, 0 ≤ f p ∧ f p ≤ B) (n : ℕ) :
    0 ≤ deriv f n ∧ deriv f n ≤ (B:ℤ) * D n := by
  refine ⟨sum_nonneg fun p hp => mul_nonneg (coeff_pos hp).le (hf p).1,?_⟩
  rw [deriv,← deriv_ordinary,deriv,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_one,mul_comm (B:ℤ)]
  exact mul_le_mul_of_nonneg_left (hf p).2 (coeff_pos hp).le

private def defect (a b B : ℕ) (f : ℕ → ℤ) : ℤ :=
  deriv f a + deriv f b + ((B:ℤ)*D (a+b) - deriv f (a+b))

private theorem defect_bounds (hf : ∀ p, 0 ≤ f p ∧ f p ≤ B) :
    0 ≤ defect a b B f ∧ defect a b B f ≤ ↑(B * total a b : ℕ) := by
  have ha := interval hf a
  have hb := interval hf b
  have hc := interval hf (a+b)
  unfold defect total
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,mul_add,mul_add]
  omega

/-- A box of integer weights with a specified number of choices in each coordinate. -/
private abbrev Digits (s : Finset ℕ) (w : ℕ → ℕ) := (r : ↥s) → Fin (w r)

private def weight {s : Finset ℕ} {w : ℕ → ℕ} (u : Digits s w) (r : ℕ) : ℤ :=
  if h : r ∈ s then ((u ⟨r,h⟩).val : ℤ) else 0

private theorem weight_lt {s : Finset ℕ} {w : ℕ → ℕ} (u : Digits s w) (hr : r ∈ s) :
    0 ≤ weight u r ∧ weight u r < ↑(w r) := by
  simp only [weight,dite_eq_left hr]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (u ⟨r,hr⟩).isLt⟩

private theorem weight_inj {s : Finset ℕ} {w : ℕ → ℕ} {u v : Digits s w}
    (h : weight u - weight v = 0) : u = v := by
  funext r
  have he := congrFun (sub_eq_zero.mp h) r.val
  simp only [weight,dite_eq_left r.property] at he
  exact Fin.ext (Int.ofNat_inj.mp he)

/-- If no small nondegenerate derivative exists, all these digit strings
have distinct defects. -/
theorem box (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (t : Layout a b x y z) (hp : p ∈ x.primeFactors) (hq : q ∈ y.primeFactors)
    (h : ¬ Small a b B) :
    (B+1)^2 * (∏ r ∈ freePrimes (a*b*(a+b)) p q, min (B+1) r) ≤ B * total a b + 1 := by
  let n := a*b*(a+b)
  have hn : 0 < n := by unfold n; positivity
  let s := freePrimes n p q
  let S := insert p (insert q s)
  let w (r : ℕ) := if r ∈ s then min (B+1) r else B+1
  have hw (u : Digits S w) (r : ℕ) : 0 ≤ weight u r ∧ weight u r ≤ B := by
    by_cases hr : r ∈ S
    · have hle : w r ≤ B+1 := by unfold w; split <;> omega
      have hu := weight_lt u hr
      omega
    simp [weight,hr]
  let code (u : Digits S w) : Fin (B * total a b + 1) :=
    ⟨(defect a b B (weight u)).toNat,by
      have he := defect_bounds (a := a) (b := b) (hw u)
      omega⟩
  have inj : Function.Injective code := by
    intro u v he
    have h₁ := defect_bounds (a := a) (b := b) (hw u)
    have h₂ := defect_bounds (a := a) (b := b) (hw v)
    have hd : defect a b B (weight u) = defect a b B (weight v) := by
      have hv := congrArg Fin.val he
      change (defect a b B (weight u)).toNat = (defect a b B (weight v)).toNat at hv
      omega
    let g := weight u - weight v
    have hg : AdditiveAt a b g := by
      unfold AdditiveAt g
      simp only [deriv_sub]
      unfold defect at hd
      omega
    have hz : W a b g = 0 := by
      by_contra hh
      refine h ⟨g,fun r => ?_,hg,hh⟩
      have hu := hw u r
      have hv := hw v r
      rw [show g r = weight u r - weight v r from rfl]
      omega
    have hdvd := hg.product_dvd ha hab hz
    obtain ⟨k,h₁,h₂,h₃⟩ := hg.common ha hab hz
    apply weight_inj
    refine t.vanish hp hq (f := g) ?_ h₁ h₂ h₃
    intro r hpr hqr
    by_cases hr : r ∈ s
    · obtain ⟨hrn,_,_,hnd⟩ := mem_filter.mp hr
      have hrp := (Nat.mem_primeFactors.mp hrn).1
      have hh := (hrp.coprime_iff_not_dvd.mpr hnd).isCoprime.dvd_of_dvd_mul_left
        (residue hn hrp hdvd)
      have hrs : r ∈ S := by simp [S,hr]
      have hwu := weight_lt u hrs
      have hwv := weight_lt v hrs
      have hle : w r ≤ r := by simp [w,hr]
      have hlt : (g r).natAbs < r := by
        rw [show g r = weight u r - weight v r from rfl]
        omega
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hh) hlt)
    have hrs : r ∉ S := by simp [S,hr,hpr,hqr]
    simp [g,weight,hrs]
  have hc := Fintype.card_le_of_injective code inj
  have hpq : p ≠ q := fun he => excluded hp t.xy (he.symm ▸ Nat.dvd_of_mem_primeFactors hq)
  have hp' : p ∉ s := by simp [s,freePrimes]
  have hq' : q ∉ s := by simp [s,freePrimes]
  have hw' : ∏ r ∈ s, w r = ∏ r ∈ s, min (B+1) r :=
    prod_congr rfl (fun r hr => by simp [w,hr])
  simp only [Digits,Fintype.card_pi,Fintype.card_fin,prod_coe_sort S w] at hc
  rw [show S = insert p (insert q s) from rfl,
    prod_insert (by simp [hpq,hp']),prod_insert hq',hw',
    show w p = B+1 by simp [w,hp'],show w q = B+1 by simp [w,hq'],← mul_assoc,← sq] at hc
  exact hc

private theorem min_prod (s : Finset ℕ) (B : ℕ) (h : ∀ p ∈ s, 0 < p) :
    min (B+1) (∏ r ∈ s, r) ≤ ∏ r ∈ s, min (B+1) r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    have hr' := h r (mem_insert_self ..)
    specialize ih fun i hi => h i (mem_insert_of_mem hi)
    have hs : 0 < ∏ i ∈ s, i := prod_pos fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert hr,prod_insert hr]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    rcases le_total (B+1) r with he|he
    · rw [min_eq_left he]
      exact (min_le_left ..).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [min_eq_right he]
    rcases le_total (B+1) (∏ i ∈ s, i) with he'|he'
    · rw [min_eq_left he']
      exact (min_le_left ..).trans (Nat.le_mul_of_pos_left _ hr')
    rw [min_eq_right he']
    exact min_le_right ..

theorem box_bound (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (t : Layout a b x y z) (hp : p ∈ x.primeFactors) (hq : q ∈ y.primeFactors)
    (h : ¬ Small a b B) :
    (B+1) * (∏ r ∈ freePrimes (a*b*(a+b)) p q, min (B+1) r) ≤ total a b := by
  have hh := box ha hb hab t hp hq h
  rw [sq,mul_assoc] at hh
  have ht : 0 < total a b := Nat.add_pos_right _ (D_pos (by omega : 1 < a+b))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B+1 by omega)
  rw [add_mul B 1 (total a b),one_mul]
  omega

/-- The full product retains information on the size distribution of the prime factors. -/
theorem energy_box (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (t : Layout a b x y z) (hp : p ∈ x.primeFactors) (hq : q ∈ y.primeFactors) :
    ∃ e : ℕ, energy a b = ↑e ∧ 0 < e ∧ Small a b e ∧
      e * (∏ r ∈ freePrimes (a*b*(a+b)) p q, min e r) ≤ total a b := by
  classical
  have hf : ∃ B, Small a b B := by
    refine ⟨total a b,?_⟩
    by_contra hh
    have he := box_bound ha hb hab t hp hq hh
    have hu := Nat.le_mul_of_pos_right (total a b+1) (show
        0 < ∏ r ∈ freePrimes (a*b*(a+b)) p q, min (total a b+1) r from
      prod_pos fun r hr => lt_min (Nat.succ_pos _)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos)
    exact (Nat.not_succ_le_self _) (hu.trans he)
  have hn : 0 < Nat.find hf := Nat.pos_of_ne_zero fun h =>
    not_small_zero a b (h ▸ Nat.find_spec hf)
  refine ⟨Nat.find hf,by rw [energy,dite_eq_left hf],hn,Nat.find_spec hf,?_⟩
  have hh := box_bound ha hb hab t hp hq (Nat.find_min hf (Nat.sub_lt hn Nat.one_pos))
  rwa [Nat.sub_add_cancel hn] at hh

theorem energy_bound (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (t : Layout a b x y z) (hp : p ∈ x.primeFactors) (hq : q ∈ y.primeFactors) :
    ∃ e : ℕ, energy a b = ↑e ∧ 0 < e ∧ Small a b e ∧
      (e^2 ≤ total a b ∨ e * (∏ r ∈ freePrimes (a*b*(a+b)) p q, r) ≤ total a b) := by
  obtain ⟨e,he,hpos,hsmall,hle⟩ := energy_box ha hb hab t hp hq
  refine ⟨e,he,hpos,hsmall,?_⟩
  let s := freePrimes (a*b*(a+b)) p q
  have hm := min_prod s (e-1) (fun _ hr =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos)
  rw [Nat.sub_add_cancel hpos] at hm
  have h := (Nat.mul_le_mul_left e hm).trans hle
  rcases le_total e (∏ r ∈ s, r) with hh|hh
  · left
    rwa [min_eq_left hh,← sq] at h
  · right
    rwa [min_eq_right hh] at h

end ArithmeticDerivative.Pasten
