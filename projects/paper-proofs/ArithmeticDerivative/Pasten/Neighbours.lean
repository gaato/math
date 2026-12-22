module

public import ArithmeticDerivative.Pasten.Height

/-!
# The exceptional geometry in the half-loss estimate

The second smallest prime costs at most the square root of the radical
unless the triple consists of 1, an odd prime power and its even
neighbour x with rad(x) smaller than the odd prime. In the latter case
divisibility of the weighted derivatives gives a matching obstruction.
-/

@[expose] public section
namespace ArithmeticDerivative.Pasten
open Finset UniqueFactorizationMonoid Generalized

variable {a b x y z q j B n : ℕ}

/-- A pair of consecutive integers where the odd member is a composite
prime power. Either one may be the sum of the triple. -/
def Neighbours (x q j : ℕ) : Prop :=
  q.Prime ∧ 2 < q ∧ 2 ≤ j ∧ (x+1 = q^j ∨ q^j+1 = x)

/-- This is the only case in which the cheap second prime may be missing. -/
def Thin (a b : ℕ) : Prop :=
  ∃ x q j : ℕ, Neighbours x q j ∧ max x (q^j) = a+b ∧ radical x < q ∧
    (a = 1 ∨ b = 1)

theorem Layout.neighbours (t : Layout a b x y 1) :
    (x+1 = y ∨ y+1 = x) ∧ max x y = a+b ∧ (a = 1 ∨ b = 1) := by
  have := t.sum
  have := t.le
  have := t.posX
  have := t.posY
  have hc : a+b ≠ 1 := by omega
  rw [max_def]
  have ht := t.terms (fun n => n ≠ 1)
  split <;> refine ⟨by omega,by omega,?_⟩ <;> by_contra! h <;>
    exact (ht h.1 h.2 hc).2.2 rfl

theorem Layout.prime_radical (t : Layout a b x (q^j) 1) (hq : q.Prime) (hj : 0 < j) :
    radical (a*b*(a+b)) = radical x * q := by
  rw [← t.prod,mul_one,radical_mul (Nat.coprime_iff_isRelPrime.mp t.xy),
    radical_pow_of_prime (Nat.prime_iff.mp hq) hj.ne']
  simp

/-- If q² exceeds the radical, the two odd terms contain only one
distinct prime. Coprimality leaves a single odd prime power. -/
theorem Layout.power_case (ha : 0 < a) (hb : 0 < b) (h : Nonexceptional a b)
    (t : Layout a b x y z) (hx : 2 ∈ x.primeFactors) (hq : q ∈ y.primeFactors)
    (he : q = (y*z).minFac) (hl : radical (a*b*(a+b)) < q^2) :
    ∃ j, y = q^j ∧ z = 1 ∧ Neighbours x q j ∧ radical x < q := by
  obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hneq : 2 ≠ q := fun he => excluded hx t.xy (he.symm ▸ hqd)
  have hn : 2 < q := lt_of_le_of_ne hqp.two_le hneq
  have hs : ∀ r ∈ (y*z).primeFactors, r = q := by
    intro r hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    have hqr : q ≤ r := he.trans_le (Nat.minFac_le_of_dvd hrp.two_le hrd)
    by_contra hne
    apply hl.not_ge
    rw [sq]
    apply (Nat.mul_le_mul_left q hqr).trans
    apply Nat.le_of_dvd (Nat.radical_pos _)
    apply ((Nat.coprime_primes hqp hrp).mpr (Ne.symm hne)).mul_dvd_of_dvd_of_dvd
    · rw [← t.prod,Nat.radical_eq_prod_primeFactors]
      exact dvd_prod_of_mem _ (Nat.primeFactors_mono
        ((dvd_mul_left y x).trans (dvd_mul_right (x*y) z))
        (by rw [t.prod]; positivity) hq)
    rw [← t.prod,mul_assoc,Nat.radical_eq_prod_primeFactors]
    exact dvd_prod_of_mem _ (Nat.primeFactors_mono (dvd_mul_left (y*z) x)
      (by rw [← mul_assoc,t.prod]; positivity) hr)
  have hz : z = 1 := by
    by_contra hne
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hne
    have her := hs r (Nat.mem_primeFactors.mpr ⟨hr,hd.trans (dvd_mul_left z y),
      (Nat.mul_pos t.posY t.posZ).ne'⟩)
    exact excluded hq t.yz (her ▸ hd)
  subst z
  simp only [mul_one] at hs
  have hy : y = q^y.factorization q := by
    apply (Nat.prod_primeFactors_pow_factorization t.posY.ne').trans
    exact prod_eq_single_of_mem q hq fun r hr hne => (hne (hs r hr)).elim
  have hj := hqp.factorization_pos_of_dvd t.posY.ne' hqd
  obtain ⟨hu,_,hh⟩ := t.neighbours
  obtain ⟨na,nb,nc⟩ := h hh
  have hn' : ¬ y.Prime := (t.terms (fun v => ¬v.Prime) na nb nc).2.1
  have hj' : y.factorization q ≠ 1 := by
    intro h1
    rw [hy,h1,pow_one] at hn'
    exact hn' hqp
  refine ⟨_,hy,rfl,⟨hqp,hn,by omega,by rwa [← hy]⟩,?_⟩
  have tr : Layout a b x (q^y.factorization q) 1 := by rwa [← hy]
  rw [tr.prime_radical hqp hj,sq] at hl
  exact lt_of_mul_lt_mul_right hl (Nat.zero_le _)

/-- The integral logarithmic derivative can lose at most one copy of
each distinct prime from the original integer. -/
theorem dvd_radical_deriv (n : ℕ) (f : ℕ → ℤ) :
    (n:ℤ) ∣ (↑(radical n : ℕ):ℤ) * deriv f n := by
  rw [deriv,mul_sum]
  refine Finset.dvd_sum fun p hp => ?_
  rw [← mul_assoc]
  apply dvd_mul_of_dvd_left
  unfold coeff
  rw [← Nat.cast_mul,Int.natCast_dvd_natCast,mul_left_comm]
  apply dvd_mul_of_dvd_right
  have hd : p ∣ radical n := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact dvd_prod_of_mem _ hp
  exact (dvd_of_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm).trans
    (mul_dvd_mul_right hd _)

theorem Layout.one_deriv (t : Layout a b x y 1) (ha : 0 < a) (hb : 0 < b)
    {f : ℕ → ℤ} (h : AdditiveAt a b f) (hw : W a b f ≠ 0) :
    deriv f x = deriv f y ∧ deriv f y ≠ 0 := by
  have ht := t.neighbours
  have hx := t.le
  have hc : 1 < a+b := by omega
  have he : deriv f a = 0 ∨ deriv f b = 0 := by
    rcases ht.2.2 with rfl|rfl <;> simp
  have ha' : deriv f (a+b) ≠ 0 := by
    intro hz
    apply hw
    unfold W
    rw [← h] at hz
    rcases he with he|he <;> rw [show deriv f a = 0 by omega,show deriv f b = 0 by omega] <;> simp
  have h₁ : ∀ n, 1 < n → (n = a ∨ n = b ∨ n = a+b) → deriv f n = deriv f (a+b) := by
    intro n hn h'
    rcases h' with rfl|rfl|rfl
    · have hb' : b = 1 := by omega
      rw [← h,hb',deriv_one,add_zero]
    · have ha' : a = 1 := by omega
      rw [← h,ha',deriv_one,zero_add]
    rfl
  have h₂ := t.terms (fun n => n = a ∨ n = b ∨ n = a+b) (by simp) (by simp) (by simp)
  by_cases h3 : a+b = 2
  · have : a = 1 := by omega
    have : b = 1 := by omega
    apply (hw _).elim
    simp [W,show a = 1 by omega,show b = 1 by omega]
  rw [h₁ x (by omega) h₂.1,h₁ y (by omega) h₂.2.1]
  exact ⟨rfl,ha'⟩

/-- A lower bound for every witness on an odd prime power and its neighbour. -/
theorem neighbour_lower (ha : 0 < a) (hb : 0 < b) (t : Layout a b x (q^j) 1)
    (hq : q.Prime) (hs : Small a b B) : x ≤ radical x * j * B := by
  obtain ⟨f,hf,hadd,hw⟩ := hs
  obtain ⟨he,hne⟩ := t.one_deriv ha hb hadd hw
  have hd := dvd_radical_deriv x f
  rw [he] at hd
  have hd' := dvd_mul_of_dvd_right hd (q:ℤ)
  rw [mul_left_comm,prime_mul_deriv_pow _ hq] at hd'
  have hn : f q ≠ 0 := by
    intro h
    have heq := prime_mul_deriv_pow f hq j
    rw [h,mul_zero,mul_zero] at heq
    exact mul_ne_zero (by exact_mod_cast hq.ne_zero) hne heq
  have hj : 0 < j := by
    by_contra! hj
    rw [Nat.eq_zero_of_le_zero hj,pow_zero,deriv_one] at hne
    exact hne rfl
  rw [mul_left_comm (↑(radical x : ℕ):ℤ),← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at hd'
  have hpos := Nat.radical_pos x
  have hl := t.xy.dvd_of_dvd_mul_left hd'
  rw [← mul_assoc] at hl
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hpos hj) (Int.natAbs_pos.mpr hn)) hl).trans
    (Nat.mul_le_mul_left _ (hf q))

theorem Neighbours.layout (h : Neighbours x q j) :
    ∃ b : ℕ, 0 < b ∧ Nonexceptional 1 b ∧ Layout 1 b x (q^j) 1 ∧ max x (q^j) = 1+b := by
  obtain ⟨hq,hq',hj,he⟩ := h
  have hl : 9 ≤ q^j := (Nat.pow_le_pow_left (by omega : 3 ≤ q) 2).trans
    (Nat.pow_le_pow_right hq.pos hj)
  have hodd : Odd (q^j) := (hq.odd_of_ne_two (by omega)).pow
  obtain ⟨u,hu⟩ := hodd
  have hx : ¬x.Prime := by
    intro hp
    have := hp.eq_two_or_odd
    omega
  have hy : ¬ (q^j).Prime := by
    intro hp
    have := (Nat.dvd_prime hp).mp (dvd_pow_self q (by omega : j ≠ 0))
    have ht : q < q^j := by
      simpa using Nat.pow_lt_pow_right hq.one_lt (by omega : 1 < j)
    omega
  rcases he with he|he
  · have ht := (Pasten.layout (a := 1) (b := x) one_pos (by omega)
      (Nat.coprime_one_left _)).swap.flip
    rw [show 1+x = q^j by omega] at ht
    exact ⟨x,by omega,fun _ => ⟨Nat.not_prime_one,hx,by rwa [show 1+x = q^j by omega]⟩,
      ht,by omega⟩
  have ht := (Pasten.layout (a := 1) (b := q^j) one_pos (by omega)
    (Nat.coprime_one_left _)).flip.swap.flip
  rw [show 1+q^j = x by omega] at ht
  exact ⟨q^j,by omega,fun _ => ⟨Nat.not_prime_one,hy,by rwa [show 1+q^j = x by omega]⟩,
    ht,by omega⟩

theorem Layout.reverse {x y z : ℕ} (t : Layout a b x y z) : Layout b a x y z :=
  ⟨t.posX,t.posY,t.posZ,t.xy,t.xz,t.yz,by rw [mul_comm b,add_comm b,t.prod],
    by rw [add_comm b,t.sum],by rw [add_comm b]; exact t.top,
    fun P h₁ h₂ h₃ => t.terms P h₂ h₁ (by rwa [add_comm])⟩

theorem Neighbours.layout_of_unit (h : Neighbours x q j)
    (hm : max x (q^j) = a+b) (hu : a = 1 ∨ b = 1) : Layout a b x (q^j) 1 := by
  obtain ⟨b',_,_,t,hm'⟩ := h.layout
  rcases hu with rfl|rfl
  · rwa [show b = b' by omega]
  · rw [show a = b' by omega]
    exact t.reverse

end ArithmeticDerivative.Pasten
