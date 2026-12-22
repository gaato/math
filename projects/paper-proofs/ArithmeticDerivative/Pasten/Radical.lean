module

public import ArithmeticDerivative.Pasten.Box
public import ArithmeticDerivative.Questions.Addition.Radical

/-!
# Radical retained by the box

One of the two unrestricted primes can be 2. For the other, the
smaller of the least prime factors of the two odd terms has square
at most the radical. If one term is 1 the other odd term is composite
outside Pasten's exceptions, so the square is at most the height.
-/

@[expose] public section
namespace ArithmeticDerivative.Pasten

open Finset UniqueFactorizationMonoid

variable {a b x y z p q n : ℕ}

/-- Exclude permutations of (1,N,q) with q prime. -/
def Nonexceptional (a b : ℕ) : Prop :=
  a = 1 ∨ b = 1 → ¬a.Prime ∧ ¬b.Prime ∧ ¬(a+b).Prime

theorem Layout.le (t : Layout a b x y z) : x ≤ a+b ∧ y ≤ a+b ∧ z ≤ a+b :=
  t.terms (fun v => v ≤ a+b) (by omega) (by omega) le_rfl

private theorem least_mem (hy : 0 < y) (h : y ≠ 1) : y.minFac ∈ y.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd y,hy.ne'⟩

private theorem pair_le (t : Layout a b x y z) (hy : y ≠ 1) (hz : z ≠ 1)
    (hl : y.minFac ≤ z.minFac) : y.minFac ^ 2 ≤ radical (a*b*(a+b)) := by
  have hy' := least_mem t.posY hy
  have hz' := least_mem t.posZ hz
  have hp := t.posX
  have h₁ := t.posY
  have h₂ := t.posZ
  have hcop := t.yz.of_dvd (Nat.minFac_dvd y) (Nat.minFac_dvd z)
  rw [← t.prod,sq]
  refine (Nat.mul_le_mul_left _ hl).trans
    (Nat.le_of_dvd (Nat.radical_pos _) (hcop.mul_dvd_of_dvd_of_dvd ?_ ?_))
  · rw [Nat.radical_eq_prod_primeFactors]
    exact dvd_prod_of_mem _ (Nat.primeFactors_mono
      ((dvd_mul_left y x).trans (dvd_mul_right (x*y) z)) (by positivity) hy')
  · rw [Nat.radical_eq_prod_primeFactors]
    exact dvd_prod_of_mem _ (Nat.primeFactors_mono (dvd_mul_left z (x*y)) (by positivity) hz')

private theorem single_le (ha : 0 < a) (hb : 0 < b) (h : Nonexceptional a b)
    (t : Layout a b x y z) (hz : z = 1) :
    y ≠ 1 ∧ y.minFac ^ 2 ≤ a+b := by
  have he : a = 1 ∨ b = 1 := by
    by_contra! he
    exact (t.terms (fun v => v ≠ 1) he.1 he.2 (by omega)).2.2 hz
  obtain ⟨na,nb,nc⟩ := h he
  have hc : a+b ≠ 2 := fun hx => nc (hx.symm ▸ Nat.prime_two)
  have hsum := t.sum
  have hle := t.le
  exact ⟨by omega,(Nat.minFac_sq_le_self t.posY
    (t.terms (fun v => ¬ v.Prime) na nb nc).2.1).trans hle.2.1⟩

theorem even_layout (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ∃ x y z : ℕ, Layout a b x y z ∧ 2 ∈ x.primeFactors ∧ z ≤ y ∧ a+b ≤ 2*y := by
  have he : ∃ x y z : ℕ, Layout a b x y z ∧ 2 ∈ x.primeFactors := by
    have t := layout ha hb hab
    by_cases h₁ : 2 ∣ a
    · exact ⟨_,_,_,t,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h₁,ha.ne'⟩⟩
    by_cases h₂ : 2 ∣ b
    · exact ⟨_,_,_,t.swap,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h₂,hb.ne'⟩⟩
    exact ⟨_,_,_,t.flip.swap,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩⟩
  obtain ⟨x,y,z,t,hx⟩ := he
  have := t.sum
  have := t.le
  rcases le_total z y with h|h
  · exact ⟨_,_,_,t,hx,h,by omega⟩
  exact ⟨_,_,_,t.flip,hx,h,by omega⟩

theorem chosen (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) :
    ∃ x y z q : ℕ, Layout a b x y z ∧ 2 ∈ x.primeFactors ∧ q ∈ y.primeFactors ∧
      q = (y*z).minFac := by
  obtain ⟨x,y,z,t,hx,hz,_⟩ := even_layout ha hb hab
  have hy : y ≠ 1 := by
    intro he
    exact (single_le ha hb h t (by have := t.posZ; omega)).1 he
  have hp := Nat.minFac_prime (show y*z ≠ 1 by
    have := Nat.le_mul_of_pos_right y t.posZ
    have := t.posY
    omega)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (y*z)) with h₁|h₁
  · exact ⟨_,_,_,_,t,hx,Nat.mem_primeFactors.mpr ⟨hp,h₁,t.posY.ne'⟩,rfl⟩
  exact ⟨_,_,_,_,t.flip,hx,Nat.mem_primeFactors.mpr ⟨hp,h₁,t.posZ.ne'⟩,by rw [mul_comm]⟩

theorem anchors (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) :
    ∃ x y z q : ℕ, Layout a b x y z ∧ 2 ∈ x.primeFactors ∧ q ∈ y.primeFactors ∧
      q^2 ≤ max (radical (a*b*(a+b))) (a+b) := by
  obtain ⟨x,y,z,q,t,hx,hq,he⟩ := chosen ha hb hab h
  obtain ⟨hqp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hy : y ≠ 1 := fun hv => hqp.not_dvd_one (hv ▸ hd)
  have hf : q = y.minFac := le_antisymm
    (he.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime hy).two_le
      ((Nat.minFac_dvd y).trans (dvd_mul_right y z))))
    (Nat.minFac_le_of_dvd hqp.two_le hd)
  refine ⟨_,_,_,_,t,hx,hq,?_⟩
  rw [hf]
  by_cases hz : z = 1
  · exact le_max_of_le_right (single_le ha hb h t hz).2
  refine le_max_of_le_left (pair_le t hy hz ?_)
  rw [← hf,he]
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime hz).two_le
    ((Nat.minFac_dvd z).trans (dvd_mul_left z y))

/-- The primes which disappear from the ordinary logarithmic derivative. -/
def hidden (n : ℕ) : Finset ℕ :=
  {p ∈ n.primeFactors | p ∣ n.factorization p}

theorem hidden_bound (hn : 0 < n) (k : ℕ) :
    (∏ p ∈ hidden n, p)^k ≤ (k.factorial)^k * n := by
  let s := hidden n
  let low := {p ∈ s | p ≤ k}
  let high := {p ∈ s | ¬ p ≤ k}
  have hl : (∏ p ∈ low, p) ≤ k.factorial := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.factorial_pos k) (Nat.prod_primeFactors_dvd _))
    apply prod_le_prod_of_subset_of_one_le _ (fun _ hv _ =>
      (Nat.prime_of_mem_primeFactors hv).pos)
    intro p hp
    obtain ⟨hs,hk⟩ := mem_filter.mp hp
    have hq := Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
    exact Nat.mem_primeFactors.mpr
      ⟨hq,Nat.dvd_factorial hq.pos hk,(Nat.factorial_pos k).ne'⟩
  have hu : (∏ p ∈ high, p)^k ≤ n := by
    rw [← prod_pow]
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').ge
    refine le_trans ?_ (prod_le_prod_of_subset_of_one_le (s := high) ?_ ?_)
    · refine prod_le_prod fun p hp => ?_
      obtain ⟨hs,hk⟩ := mem_filter.mp hp
      obtain ⟨hm,hd⟩ := mem_filter.mp hs
      obtain ⟨hq,hp',_⟩ := Nat.mem_primeFactors.mp hm
      exact Nat.pow_le_pow_right hq.pos ((le_of_not_ge hk).trans
        (Nat.le_of_dvd (hq.factorization_pos_of_dvd hn.ne' hp') hd))
    · exact fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
    · exact fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  rw [← prod_filter_mul_prod_filter_not (hidden n) (fun p => p ≤ k),mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl k) hu

theorem radical_eq (hn : 0 < n) :
    radical n = (L n).den * (∏ r ∈ hidden n, r) := by
  rw [Nat.radical_eq_prod_primeFactors,den_L_eq_prod hn,mul_comm,hidden]
  exact (prod_filter_mul_prod_filter_not _ (fun r => r ∣ n.factorization r) _).symm

theorem den_le (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    (L n).den ≤ p*q*(∏ r ∈ freePrimes n p q, r) := by
  let s := freePrimes n p q
  have hs : ∏ r ∈ insert p (insert q s), r = p*q*(∏ r ∈ s, r) := by
    rw [prod_insert (by simp [s,freePrimes,hne]),prod_insert (by simp [s,freePrimes]),mul_assoc]
  rw [den_L_eq_prod hn,← hs]
  apply prod_le_prod_of_subset_of_one_le
  · intro r hr
    obtain ⟨hr',hd⟩ := mem_filter.mp hr
    by_cases h₁ : r = p
    · simp [h₁]
    by_cases h₂ : r = q
    · simp [h₂]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hr',h₁,h₂,hd⟩))
  · intro r hr _
    rcases mem_insert.mp hr with rfl|hr
    · exact hp
    rcases mem_insert.mp hr with rfl|hr
    · exact hq
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos

theorem radical_bound (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) (k : ℕ) :
    (radical n)^k ≤ (p*q*(∏ r ∈ freePrimes n p q, r)*k.factorial)^k * n := by
  rw [radical_eq hn,mul_pow,mul_pow (_ * _ * _) k.factorial,mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (den_le hn hp hq hne) k) (hidden_bound hn k)

/-- Retain the second prime explicitly to track the loss when one of
the three terms is 1. -/
theorem energy_radical_of_layout (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (t : Layout a b x y z) (hx : 2 ∈ x.primeFactors) (hq : q ∈ y.primeFactors)
    {U : ℕ} (hl : q^2 ≤ U) (k : ℕ) :
    ∃ e : ℕ, energy a b = ↑e ∧ 0 < e ∧ Small a b e ∧
      (e^2 ≤ total a b ∨
        (e * radical (a*b*(a+b)))^(2*k) ≤
          ((2*k.factorial*total a b)^2 * U)^k * (a+b)^6) := by
  have hne : 2 ≠ q := fun he => excluded hx t.xy (he.symm ▸ Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨e,he,hpos,hsmall,hle⟩ := energy_bound ha hb hab t hx hq
  refine ⟨e,he,hpos,hsmall,hle.imp_right fun hM => ?_⟩
  let n := a*b*(a+b)
  have hn : 0 < n := by unfold n; positivity
  have h₁ := radical_bound hn Nat.zero_lt_two (Nat.prime_of_mem_primeFactors hq).pos hne k
  have h₂ : (e * radical n)^k ≤ (2*k.factorial*total a b*q)^k * (a+b)^3 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul_left (e^k) h₁).trans ?_
    rw [← mul_assoc,← mul_pow]
    apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_left
      refine le_trans ?_ (Nat.mul_le_mul_right q (Nat.mul_le_mul_left (2*k.factorial) hM))
      unfold n
      exact le_of_eq (by ring)
    · rw [show 3 = 2+1 from rfl,pow_succ,sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  rw [mul_comm 2 k,pow_mul]
  refine (Nat.pow_le_pow_left h₂ 2).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 2,pow_mul,mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) k)

/-- Finite reduction of the minimum-norm problem, with no asymptotic
hypothesis and no abc input. -/
theorem energy_radical (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) (k : ℕ) :
    ∃ e : ℕ, energy a b = ↑e ∧ 0 < e ∧ Small a b e ∧
      (e^2 ≤ total a b ∨
        (e * radical (a*b*(a+b)))^(2*k) ≤
          ((2*k.factorial*total a b)^2 * max (radical (a*b*(a+b))) (a+b))^k * (a+b)^6) := by
  obtain ⟨x,y,z,q,t,hx,hq,hl⟩ := anchors ha hb hab h
  exact energy_radical_of_layout ha hb hab t hx hq hl k

def retained (n p q : ℕ) : ℕ := ∏ r ∈ freePrimes n p q, r

theorem retained_pos (n p q : ℕ) : 0 < retained n p q :=
  prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos

theorem dvd_retained {r : ℕ} (hn : 0 < n) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) (he : ¬r ∣ n.factorization r) : r ∣ retained n p q := by
  have hd : r ∣ n := by
    by_contra h
    exact he (by rw [Nat.factorization_eq_zero_of_not_dvd h]; exact dvd_zero _)
  exact dvd_prod_of_mem _ (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,hn.ne'⟩,hrp,hrq,he⟩ : r ∈ freePrimes n p q)

end ArithmeticDerivative.Pasten
