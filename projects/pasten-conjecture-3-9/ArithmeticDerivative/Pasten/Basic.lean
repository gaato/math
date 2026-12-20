module

public import ArithmeticDerivative.Generalized.Basic

/-!
# Minimum norm of a derivative on an additive triple

Only the values at primes dividing one of the terms matter. We use
integer weights on naturals for ease of summation and extend by zero
in the finite constructions. The minimum is infinite if no admissible
choice exists.
-/

@[expose] public section
namespace ArithmeticDerivative.Pasten

open Finset Generalized

variable {a b n p B : ℕ} {f g : ℕ → ℤ}

def deriv (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, coeff n p * f p

theorem coeff_pos (h : p ∈ n.primeFactors) : 0 < coeff n p := by
  have he : 0 < n.factorization p := Nat.pos_of_ne_zero (by
    rwa [← Finsupp.mem_support_iff,Nat.support_factorization])
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
  exact Int.natCast_pos.mpr (Nat.mul_pos he
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos))

theorem deriv_eq_extend (f : ℕ → ℤ) (n : ℕ) :
    deriv f n = extend (fun p => f p.val) n := by
  rw [deriv,extend,Finsupp.linearCombination_apply,Finsupp.sum]
  refine sum_bij (κ := Nat.Primes) (fun p h => ⟨p,(Nat.mem_primeFactors.mp h).1⟩) ?_
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_ ?_
  · intro p hp
    exact Finsupp.mem_support_iff.mpr (coeff_pos hp).ne'
  · intro p hp
    refine ⟨p.val,?_,rfl⟩
    rw [Finsupp.mem_support_iff,coordinate] at hp
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    intro h
    simp [coeff,h] at hp
  · intro p hp
    rfl

theorem deriv_mul (f : ℕ → ℤ) (a b : ℕ) :
    deriv f (a*b) = (b:ℤ)*deriv f a + a*deriv f b := by
  simp only [deriv_eq_extend,extend_rule _ a b,nsmul_eq_mul]

@[simp] theorem deriv_one (f : ℕ → ℤ) : deriv f 1 = 0 := by simp [deriv]

@[simp] theorem deriv_prime (f : ℕ → ℤ) (hp : p.Prime) : deriv f p = f p := by
  rw [deriv_eq_extend]
  exact at_prime (fun p => f p.val) ⟨p,hp⟩

@[simp] theorem deriv_ordinary (n : ℕ) : deriv (fun _ => 1) n = D n := by
  rw [deriv_eq_extend,ordinary]

theorem deriv_sub (f g : ℕ → ℤ) (n : ℕ) :
    deriv (f-g) n = deriv f n - deriv g n := by
  simp only [deriv,Pi.sub_apply,mul_sub,sum_sub_distrib]

def AdditiveAt (a b : ℕ) (f : ℕ → ℤ) : Prop :=
  deriv f a + deriv f b = deriv f (a+b)

def W (a b : ℕ) (f : ℕ → ℤ) : ℤ :=
  (a:ℤ)*deriv f b - b*deriv f a

def Small (a b B : ℕ) : Prop :=
  ∃ f : ℕ → ℤ, (∀ p, (f p).natAbs ≤ B) ∧ AdditiveAt a b f ∧ W a b f ≠ 0

theorem Small.mono {B' : ℕ} (h : Small a b B) (hB : B ≤ B') : Small a b B' := by
  obtain ⟨f,hf,ha,hw⟩ := h
  exact ⟨f,fun p => (hf p).trans hB,ha,hw⟩

theorem not_small_zero (a b : ℕ) : ¬Small a b 0 := by
  rintro ⟨f,hf,_,hw⟩
  have hz : ∀ p, f p = 0 := fun p => Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hf p))
  simp [W,deriv,hz] at hw

open scoped Classical in
noncomputable def energy (a b : ℕ) : WithTop ℕ :=
  if h : ∃ B, Small a b B then ↑(Nat.find h) else ⊤

theorem energy_le_iff : energy a b ≤ ↑B ↔ Small a b B := by
  classical
  rw [energy]
  split
  · next h =>
      norm_cast
      exact ⟨fun hB => (Nat.find_spec h).mono hB,fun hB => Nat.find_min' h hB⟩
  · next h => simp [show ¬ Small a b B from fun he => h ⟨B,he⟩]

theorem energy_pos (a b : ℕ) : 0 < energy a b := by
  exact lt_of_not_ge (mt energy_le_iff.mp (not_small_zero a b))

theorem energy_one_one : energy 1 1 = ⊤ := by
  rw [energy]
  split
  · next he =>
      obtain ⟨_,_,_,_,h⟩ := he
      simp [W] at h
  · rfl

/-- On a primitive sum the common logarithmic value in the degenerate case
is an integer, and determines the derivative at all three terms. -/
theorem AdditiveAt.common (h : AdditiveAt a b f) (ha : 0 < a) (hab : a.Coprime b)
    (hw : W a b f = 0) :
    ∃ k : ℤ, deriv f a = a*k ∧ deriv f b = b*k ∧ deriv f (a+b) = (↑(a+b : ℕ):ℤ)*k := by
  have he := sub_eq_zero.mp hw
  have hd : (a:ℤ) ∣ deriv f a := hab.isCoprime.dvd_of_dvd_mul_left (by
    rw [← he]
    exact dvd_mul_right ..)
  obtain ⟨k,hk⟩ := hd
  have hb : deriv f b = b*k := by
    apply mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a:ℤ) ≠ 0)
    rw [he,hk]
    ring
  exact ⟨k,hk,hb,by rw [← h,hk,hb,Nat.cast_add,add_mul]⟩

theorem prime_mul_deriv_pow (f : ℕ → ℤ) (hp : p.Prime) (e : ℕ) :
    (p:ℤ)*deriv f (p^e) = ↑(p^e : ℕ)*((e:ℤ)*f p) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,deriv_mul,deriv_prime _ hp,mul_add,← mul_assoc, mul_assoc _ _ (deriv _ _),ih]
    push_cast
    ring

/-- At every prime, the vanishing of the logarithmic residue can be
tested on that coordinate alone. -/
theorem residue (hn : 0 < n) (hp : p.Prime) (hd : (n:ℤ) ∣ deriv f n) :
    (p:ℤ) ∣ (n.factorization p : ℤ) * f p := by
  let e := n.factorization p
  let m := n / p^e
  have h : p^e*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hd' : (↑(p^e : ℕ):ℤ) ∣ deriv f (p^e) := by
    rw [← h,deriv_mul,Nat.cast_mul] at hd
    refine ((Nat.coprime_ordCompl hp hn.ne').pow_left e).isCoprime.dvd_of_dvd_mul_left ?_
    exact (dvd_add_left (dvd_mul_right _ _)).mp ((dvd_mul_right _ _).trans hd)
  have hp' := hp.pos
  apply (mul_dvd_mul_iff_left (by positivity : (↑(p^e : ℕ):ℤ) ≠ 0)).mp
  rw [show n.factorization p = e from rfl,← prime_mul_deriv_pow f hp,mul_comm _ (p:ℤ)]
  exact mul_dvd_mul_left _ hd'

theorem AdditiveAt.product_dvd (h : AdditiveAt a b f) (ha : 0 < a) (hab : a.Coprime b)
    (hw : W a b f = 0) : (↑(a*b*(a+b) : ℕ):ℤ) ∣ deriv f (a*b*(a+b)) := by
  obtain ⟨k,h₁,h₂,h₃⟩ := h.common ha hab hw
  refine ⟨3*k,?_⟩
  rw [deriv_mul,deriv_mul,h₁,h₂,h₃]
  push_cast
  ring

theorem deriv_on {N : ℕ} (h : n ∣ N) (hN : 0 < N)
    (he : ∀ p ∈ N.primeFactors, g p = f p) : deriv g n = deriv f n :=
  sum_congr rfl fun p hp => by rw [he p (Nat.primeFactors_mono h hN.ne' hp)]

/-- The minima for unrestricted weights and for weights supported on
the primes of the three terms agree. -/
theorem Small.supported (h : Small a b B) (ha : 0 < a) (hb : 0 < b) :
    ∃ f : ℕ → ℤ, (∀ p, (f p).natAbs ≤ B) ∧ AdditiveAt a b f ∧ W a b f ≠ 0 ∧
      ∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0 := by
  obtain ⟨f,hf,hadd,hw⟩ := h
  let N := a*b*(a+b)
  let g p := if p ∈ N.primeFactors then f p else 0
  have hN : 0 < N := by unfold N; positivity
  have he : ∀ p ∈ N.primeFactors, g p = f p := fun p hp => ite_eq_left hp
  have h₁ := deriv_on ((dvd_mul_right a b).trans (dvd_mul_right _ (a+b))) hN he
  have h₂ := deriv_on ((dvd_mul_left b a).trans (dvd_mul_right _ (a+b))) hN he
  have h₃ := deriv_on (dvd_mul_left (a+b) (a*b)) hN he
  refine ⟨g,fun p => ?_,?_,?_,fun p hp => ite_eq_right hp⟩
  · unfold g
    split
    · exact hf p
    simp
  · rwa [AdditiveAt,h₁,h₂,h₃]
  · rwa [W,h₁,h₂]

end ArithmeticDerivative.Pasten
