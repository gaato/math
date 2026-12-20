module

public import NumberTheory.Reciprocals.PrimeBounds

/-!
# Removing the two largest primes from a squarefree solution
-/

@[expose] public section
namespace NumberTheory.Counting

open Finset

/-- The assumptions used to count solutions. -/
structure UniqueCompletion (P : ℕ → Prop) : Prop where
  composite : ∀ {n}, P n → 1 < n ∧ ¬n.Prime
  squarefree : ∀ {n}, P n → Squarefree n
  bound : ∀ {m p}, 1 < m → Nat.Prime p → P (m*p) → p ≤ m^2
  unique : ∀ {m p q}, 1 < m → Nat.Prime p → Nat.Prime q → P (m*p) → P (m*q) → p = q

abbrev Code := Σ _ : ℕ, Finset ℕ

/-- The second largest prime and the set of remaining smaller primes. -/
def Encodes (n : ℕ) (z : Code) : Prop :=
  z.1.Prime ∧ z.2 ⊆ primesBelow z.1 ∧
  ∃ p : ℕ, p.Prime ∧ z.1 ≤ p ∧ p ≤ ((∏ r ∈ z.2, r)*z.1)^2 ∧
    n = (∏ r ∈ z.2, r)*z.1*p

variable {P : ℕ → Prop} {n a q : ℕ} {s : Finset ℕ}

theorem UniqueCompletion.encode (h : UniqueCompletion P) (hn : P n) : ∃ z, Encodes n z := by
  obtain ⟨hl,hp⟩ := h.composite hn
  obtain ⟨m,p,h₁,h₂,h₃,rfl⟩ := split_largest hl
  have hm : 1 < m := by
    by_contra! he
    exact hp (by rwa [show m = 1 by omega,one_mul])
  obtain ⟨b,q,hq,hb,hh,rfl⟩ := split_largest hm
  have ⟨hc,hs,_⟩ := Nat.squarefree_mul_iff.mp (Nat.squarefree_mul_iff.mp (h.squarefree hn)).2.1
  refine ⟨⟨q,b.primeFactors⟩,hq,?_,p,h₁,h₃ _ hq (dvd_mul_left ..),?_,?_⟩
  · intro r hr
    obtain ⟨hpr,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    refine mem_primesBelow.mpr ⟨(hh _ hpr hrd).lt_of_ne ?_,hpr⟩
    exact fun he => hq.coprime_iff_not_dvd.mp hc.symm (he ▸ hrd)
  · change p ≤ ((∏ r ∈ b.primeFactors, r)*q)^2
    rw [Nat.prod_primeFactors_of_squarefree hs]
    exact h.bound hm h₁ hn
  change b*q*p = (∏ r ∈ b.primeFactors, r)*q*p
  rw [Nat.prod_primeFactors_of_squarefree hs]

theorem Encodes.primes (h : Encodes n ⟨q,s⟩) : PrimeSet s :=
  fun _ hr => (mem_primesBelow.mp (h.2.1 hr)).2

theorem Encodes.base (h : Encodes n ⟨q,s⟩) : 1 < (∏ r ∈ s, r)*q :=
  (show 1 < q from h.1.one_lt).trans_le
    (Nat.le_mul_of_pos_left _ (prod_pos fun _ hr => (h.primes _ hr).pos))

theorem UniqueCompletion.decode (h : UniqueCompletion P) (hn : P n) (ha : P a)
    {z : Code} (he : Encodes n z) (hf : Encodes a z) : n = a := by
  cases z with
  | mk q s =>
    obtain ⟨p,hp,_,_,rfl⟩ := he.2.2
    obtain ⟨r,hr,_,_,rfl⟩ := hf.2.2
    rw [h.unique he.base hp hr hn ha]

theorem Encodes.lower (h : Encodes n ⟨q,s⟩) : q^2 * (∏ r ∈ s, r) ≤ n := by
  obtain ⟨p,_,hl,_,he⟩ := h.2.2
  change q ≤ p at hl
  rw [he,sq,mul_comm (q*q),← mul_assoc]
  exact Nat.mul_le_mul_left _ hl

theorem Encodes.upper (h : Encodes n ⟨q,s⟩) : n ≤ q^((s.card+1)*3) := by
  let m := (∏ r ∈ s, r)*q
  have hv : m ≤ q^(s.card+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (prod_le_pow_card s _ _ fun _ hr =>
      (mem_primesBelow.mp (h.2.1 hr)).1.le)
  obtain ⟨p,_,_,hp,he⟩ := h.2.2
  change p ≤ m^2 at hp
  rw [he,pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left hv _)
  change m*p ≤ m^3
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ hp

theorem Encodes.count (h : Encodes n ⟨q,s⟩) : n.primeFactors.card ≤ s.card + 2 := by
  obtain ⟨p,hp,_,_,he⟩ := h.2.2
  have hf : q.Prime := h.1
  have hb : 0 < ∏ r ∈ s, r := prod_pos fun _ hr => (h.primes _ hr).pos
  change n = (∏ r ∈ s, r)*q*p at he
  rw [he,Nat.primeFactors_mul (Nat.ne_of_gt (Nat.mul_pos hb hf.pos)) hp.ne_zero,
    Nat.primeFactors_mul hb.ne' hf.ne_zero,hp.primeFactors,hf.primeFactors,
    Nat.primeFactors_prod h.primes]
  have := card_union_le (s ∪ {q}) {p}
  have := card_union_le s {q}
  simp only [card_singleton] at *
  omega

end NumberTheory.Counting
