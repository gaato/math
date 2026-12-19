module

public import ArithmeticDerivative.Basic

/-!
# Fixed points and pairs exchanged by the derivative

A prime shared by both entries lifts to a whole prime power. Multiples of that
power can only stay in a cycle when the cofactor is one.
-/

@[expose] public section
namespace ArithmeticDerivative

/-- A genuine two-cycle has two distinct entries. -/
def TwoCycle (m n : ℕ) : Prop := m ≠ n ∧ D m = n ∧ D n = m

theorem TwoCycle.symm {m n : ℕ} (h : TwoCycle m n) : TwoCycle n m :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem TwoCycle.ne_zero {m n : ℕ} (h : TwoCycle m n) : m ≠ 0 := by
  rintro rfl
  exact h.1 (D_zero.symm.trans h.2.1)

theorem D_prime_self {p : ℕ} (hp : p.Prime) : D (p ^ p) = p ^ p := by
  rw [D_pow, D_prime hp, mul_one, ← pow_succ', Nat.sub_add_cancel hp.pos]

theorem D_prime_self_mul {p : ℕ} (hp : p.Prime) (a : ℕ) :
    D (p ^ p * a) = p ^ p * (a + D a) := by
  rw [D_mul, D_prime_self hp, mul_add]

/-- Outside multiples of the prime, sharing its kth power with the
derivative forces one more copy. -/
theorem prime_power_lift_of_not_dvd {p k m : ℕ} (hp : p.Prime) (hnd : ¬p ∣ k)
    (hm : p ^ k ∣ m) (hd : p ^ k ∣ D m) : p ^ (k + 1) ∣ m := by
  cases k with
  | zero => exact (hnd (dvd_zero _)).elim
  | succ k =>
    obtain ⟨a, rfl⟩ := hm
    have eq : D (p ^ (k + 1) * a) = p ^ k * ((k + 1) * a + p * D a) := by
      rw [D_mul, D_pow_succ, D_prime hp, pow_succ]
      ring
    rw [eq, pow_succ] at hd
    have ha := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hd
    have hpa : p ∣ (k + 1) * a := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p _)).mpr ha
    rw [pow_succ p (k.succ)]
    exact Nat.mul_dvd_mul_left _ ((hp.dvd_mul.mp hpa).resolve_left hnd)

theorem prime_power_lift {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p)
    (hm : p ^ k ∣ m) (hd : p ^ k ∣ D m) : p ^ (k + 1) ∣ m :=
  prime_power_lift_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt hk hlt) hm hd

theorem shared_prime_power {m n p : ℕ} (h₁ : D m = n) (h₂ : D n = m)
    (hp : p.Prime) (hm : p ∣ m) (hn : p ∣ n) : p ^ p ∣ m ∧ p ^ p ∣ n := by
  have lift : ∀ k : ℕ, 0 < k → k ≤ p → p ^ k ∣ m ∧ p ^ k ∣ n := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hle
      by_cases h : k = 0
      · simpa [h] using And.intro hm hn
      obtain ⟨ha, hb⟩ := ih (by omega) (by omega)
      exact ⟨prime_power_lift hp (by omega) hle ha (h₁.symm ▸ hb),
        prime_power_lift hp (by omega) hle hb (h₂.symm ▸ ha)⟩
  exact lift p hp.pos le_rfl

theorem eq_prime_self_of_dvd {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (h : D (D m) = m) (hd : p ^ p ∣ m) : m = p ^ p := by
  obtain ⟨a, rfl⟩ := hd
  rw [D_prime_self_mul hp, D_prime_self_mul hp] at h
  have hc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h
  rcases (D_eq_zero_iff a).mp (by omega) with rfl | rfl
  · simp at hm
  · simp

/-- The positive fixed points are exactly the self-powers of primes. -/
theorem fixed_iff {m : ℕ} (hm : m ≠ 0) : D m = m ↔ ∃ p : ℕ, p.Prime ∧ m = p ^ p := by
  constructor
  · intro h
    have hm1 : m ≠ 1 := by rintro rfl; simp at h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hm1
    exact ⟨p, hp, eq_prime_self_of_dvd hp hm (by rw [h, h])
      (shared_prime_power h h hp hd hd).1⟩
  · rintro ⟨p, hp, rfl⟩
    exact D_prime_self hp

theorem TwoCycle.coprime {m n : ℕ} (h : TwoCycle m n) : m.Coprime n := by
  apply Nat.coprime_of_dvd
  intro p hp hm hn
  have hd := (shared_prime_power h.2.1 h.2.2 hp hm hn).1
  have he := eq_prime_self_of_dvd hp h.ne_zero (by rw [h.2.1, h.2.2]) hd
  exact h.1 (he.trans ((D_prime_self hp).symm.trans ((congrArg D he.symm).trans h.2.1)))

/-- A prime divides both n and its derivative precisely when its square divides n. -/
theorem prime_dvd_both_iff {p n : ℕ} (hp : p.Prime) :
    p ∣ n ∧ p ∣ D n ↔ p * p ∣ n := by
  constructor
  · rintro ⟨⟨a, rfl⟩, hd⟩
    rw [D_prime_mul hp, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right p _)] at hd
    exact Nat.mul_dvd_mul_left _ hd
  · rintro ⟨a, rfl⟩
    rw [mul_assoc, D_prime_mul hp, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right p _)]
    exact ⟨Nat.dvd_mul_right _ _, Nat.dvd_mul_right _ _⟩

theorem coprime_D_iff_squarefree (n : ℕ) : n.Coprime (D n) ↔ Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hd
    obtain ⟨ha, hb⟩ := (prime_dvd_both_iff hp).mpr hd
    exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left ha) hb
  · intro h
    exact Nat.coprime_of_dvd fun p hp ha hb => h p hp ((prime_dvd_both_iff hp).mp ⟨ha, hb⟩)

theorem TwoCycle.squarefree {m n : ℕ} (h : TwoCycle m n) : Squarefree m := by
  rw [← coprime_D_iff_squarefree, h.2.1]
  exact h.coprime

end ArithmeticDerivative
