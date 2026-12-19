module

public import ArithmeticDerivative.Dynamics.Cycles

/-!
# Persistence of divisibility in a forward orbit
-/

@[expose] public section
namespace ArithmeticDerivative
open Function

variable {q n m k : ℕ}

theorem stable_dvd_iterate (he : n ∣ D n) (i : ℕ) : n ∣ D^[i] n := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih =>
    obtain ⟨u,hu⟩ := ih
    rw [iterate_succ_apply',hu,D_mul]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_right ..)

/-- Differentiating can cost at most one copy of any given factor. -/
theorem derivative_dvd (h : q^(m+1) ∣ n) : q^m ∣ D n := by
  obtain ⟨u,rfl⟩ := h
  rw [D_mul, D_pow_succ, pow_succ]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

/-- The extra k copies protect both divisibility and positivity for k steps. -/
theorem iterate_dvd (hq : 1 < q) (hn : 0 < n) (h : q^(m+k) ∣ n) :
    q^m ∣ D^[k] n ∧ 0 < D^[k] n := by
  induction k generalizing n with
  | zero => exact ⟨h,hn⟩
  | succ k ih =>
    rw [iterate_succ_apply]
    have hq' : q ∣ n := dvd_trans (dvd_pow_self _ (by omega : m + k.succ ≠ 0)) h
    exact ih (D_pos (hq.trans_le (Nat.le_of_dvd hn hq'))) (derivative_dvd h)

variable {p j : ℕ}

/-- Distance to the next multiple of p, allowing zero. -/
def padding (p k : ℕ) := (p - k%p)%p

theorem padding_eq_zero (h : p ∣ k) : padding p k = 0 := by
  simp [padding,Nat.mod_eq_zero_of_dvd h]

theorem padding_lt (hp : 0 < p) : padding p k < p := Nat.mod_lt _ hp

theorem padding_succ (h : ¬p ∣ k) (hp : 0 < p) :
    padding p k = padding p (k+1) + 1 := by
  have h₁ := Nat.mod_lt k hp
  have h₂ : k%p ≠ 0 := fun he => h (Nat.dvd_of_mod_eq_zero he)
  unfold padding
  rw [Nat.mod_eq_of_lt (by omega : p-k%p < p), ← Nat.mod_add_mod]
  rcases lt_or_eq_of_le (by omega : k%p+1 ≤ p) with h'|h'
  · rw [Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (by omega : p-(k%p+1) < p)]
    omega
  simp [h']
  omega

/-- Every multiple of p in the exponent is a threshold. -/
theorem pow_dvd_derivative (h : p ∣ k) (hn : p^k ∣ n) : p^k ∣ D n := by
  obtain ⟨a,rfl⟩ := hn
  rw [D_mul]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_right _ _)
  cases k with
  | zero => simp
  | succ k =>
    rw [D_pow_succ, pow_succ']
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right h _) _

/-- Exact cost of keeping a prime power through j differentiations.
The exponent rises once per step until the next multiple of p. -/
theorem power_window (hp : p.Prime) :
    (∀ i ≤ j, p^k ∣ D^[i] n) ↔ p^(k+min j (padding p k)) ∣ n := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    by_cases h : p ∣ k
    · rw [padding_eq_zero h, min_eq_right (Nat.zero_le _), add_zero]
      refine ⟨fun hh => hh 0 (Nat.zero_le _),fun hh i _ => ?_⟩
      clear ‹i ≤ j.succ›
      induction i with
      | zero => exact hh
      | succ i hi => rw [iterate_succ_apply']; exact pow_dvd_derivative h hi
    rw [padding_succ h hp.pos, show k+min (j+1) (padding p (k+1)+1)
      = (k+1)+min j (padding p (k+1)) by omega, ← ih]
    constructor
    · exact fun hh i hi => prime_power_lift_of_not_dvd hp h (hh i (by omega))
        (by rw [← iterate_succ_apply' D]; exact hh (i+1) (by omega))
    rintro hh (i|i) hi
    · exact Nat.pow_dvd_of_le_of_pow_dvd (Nat.le_succ k) (hh 0 (by omega))
    rw [iterate_succ_apply']
    exact derivative_dvd (hh i (by omega))


/-- A prime self-power, once present, divides all subsequent iterates. -/
theorem self_power_persists (hq : q.Prime) (h : q^q ∣ n) (k : ℕ) : q^q ∣ D^[k] n := by
  exact (power_window (j := k) (k := q) hq).mpr
    (by simpa [padding_eq_zero (dvd_refl q)]) k le_rfl

/-- An exponent strictly between zero and the prime drops by exactly one. -/
theorem derivative_power_iff {p u a : ℕ} (hp : p.Prime) (hu : p.Coprime u) (ha : 0 < a)
    (hlt : a < p) (e : ℕ) :
    p^e ∣ D (u*p^a) ↔ e < a := by
  have hd : p^a ∣ u*p^a := dvd_mul_left _ _
  constructor
  · intro h
    by_contra! he
    have hv := prime_power_lift hp ha hlt hd (Nat.pow_dvd_of_le_of_pow_dvd he h)
    rw [pow_succ,mul_comm u,Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at hv
    exact hp.coprime_iff_not_dvd.mp hu hv
  intro h
  apply derivative_dvd
  exact Nat.pow_dvd_of_le_of_pow_dvd h hd

/-- A string of k successive multiples of q detects the first k powers of q,
up to the point where divisibility becomes permanent. -/
theorem consecutive_dvd (hq : q.Prime) (hk : k ≤ q) :
    (∀ j < k, q ∣ D^[j] n) ↔ q^k ∣ n := by
  cases k with
  | zero => simp
  | succ k =>
    have he : padding q 1 = q-1 := by
      have hq' := hq.one_lt
      rw [padding, Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt (by omega : q-1 < q)]
    simpa only [Nat.lt_succ_iff, pow_one, he, min_eq_left (by omega : k ≤ q-1),
      Nat.add_comm 1 k] using (power_window (n := n) (k := 1) (j := k) hq)

/-- The first q multiples already force all subsequent ones. -/
theorem permanent_iff (hq : q.Prime) :
    (∀ j : ℕ, q ∣ D^[j] n) ↔ q^q ∣ n :=
  ⟨fun h => (consecutive_dvd hq le_rfl).mp fun j _ => h j,
   fun h j => dvd_trans (dvd_pow_self q hq.ne_zero) (self_power_persists hq h j)⟩

/-- A shorter check can fail, already at the starting value q^k. -/
theorem exact_run (hq : q.Prime) (hk : k < q) :
    (∀ j < k, q ∣ D^[j] (q^k)) ∧ ¬q ∣ D^[k] (q^k) := by
  have h := (consecutive_dvd (n := q^k) hq hk.le).mpr (dvd_refl _)
  refine ⟨h,fun he => ?_⟩
  have h' : q^(k+1) ∣ q^k := by
    apply (consecutive_dvd hq hk).mp
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
    · exact h j hl
    exact he
  have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h'
  omega

end ArithmeticDerivative
