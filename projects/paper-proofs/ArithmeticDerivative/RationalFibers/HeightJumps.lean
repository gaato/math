module

public import ArithmeticDerivative.RationalFibers.UnitHeights

/-!
# Where can a second-place fiber gain an input?
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers.RunnerUp
open Finset Filter NumberTheory.RationalHeight
open scoped Classical

variable {p q N L : ℕ} {y : ℚ}

/-- All the indicated prime targets tie for second place, uniformly
in p once N is large. -/
def Ties (L : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime → 2 < p → L*p^p ≤ N →
    (fiber (target p) N).card = second N

def Jump (p N : ℕ) : Prop := ∃ y : ℚ, Dq y = 1 ∧ height (target p*y) = N

theorem jump_iff (hp : p.Prime) (ho : 2 < p) (hN : 0 < N) :
    Jump p N ↔ (fiber (target p) (N-1)).card < (fiber (target p) N).card := by
  constructor
  · rintro ⟨y,h,he⟩
    refine card_lt_card ⟨fun z hz => ?_,fun hs => ?_⟩
    · obtain ⟨hl,hv⟩ := mem_fiber.mp hz
      exact mem_fiber.mpr ⟨hl.trans (Nat.sub_le ..),hv⟩
    have hl := (mem_fiber.mp (hs (mem_fiber.mpr ⟨he.le,(scale_iff hp ho).mpr h⟩))).1
    omega
  intro h
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card h
  have ht := (target_data hp ho).2.2.1
  obtain ⟨hl,hv⟩ := mem_fiber.mp hz
  have hu : ¬ height z ≤ N-1 := fun e => hz' (mem_fiber.mpr ⟨e,hv⟩)
  refine ⟨z/target p,(scale_iff hp ho).mp ?_,?_⟩ <;> rw [mul_div_cancel₀ _ ht]
  · exact hv
  omega

theorem Jump.forbidden (h : Jump p N) (hp : p.Prime) (ho : 2 < p)
    (hd : p ∣ N) : p^2 ∣ N := by
  obtain ⟨y,h,rfl⟩ := h
  exact (height_cases h hp ho).resolve_left fun he => he.2 hd

theorem Jump.no_square (h : Jump p N) (hp : p.Prime) (ho : 2 < p)
    (hn : ¬ p ∣ N) (hq : q.Prime) (ho' : 2 < q) : ¬ q^2 ∣ N := by
  obtain ⟨y,h,rfl⟩ := h
  have ht := (height_cases h hp ho).resolve_right
    fun hv => hn ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hv)
  exact fun hd => odd_square h hq ho' (hd.trans ht.1)

/-- Tied counts at the two cutoffs force simultaneous jumps. -/
theorem Ties.jumps (h : Ties L) :
    ∃ M : ℕ, ∀ N > M, ∀ p q : ℕ, p.Prime → 2 < p → L*p^p < N →
      q.Prime → 2 < q → L*q^q < N → Jump p N → Jump q N := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨M,fun N hn p q hp ho hl hq hr hu => ?_⟩
  have hN : 0 < N := by omega
  have h₁ := hM N hn.le
  have h₂ := hM (N-1) (by omega)
  rw [jump_iff hp ho hN,jump_iff hq hr hN,h₁ p hp ho hl.le,h₁ q hq hr hu.le,
    h₂ p hp ho (by omega),h₂ q hq hr (by omega)]
  exact id

/-- At Bp^p a second prime outside the support of B cannot have a jump. -/
theorem Ties.den_bound (h : Ties L) (hy : Dq y = 1) : B y ≤ L := by
  by_contra! he
  obtain ⟨M,hM⟩ := h.jumps
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (B y+3)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (M+A y+L*q^q+q+3)
  have hg : p ≤ p^p := Nat.le_self_pow hp'.ne_zero _
  have hn : ¬ p ∣ A y := Nat.not_dvd_of_pos_of_lt (A_pos hy) (by omega)
  have hq₀ : ¬ q ∣ B y := Nat.not_dvd_of_pos_of_lt (B_pos y) (by omega)
  have hq₁ : ¬ q ∣ p := hq'.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hq' hp').mpr (by omega))
  have hq₂ : ¬ q ∣ B y*p^p := by
    rw [hq'.dvd_mul]
    exact not_or.mpr ⟨hq₀,fun hv => hq₁ (hq'.dvd_of_dvd_pow hv)⟩
  have hge := Nat.le_mul_of_pos_left (p^p) (B_pos y)
  have hj : Jump p (B y*p^p) :=
    ⟨y,hy,by rw [height_uncancelled hp' hn,max_eq_right (by omega)]⟩
  have hqj := hM _ (by omega : M < B y*p^p) p q hp' (by omega)
    (Nat.mul_lt_mul_of_pos_right he (pow_pos hp'.pos p)) hq' (by omega) (by omega) hj
  exact hqj.no_square hq' (by omega) hq₂ hp' (by omega)
    (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hp'.two_le) _)

/-- If both 3 and 5 divide A, use the jump at A/3. Otherwise, at
least one of the two fixed competitors has a jump at A. -/
theorem Ties.no_small_factor (h : Ties L) :
    ∃ M : ℕ, ∀ y : ℚ, Dq y = 1 → M < A y →
      ∀ p : ℕ, p.Prime → 2 < p → p ∣ A y → ¬ L*p^p < A y := by
  obtain ⟨M,hM⟩ := h.jumps
  refine ⟨3*(M+3125*L),fun y hy ha p hp ho hd hl => ?_⟩
  have hb := h.den_bound hy
  have hh (q : ℕ) (hq : q.Prime) (hq' : 2 < q) (hu : q^q ≤ 3125) : q ∣ A y := by
    by_contra hn
    have hlt : L*q^q < A y := (Nat.mul_le_mul_left L hu).trans_lt (by omega)
    have hj : Jump q (A y) := ⟨y,hy,by
      rw [height_uncancelled hq hn,max_eq_left ((Nat.mul_le_mul_right _ hb).trans hlt.le)]⟩
    have hv := hM _ (by omega : M < A y) q p hq hq' hlt hp ho hl hj
    exact odd_square hy hp ho (hv.forbidden hp ho hd)
  have h₃ := hh 3 Nat.prime_three (by decide) (by decide)
  have h₅ := hh 5 Nat.prime_five (by decide) (by decide)
  let N := height (target 3*y)
  have he : N*3 = A y := by
    unfold N
    rw [height_cancelled hy Nat.prime_three (by decide) h₃,
      max_eq_left (by norm_num; omega)]
  have hj := hM N (by omega) 3 5 Nat.prime_three (by decide) (by norm_num; omega)
    Nat.prime_five (by decide) (by norm_num; omega) ⟨y,hy,rfl⟩
  rw [← he] at h₅
  have hv := (Nat.prime_five.dvd_mul.mp h₅).resolve_right (by decide)
  exact odd_square hy Nat.prime_five (by decide)
    ((hj.forbidden Nat.prime_five (by decide) hv).trans (by rw [← he]; exact dvd_mul_right ..))

end ArithmeticDerivative.RationalFibers.RunnerUp
