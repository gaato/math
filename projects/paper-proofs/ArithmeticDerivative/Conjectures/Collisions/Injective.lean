module

public import ArithmeticDerivative.Conjectures.Collisions.Injective.Counting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injective rational-valued arithmetic derivatives

Assuming the fixed-prime consequence of the p-adic Subspace Theorem, the
prime slopes can be chosen rational, arbitrarily close to the logarithm
from above, so that n ↦ n L(n) is injective on positive integers.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Rational

open Real NumberTheory.FixedPrimes

namespace Construction

variable {δ : ℕ → ℝ} {k a b : ℕ}

private structure Stage (δ : ℕ → ℝ) (k : ℕ) where
  w : ℕ → ℚ
  assigned : Assigned k w
  separated : Separated k w
  approx : ∀ p : ℕ, p.Prime → p < k → log p < (w p:ℝ) ∧ (w p:ℝ) < log p + δ p

private def start (δ : ℕ → ℝ) : Stage δ 0 where
  w := fun _ => 0
  assigned := ⟨fun p _ hp => (Nat.not_lt_zero p hp).elim,fun _ _ => rfl⟩
  separated := by
    intro a b c ha hab _ hb
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
    exact (Nat.not_lt_zero p (hb p hp hd)).elim
  approx := fun p _ hp => (Nat.not_lt_zero p hp).elim

private theorem advance (h : Bound) (hδ : ∀ p : ℕ, p.Prime → 0 < δ p) (s : Stage δ k) :
    ∃ s' : Stage δ (k+1), ∀ p < k, s'.w p = s.w p := by
  by_cases hk : k.Prime
  · obtain ⟨t,h₁,h₂,ha,hs⟩ := extend_prime h hk s.assigned s.separated (hδ k hk)
    have he (p : ℕ) (hp : p < k) : insertSlope s.w k t p = s.w p := by
      simp [insertSlope,hp.ne]
    refine ⟨⟨_,ha,hs,?_⟩,he⟩
    intro p hp hpk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hpk) with hlt|rfl
    · rw [he p hlt]
      exact s.approx p hp hlt
    · simpa [insertSlope,s.assigned.zero p le_rfl] using And.intro h₁ h₂
  · have hl (p : ℕ) (hp : p.Prime) (hp' : p < k+1) : p < k :=
      lt_of_le_of_ne (Nat.le_of_lt_succ hp') (by rintro rfl; exact hk hp)
    refine ⟨⟨s.w,⟨fun p hp hp' => s.assigned.bounds p hp (hl p hp hp'),
      fun p hp => s.assigned.zero p (by omega)⟩,?_,
      fun p hp hp' => s.approx p hp (hl p hp hp')⟩,fun _ _ => rfl⟩
    intro a b c ha hab hc hb
    exact s.separated _ _ _ ha hab hc (fun p hp hd => hl p hp (hb p hp hd))

private def stages (h : Bound) (hδ : ∀ p : ℕ, p.Prime → 0 < δ p) : (k : ℕ) → Stage δ k
  | 0 => start δ
  | k+1 => (advance h hδ (stages h hδ k)).choose

/-- For each fixed input every later assignment gives exactly the same
slope, not merely a sequence converging to it. -/
theorem assignment (h : Bound) (hδ : ∀ p : ℕ, p.Prime → 0 < δ p) :
    ∃ w : ℕ → ℚ, (∀ p : ℕ, p.Prime → log p < (w p:ℝ) ∧ (w p:ℝ) < log p + δ p) ∧
      ∀ a b c : ℕ, 0 < a → a < b → a.Coprime b →
        a * (slope w a + slope w c) ≠ b * (slope w b + slope w c) := by
  let s := stages h hδ
  let w (p : ℕ) := (s (p+1)).w p
  have hstable (p k : ℕ) (hp : p < k) : (s k).w p = w p := by
    induction k, hp using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact ((advance h hδ (s k)).choose_spec p hk).trans ih
  have hval (n k : ℕ) (hn : n < k) : slope (s k).w n = slope w n := by
    rw [slope_eq,slope_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn := Nat.mem_primeFactors.mp hp
    rw [hstable p k ((Nat.le_of_dvd (Nat.pos_of_ne_zero hpn.2.2) hpn.2.1).trans_lt hn)]
  refine ⟨w,fun p hp => (s (p+1)).approx p hp (Nat.lt_succ_self p),?_⟩
  intro a b c ha hab hc
  let k := b+c+1
  have hb : Below k b := fun p _ hd =>
    (Nat.le_of_dvd (ha.trans hab) hd).trans_lt (by unfold k; omega)
  have he := (s k).separated a b c ha hab hc hb
  rwa [hval a k (by unfold k; omega),hval b k (by unfold k; omega),
    hval c k (by unfold k; omega)] at he

end Construction

open Construction

/-- The unrestricted rational-valued analogue of Conjecture 16 fails.
The only external input is the fixed-prime height bound. The error at
each prime can be prescribed independently, with no uniform lower bound. -/
theorem exists_injective (h : Bound) {δ : ℕ → ℝ} (hδ : ∀ p : ℕ, p.Prime → 0 < δ p) :
    ∃ D : ℕ → ℚ, ProductRule D ∧ Set.InjOn D (Set.Ioi 0) ∧
      ∀ p : ℕ, p.Prime → log p < (D p:ℝ) / p ∧ (D p:ℝ) / p < log p + δ p := by
  obtain ⟨w,hw,hs⟩ := assignment h hδ
  let D (n : ℕ) : ℚ := n * slope w n
  have hne {x y : ℕ} (hx : 0 < x) (hy : x < y) : D x ≠ D y := by
    let c := x.gcd y
    let a := x / c
    let b := y / c
    have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hx
    have ha : c*a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hb : c*b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    have ha' : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at ha; omega)
    have hb' : a < b := lt_of_mul_lt_mul_left' (ha.trans_lt (hy.trans_eq hb.symm))
    intro he
    apply hs a b c ha' hb' (Nat.coprime_div_gcd_div_gcd hc)
    apply mul_left_cancel₀ (by positivity : (c:ℚ) ≠ 0)
    unfold D at he
    rw [← ha,← hb,slope_add w _ _ hc ha',slope_add w _ _ hc (ha'.trans hb'),
      Nat.cast_mul,Nat.cast_mul] at he
    rw [← mul_assoc,← mul_assoc,add_comm (slope w a),add_comm (slope w b)]
    exact he
  refine ⟨D,?_,?_,?_⟩
  · intro x y hx hy
    unfold D
    rw [slope_add w _ _ hx hy,Nat.cast_mul]
    ring
  · intro x hx y hy he
    exact le_antisymm (le_of_not_gt (fun hl => hne hy hl he.symm))
      (le_of_not_gt (fun hl => hne hx hl he))
  · intro p hp
    unfold D
    rw [slope_prime w hp,Rat.cast_mul,Rat.cast_natCast,
      mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0)]
    exact hw p hp

/-- Relative accuracy at every positive input above one, with strict
inequalities even when the input has repeated prime factors. -/
theorem exists_injective_near (h : Bound) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ → ℚ, ProductRule D ∧ Set.InjOn D (Set.Ioi 0) ∧
      ∀ n : ℕ, 1 < n → n * log n < (D n:ℝ) ∧ (D n:ℝ) < (1+ε)*n*log n := by
  obtain ⟨D,hd,hi,hp⟩ := exists_injective h (δ := fun p => ε * log p)
    (fun _ hp => mul_pos hε (log_pos (by exact_mod_cast hp.one_lt)))
  have hs (n : ℕ) (hn : 1 < n) :
      log n < ((D n / n : ℚ):ℝ) ∧ ((D n / n : ℚ):ℝ) < (1+ε)*log n := by
    induction n using Nat.recOnMul with
    | zero | one => omega
    | prime p hpr =>
      rw [Rat.cast_div,Rat.cast_natCast,add_mul,one_mul]
      exact hp p hpr
    | mul a b ha hb =>
      have ha₀ : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      have hb₀ : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      by_cases he : a = 1
      · subst a
        rw [one_mul] at hn ⊢
        exact hb hn
      by_cases he' : b = 1
      · subst b
        rw [mul_one] at hn ⊢
        exact ha hn
      obtain ⟨ha₁,ha₂⟩ := ha (by omega)
      obtain ⟨hb₁,hb₂⟩ := hb (by omega)
      have hab := hd.slope a b ha₀ hb₀
      dsimp only at hab
      rw [hab,Rat.cast_add,Nat.cast_mul,log_mul (by positivity)
        (by positivity),mul_add]
      exact ⟨add_lt_add ha₁ hb₁,add_lt_add ha₂ hb₂⟩
  refine ⟨D,hd,hi,fun n hn => ?_⟩
  have he := hs n hn
  rw [Rat.cast_div,Rat.cast_natCast,lt_div_iff₀' (by positivity),
    div_lt_iff₀ (by positivity)] at he
  rwa [mul_right_comm (1+ε)]

end ArithmeticDerivative.Collision.Rational
