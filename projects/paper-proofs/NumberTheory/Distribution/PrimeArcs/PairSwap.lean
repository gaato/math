module

public import NumberTheory.Distribution.PrimeArcs.Reindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing two local translates

In the first experiment the positive forms are n+1 and n+2 and the
negative forms are n and n+1. In the second, only the negative forms
change, to 2n+3 and 2n+5. Their marginal laws are unchanged. Exactly
one overlap matters, between a positive event at n+1 and a negative
event at the other endpoint.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Finset
variable {p e N : ℕ} {β : ℝ}

def offset (move : Bool) (n : ℕ) := if move then 2*n+3 else n

def localScore (β : ℝ) (p e : ℕ) (move : Bool) (n : ℕ) :=
  ((cap e p (n+1):ℝ) - β * cap e p (offset move n)) / p

def hit (x y : ℝ) := bit (0 ≤ x) * bit (0 ≤ y)

def trial (β : ℝ) (p e : ℕ) (x y : ℝ) (move : Bool) (n : ℕ) :=
  hit (x + localScore β p e move n) (y + localScore β p e move (n+1))

theorem local_mod {i j : ℕ} (h : i ≡ j [MOD p^e]) (β : ℝ) (u : Bool) :
    localScore β p e u i = localScore β p e u j := by
  have he : offset u i ≡ offset u j [MOD p^e] := by
    cases u
    · exact h
    exact (h.mul_left 2).add_right 3
  rw [localScore,localScore,cap_mod (h.add_right 1),cap_mod he]

private def gain (x : ℝ) (p i : ℕ) := bit (0 ≤ x + (i:ℝ)/p)
private def loss (y β : ℝ) (p i : ℕ) := bit (0 ≤ y ∧ y < β*i/p)

private theorem expand (hp : 0 < p) (hβ : 0 ≤ β) (x : ℝ) (u v : ℕ)
    (h : u = 0 ∨ v = 0) :
    bit (0 ≤ x + ((u:ℝ)-β*v)/p) = gain x p u - loss x β p v := by
  unfold gain loss
  rcases h with rfl | rfl
  · simp only [Nat.cast_zero,zero_sub,neg_div,zero_div,add_zero,← sub_eq_add_neg,sub_nonneg]
    by_cases hx : 0 ≤ x
    · by_cases hy : x < β*v/p
      · rw [bit_no (not_le.mpr hy),bit_yes hx,bit_yes ⟨hx,hy⟩,sub_self]
      rw [bit_yes (le_of_not_gt hy),bit_yes hx,bit_no (fun h => hy h.2),sub_zero]
    have h₀ : 0 ≤ β*v/p := by positivity
    rw [bit_no (show ¬ β*v/p ≤ x from fun h => hx (h₀.trans h)),bit_no hx,
      bit_no (fun h => hx h.1),sub_zero]
  simp

private theorem avoid {x y k : ℕ} (hk : 0 < k) (hk' : k < p) (h : x+k = y) :
    cap e p x = 0 ∨ cap e p y = 0 := by
  by_contra! hc
  have hx := (dvd_pow_self p hc.1).trans (cap_dvd e p x)
  have hy := (dvd_pow_self p hc.2).trans (cap_dvd e p y)
  rw [← h] at hy
  exact (not_le.mpr hk') (Nat.le_of_dvd hk ((Nat.dvd_add_iff_right hx).mpr hy))

private theorem avoid_twice {x y : ℕ} (hp : 3 ≤ p)
    (h : 2*x+1 = y ∨ y+1 = 2*x) : cap e p x = 0 ∨ cap e p y = 0 := by
  by_contra! hc
  have hx := dvd_mul_of_dvd_right ((dvd_pow_self p hc.1).trans (cap_dvd e p x)) 2
  have hy := (dvd_pow_self p hc.2).trans (cap_dvd e p y)
  have h₁ : p ∣ 1 := by
    rcases h with h | h
    · rw [← h] at hy
      exact (Nat.dvd_add_iff_right hx).mpr hy
    rw [← h] at hx
    exact (Nat.dvd_add_iff_right hy).mpr hx
  have := Nat.le_of_dvd one_pos h₁
  omega

private theorem no_same (hp : 3 ≤ p) (u : Bool) (n : ℕ) :
    cap e p (n+1) = 0 ∨ cap e p (offset u n) = 0 := by
  cases u
  · exact (avoid one_pos (by omega : 1 < p) (x := n) rfl).symm
  exact avoid_twice hp (Or.inl (by simp [offset]; omega))

private theorem no_other (hp : 3 ≤ p) (u : Bool) (n : ℕ) :
    cap e p (n+1+1) = 0 ∨ cap e p (offset u n) = 0 := by
  cases u
  · exact (avoid (by decide : 0 < 2) (by omega : 2 < p) (x := n) rfl).symm
  exact avoid_twice hp (Or.inr (by simp [offset]; omega))

private theorem no_both (hp : 3 ≤ p) (u : Bool) (n : ℕ) :
    cap e p (offset u n) = 0 ∨ cap e p (offset u (n+1)) = 0 := by
  cases u
  · exact avoid one_pos (by omega : 1 < p) rfl
  exact avoid (by decide : 0 < 2) (by omega : 2 < p) (by simp [offset]; omega)

private def cross (β : ℝ) (p e : ℕ) (x y : ℝ) (u : Bool) (n : ℕ) :=
  gain x p (cap e p (n+1)) * loss y β p (cap e p (offset u (n+1)))

private theorem decompose (hp : 3 ≤ p) (hβ : 0 ≤ β) (x y : ℝ) (u : Bool) (n : ℕ) :
    trial β p e x y u n + cross β p e x y u n =
      gain x p (cap e p (n+1)) * gain y p (cap e p (n+1+1)) -
      loss x β p (cap e p (offset u n)) * gain y p 0 := by
  have h₀ (z : ℝ) : loss z β p 0 = 0 := by simp [loss]
  unfold trial hit localScore cross
  rw [expand (by omega) hβ _ _ _ (no_same hp u n),
    expand (by omega) hβ _ _ _ (no_same hp u (n+1))]
  by_cases h : cap e p (offset u n) = 0
  · rw [h,h₀]; ring
  rw [(no_both hp u n).resolve_left h,h₀,(no_other hp u n).resolve_right h]
  ring

private theorem cancel (h : p.Prime) (hp : 3 ≤ p) (hβ : 0 ≤ β) (he : e ≤ N)
    (x y : ℝ) :
    avg (p^N) (trial β p e x y true) - avg (p^N) (trial β p e x y false) =
      avg (p^N) (cross β p e x y false) - avg (p^N) (cross β p e x y true) := by
  have hd : p.Coprime 2 := (Nat.coprime_primes h Nat.prime_two).mpr (by omega)
  have heq (u : Bool) :
      avg (p^N) (trial β p e x y u) + avg (p^N) (cross β p e x y u) =
        avg (p^N) (fun n => gain x p (cap e p (n+1)) * gain y p (cap e p (n+1+1))) -
        avg (p^N) (fun n => loss x β p (cap e p n)) * gain y p 0 := by
    rw [← avg_add,avg_congr (fun n => decompose hp hβ x y u n),avg_sub,avg_mul]
    cases u
    · rfl
    rw [show (fun n => loss x β p (cap e p (offset true n))) =
        (fun n => loss x β p (cap e p (2*n+3))) from rfl,avg_cap h.pos hd he]
  linarith only [heq true,heq false]

/-- Of two upper sets in a linear order, one contains the other. -/
private theorem nested (x y : ℝ) (p : ℕ) (hβ : 0 ≤ β) :
    (∀ i : ℕ, 0 ≤ x + (i:ℝ)/p → 0 ≤ y ∧ y < β*i/p) ∨
    (∀ i : ℕ, 0 ≤ y ∧ y < β*i/p → 0 ≤ x + (i:ℝ)/p) := by
  by_cases h : ∀ i : ℕ, 0 ≤ x + (i:ℝ)/p → 0 ≤ y ∧ y < β*i/p
  · exact Or.inl h
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  right
  intro i hi
  rcases le_total j i with hle|hle
  · exact hj.trans (by gcongr)
  exact (hi.2.not_ge ((le_trans (by gcongr) (hj' hi.1)))).elim

/-- Replacing n,n+1 by 2n+3,2n+5 can only increase the joint
probability, for arbitrary background scores x and y. -/
theorem swap (h : p.Prime) (hp : 3 ≤ p) (hβ : 0 ≤ β) (he : e ≤ N)
    (x y : ℝ) :
    avg (p^N) (trial β p e x y false) ≤ avg (p^N) (trial β p e x y true) := by
  rw [← sub_nonneg,cancel h hp hβ he,sub_nonneg]
  rcases nested x y p hβ with h₁|h₂
  · apply avg_mono
    intro n
    unfold cross gain loss
    by_cases hh : 0 ≤ x + (cap e p (n+1):ℝ)/p
    · simp only [bit_yes hh,offset,Bool.false_eq_true,↓reduceIte,bit_yes (h₁ _ hh),one_mul]
      exact bit_le _
    rw [bit_no hh,zero_mul,zero_mul]
  have heq : avg (p^N) (cross β p e x y false) =
      avg (p^N) (fun n => loss y β p (cap e p (n+1))) := by
    apply avg_congr
    intro n
    simp only [cross,offset,Bool.false_eq_true,↓reduceIte,gain,loss]
    by_cases hh : 0 ≤ y ∧ y < β*cap e p (n+1)/p
    · rw [bit_yes (h₂ _ hh),one_mul]
    rw [bit_no hh,mul_zero]
  have hd : p.Coprime 2 := (Nat.coprime_primes h Nat.prime_two).mpr (by omega)
  have htr : avg (p^N) (fun n => loss y β p (cap e p (offset true (n+1)))) =
      avg (p^N) (fun n => loss y β p (cap e p (n+1))) := by
    simp only [offset,↓reduceIte,mul_add,mul_one,add_assoc]
    rw [avg_cap h.pos hd he]
    exact (avg_translate (f := fun n => loss y β p (cap e p n)) (pow_pos h.pos N)
      (fun h => congrArg _ (cap_mod (h.of_dvd (Nat.pow_dvd_pow _ he)))) 1).symm
  rw [heq,← htr]
  exact avg_mono fun _ => mul_le_of_le_one_left (bit_nonneg _) (bit_le _)

/-- At three the two large valuations coincide in the original pair
and cannot both reach level two after the change. -/
theorem swap_strict {m : ℕ} (hm : m ≤ e) (he : e ≤ N) (hβ : 0 ≤ β) {x y : ℝ}
    (hx : x + 1/3 < 0) (hy : β/3 ≤ y)
    (hx' : 0 ≤ x + m/3) (hy' : y < β*m/3) :
    1/(3:ℝ)^m ≤ avg (3^N) (trial β 3 e x y true) - avg (3^N) (trial β 3 e x y false) := by
  rw [cancel Nat.prime_three le_rfl hβ he]
  have h₀ : avg (3^N) (cross β 3 e x y true) = 0 := by
    rw [← avg_const (pow_pos (by decide : 0 < 3) N) 0]
    apply avg_congr
    intro n
    simp only [cross,gain,loss,Nat.cast_ofNat,offset,↓reduceIte]
    by_cases ha : 0 ≤ x+(cap e 3 (n+1):ℝ)/3
    · have hi : 2 ≤ cap e 3 (n+1) := by
        by_contra! ht
        have hh : (cap e 3 (n+1):ℝ) ≤ 1 := by exact_mod_cast (by omega : cap e 3 (n+1) ≤ 1)
        linarith
      have hu : 9 ∣ n+1 := (Nat.pow_dvd_pow 3 hi).trans (cap_dvd ..)
      have hv : cap e 3 (2*(n+1)+3) ≤ 1 := by
        by_contra! ht
        have hw : 9 ∣ 2*(n+1)+3 := (Nat.pow_dvd_pow 3 (show 2 ≤ _ from ht)).trans (cap_dvd ..)
        omega
      have hh : β*cap e 3 (2*(n+1)+3)/3 ≤ y :=
        le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hβ
          (by exact_mod_cast hv)) (by norm_num)) hy
      rw [bit_no (show ¬(0 ≤ y ∧ y < β*cap e 3 (2*(n+1)+3)/3) from
        fun h => (not_lt.mpr hh) h.2),mul_zero]
    rw [bit_no ha,zero_mul]
  rw [h₀,sub_zero]
  have hlev := avg_level (by decide : 0 < 3) (Nat.coprime_one_right _) (hm.trans he) 1
  simp only [one_mul,Nat.cast_ofNat] at hlev
  rw [← hlev]
  apply avg_mono
  intro n
  by_cases hn : m ≤ cap N 3 (n+1)
  · have h := (le_cap hm).mpr ((le_cap (hm.trans he)).mp hn)
    have hx'' : 0 ≤ x + (cap e 3 (n+1):ℝ)/3 := hx'.trans (by gcongr)
    have hy'' : 0 ≤ y ∧ y < β*cap e 3 (n+1)/3 :=
      ⟨(by positivity : 0 ≤ β/3).trans hy,hy'.trans_le (by gcongr)⟩
    simp only [bit_yes hn,cross,gain,loss,offset,Bool.false_eq_true,↓reduceIte,
      Nat.cast_ofNat,bit_yes hx'',bit_yes hy'',one_mul,le_refl]
  rw [bit_no hn]
  exact mul_nonneg (bit_nonneg _) (bit_nonneg _)

end NumberTheory.Distribution.PrimeArcs.Pair
