module

public import NumberTheory.Distribution.DyadicPatterns.Contributions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scores at all resolutions on the same periodic table

Dividing the numerator of a dyadic offset by two removes one
two-adic layer. The odd valuations at that point do not change.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l j h k v N : ℕ} {s : Finset ℕ} {E : ℕ → ℕ}

def table (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (N j u n : ℕ) :=
  ((cap (N+j) 2 n:ℝ)-j)/2 +
    (cappedSum s E n - β * cappedSum s E (u*n + 2^j))

theorem table_mod (he : ∀ p ∈ s, E p ≤ N) (β : ℝ) (u : ℕ) {i b : ℕ}
    (h : i ≡ b [MOD 2^j * Pair.modulus N s]) :
    table β s E N j u i = table β s E N j u b := by
  have h₂ : 2^(N+j) ∣ 2^j * Pair.modulus N s := by
    rw [add_comm,pow_add,Pair.modulus,← mul_assoc]
    exact dvd_mul_right ..
  have ho := h.of_dvd ((dvd_mul_left (period N s) (2^N)).trans (dvd_mul_left _ (2^j)))
  rw [table,table,cap_mod (h.of_dvd h₂),cappedSum_mod he ho,
    cappedSum_mod he ((ho.mul_left _).add_right _)]

theorem table_scale (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (β : ℝ) (E : ℕ → ℕ)
    (N k x v : ℕ) (hj : h ≤ j) :
    table β s E N j (2^k) (2^j*x+2^(j-h)*v) =
    table β s E N h (2^k) (2^h*x+v) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left,table,table,
    show 2^(h+d)*x+2^d*v = 2^d*(2^h*x+v) by rw [pow_add]; ring,
    show 2^k*(2^d*(2^h*x+v))+2^(h+d) = 2^d*(2^k*(2^h*x+v)+2^h) by rw [pow_add]; ring,
    Pair.sum_scale hs,Pair.sum_scale hs,← add_assoc N h d,Pair.cap_scale]
  push_cast
  ring

def bias (N h x v : ℕ) := ((cap (N+h) 2 (2^h*x+v):ℝ) - h)/2

theorem row_eq (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (β : ℝ) (E : ℕ → ℕ)
    (N h k x v : ℕ) :
    table β s E N h (2^k) (2^h*x+v) =
      bias N h x v +
      (cappedSum s E (argument (2^k) h x v true) -
        β * cappedSum s E (argument (2^k) h x v false)) := by
  simp only [table,bias,argument,↓reduceIte,Bool.false_eq_true,add_zero,Pair.sum_scale hs]

theorem bias_bounds {x : ℕ} (hx : x ≡ 1 [MOD 2^(l+2)]) (hv : v ∈ grid l h) (N : ℕ) :
    -(h:ℝ) ≤ bias N h x v ∧ bias N h x v ≤ l+2 := by
  have he : 0 < 2^h*1+v := by positivity
  have hl : 2^h*1+v < 2^(h+(l+2)) := by
    have hd := Nat.lt_two_pow_self (n := l+1)
    rw [pow_add]
    have hh := Nat.mul_lt_mul_of_pos_left
      (hd.trans_le (Nat.pow_le_pow_right (by decide) (by omega : l+1 ≤ l+2)))
      (by positivity : 0 < 2^h)
    rw [mul_add,mul_comm (2^h) l] at hh
    have := mem_grid.mp hv
    omega
  have hn : ¬ 2^(h+(l+2)) ∣ 2^h*x+v := by
    rw [pow_add,((hx.mul_left' (2^h)).add_right v).dvd_iff (dvd_refl _)]
    rw [← pow_add]
    exact fun hd => hl.not_ge (Nat.le_of_dvd he hd)
  have hb : cap (N+h) 2 (2^h*x+v) < h+(l+2) :=
    lt_of_not_ge fun hh => hn ((Nat.pow_dvd_pow 2 hh).trans (cap_dvd ..))
  unfold bias
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (cap (N+h) 2 (2^h*x+v)),Nat.cast_nonneg (α := ℝ) h]
  have h' : (cap (N+h) 2 (2^h*x+v):ℝ) < h+(l+2:ℝ) := by exact_mod_cast hb
  linarith [Nat.cast_nonneg (α := ℝ) l]

theorem bias_fine (hh : 0 < h) (hv : ¬2 ∣ v) (N x : ℕ) :
    bias N h x v = -(h:ℝ)/2 := by
  have hn : ¬2 ∣ 2^h*x+v := by
    rw [← Nat.dvd_add_iff_right ((dvd_pow_self 2 hh.ne').mul_right x)]
    exact hv
  have he : cap (N+h) 2 (2^h*x+v) = 0 :=
    Nat.eq_zero_of_not_pos (mt (cap_pos (by omega : 0 < N+h)).mp hn)
  simp [bias,he]

end NumberTheory.Distribution.DyadicPatterns
