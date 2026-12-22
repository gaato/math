module

public import NumberTheory.Distribution.PrimeArcs.PairControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Success pairs on the integer grid

Reflecting the grid of odd multiplier one and translating the grid of
multiplier two puts both into the form of the local experiments. The
prime two is independent of the odd part and has the same law in both.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs.Pair

open Finset

def modulus (N : ℕ) (s : Finset ℕ) := 2^N * period N s
def factor (u : Bool) : ℕ := if u then 2 else 1

/-- The score on the grid of mesh 2^(-j), at the point n/2^j. -/
def value (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (N j : ℕ) (u : Bool) (n : ℕ) :=
  ((cap (N+j) 2 n:ℝ)-j)/2 +
    (cappedSum s E n - β * cappedSum s E (factor u*n + 2^j))

def pair (β : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (N : ℕ) (T : ℝ) (u : Bool) (n : ℕ) :=
  bit (T ≤ value β s E N 0 u n) * bit (T ≤ value β s E N 0 u (n+1))

variable {N : ℕ} {s : Finset ℕ} {E : ℕ → ℕ}

theorem pos (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : 0 < modulus N s :=
  Nat.mul_pos (by positivity) (period_pos N hs)

theorem odd (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) :
    (2^N).Coprime (period N s) :=
  coprime N (fun p hp => (hs p hp).1) Nat.prime_two (fun h => by have := (hs 2 h).2; omega)

theorem value_mod (he : ∀ p ∈ s, E p ≤ N) (β : ℝ) (j : ℕ) (u : Bool) {i k : ℕ}
    (h : i ≡ k [MOD 2^j * modulus N s]) :
    value β s E N j u i = value β s E N j u k := by
  have h₂ : 2^(N+j) ∣ 2^j * modulus N s := by
    rw [add_comm,pow_add,modulus,← mul_assoc]
    exact dvd_mul_right ..
  have ho := h.of_dvd ((dvd_mul_left (period N s) (2^N)).trans (dvd_mul_left _ (2^j)))
  rw [value,value,cap_mod (h.of_dvd h₂),cappedSum_mod he ho,
    cappedSum_mod he ((ho.mul_left _).add_right _)]

theorem pair_mod (he : ∀ p ∈ s, E p ≤ N) (β T : ℝ) (u : Bool) {i k : ℕ}
    (h : i ≡ k [MOD modulus N s]) : pair β s E N T u i = pair β s E N T u k := by
  have h' : i ≡ k [MOD 2^0 * modulus N s] := by simpa using h
  rw [pair,pair,value_mod he β 0 u h',value_mod he β 0 u (h'.add_right 1)]

private theorem reflect_sum (he : ∀ p ∈ s, E p ≤ N) {i k : ℕ}
    (h : modulus N s ∣ i+k) : cappedSum s E i = cappedSum s E k := by
  refine sum_congr rfl fun p hp => ?_
  have hd : p^(E p) ∣ modulus N s :=
    (Nat.pow_dvd_pow p (he p hp)).trans ((dvd_prod_of_mem (fun p => p^N) hp).trans
      (dvd_mul_left _ _))
  rw [cap_reflect (hd.trans h)]

def row (N : ℕ) (T : ℝ) (n : ℕ) := (cap N 2 (n+1):ℝ)/2 - T

private theorem reflect (he : ∀ p ∈ s, E p ≤ N) (β T : ℝ) {i j : ℕ}
    (h : modulus N s ∣ i+j+2) :
    pair β s E N T false i =
      experiment β s E (row N T j) (row N T (j+1)) false j := by
  have h₀ : modulus N s ∣ i+(j+1+1) := by rwa [show i+(j+1+1) = i+j+2 by omega]
  have h₁ : modulus N s ∣ i+1+(j+1) := by rwa [show i+1+(j+1) = i+j+2 by omega]
  have h₂ : modulus N s ∣ i+1+1+j := by rwa [show i+1+1+j = i+j+2 by omega]
  have h₃ : 2^N ∣ modulus N s := dvd_mul_right ..
  simp only [pair,value,factor,experiment,hit,sum_eq,offset,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero,Nat.cast_zero,sub_zero,pow_zero,one_mul,row,cap_reflect (h₃.trans h₀),
    cap_reflect (h₃.trans h₁),reflect_sum he h₀,reflect_sum he h₁,reflect_sum he h₂]
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub,sub_nonneg,sub_nonneg,mul_comm]

private theorem translate (β T : ℝ) (s : Finset ℕ) (E : ℕ → ℕ) (N n : ℕ) :
    pair β s E N T true (n+1) =
      experiment β s E (row N T n) (row N T (n+1)) true n := by
  simp only [pair,value,factor,experiment,hit,sum_eq,offset,↓reduceIte,Nat.add_zero,
    Nat.cast_zero,sub_zero,pow_zero,row,sub_add_eq_add_sub,sub_nonneg,
    show 2*(n+1)+1 = 2*n+3 by omega,show 2*(n+1+1)+1 = 2*(n+1)+3 by omega]

theorem pair_avg (hs : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) (he : ∀ p ∈ s, E p ≤ N)
    (β T : ℝ) (u : Bool) :
    avg (modulus N s) (pair β s E N T u) =
      avg (2^N) (fun n => avg (period N s)
        (experiment β s E (row N T n) (row N T (n+1)) u)) := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (hs p h).1
  let F := fun i j => experiment β s E (row N T i) (row N T (i+1)) u j
  have eq := avg_crt (by positivity) (period_pos N hp) (odd N hs) F (by
    intro n i j hi hj
    unfold F row
    rw [cap_mod (hi.add_right 1),cap_mod ((hi.add_right 1).add_right 1),
      experiment_mod he _ _ _ u hj])
  refine Eq.trans ?_ eq
  cases u
  · exact avg_reflect (pos N hp) (pair_mod he β T false) (fun _ _ h => reflect he β T h)
  rw [← avg_translate (pos N hp) (pair_mod he β T true) 1]
  exact avg_congr (translate β T s E N)

end NumberTheory.Distribution.PrimeArcs.Pair
