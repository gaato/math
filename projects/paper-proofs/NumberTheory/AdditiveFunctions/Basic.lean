module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Completely additive functions on the positive integers

A positive value at a single prime already gives infinitely many
omitted values and infinitely many singletons for n F(n).
-/

@[expose] public section
namespace NumberTheory.AdditiveFunctions

open Finset

def additive (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  n.factorization.sum fun p a => w p * a

theorem additive_mul (w : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    additive w (a*b) = additive w a + additive w b := by
  unfold additive
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (by simp) (by intros; rw [mul_add])

variable {p n : ℕ}

def val (p n : ℕ) : ℕ := n.factorization p

theorem val_le (p : ℕ) (hn : n ≠ 0) : val p n ≤ Nat.log 2 n := by
  by_cases hp : p.Prime
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)))
  · simp [val, Nat.factorization_eq_zero_of_not_prime _ hp]

def AdditiveOnPos (F : ℕ → ℕ) : Prop :=
  ∀ m n, m ≠ 0 → n ≠ 0 → F (m*n) = F m + F n

variable {F : ℕ → ℕ}

theorem AdditiveOnPos.power {a : ℕ} (h : AdditiveOnPos F) (ha : 0 < a) (e : ℕ) :
    F (a^e) = e * F a := by
  induction e with
  | zero =>
    have he := h 1 1 one_ne_zero one_ne_zero
    simp only [one_mul] at he
    rw [pow_zero,zero_mul]
    omega
  | succ e ih =>
    rw [pow_succ,h _ _ (pow_ne_zero _ ha.ne') ha.ne',ih,add_mul,one_mul]

theorem AdditiveOnPos.pow (h : AdditiveOnPos F) (hp : p.Prime) (a : ℕ) :
    F (p^a) = a*F p := h.power hp.pos a

/-- The first power of p above the value at p^a is missed. Any
candidate input must itself be a p-power, and the successive positive
values on p-powers increase by a factor strictly greater than p. -/
theorem AdditiveOnPos.empty (h : AdditiveOnPos F) (hp : p.Prime) (hf : 0 < F p) :
    Set.Infinite {y : ℕ | 0 < y ∧ {n : ℕ | n*F n = y}.encard = 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let a := B+1
  have ha : 0 < a := Nat.succ_pos _
  have hp' := hp.pos
  let v := p^a*(a*F p)
  have hv : 0 < v := by unfold v; positivity
  let t := Nat.log p v
  have hlo : v < p^(t+1) := Nat.lt_pow_succ_log_self hp.one_lt v
  have hhi : p^(t+1) ≤ p*v := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hv.ne')
  have hv' : B < v := (Nat.lt_succ_self _).trans ((Nat.lt_pow_self hp.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hf)))
  refine ⟨_,⟨hv.trans hlo, Set.encard_eq_zero.mpr (Set.eq_empty_iff_forall_notMem.mpr ?_)⟩,
    hv'.trans hlo⟩
  intro n he
  change n*F n = p^(t+1) at he
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show n ∣ p^(t+1) from ⟨_,he.symm⟩)
  rw [h.pow hp] at he
  rcases le_or_gt i a with hi | hi
  · exact hlo.not_ge (he.ge.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hi)
      (Nat.mul_le_mul_right _ hi)))
  · have hu : p*v < p^i*(i*F p) := by
      unfold v
      rw [← mul_assoc,← pow_succ']
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hi hf)
        (by positivity : 0 < p^(a+1))) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hi))
    exact hu.not_ge (he.le.trans hhi)

private theorem AdditiveOnPos.mono (h : AdditiveOnPos F) {a b : ℕ}
    (hb : 0 < b) (hd : a ∣ b) : a ≤ b ∧ F a ≤ F b := by
  refine ⟨Nat.le_of_dvd hb hd,?_⟩
  obtain ⟨c,rfl⟩ := hd
  rw [h _ _ (Nat.pos_of_mul_pos_right hb).ne' (Nat.pos_of_mul_pos_left hb).ne']
  exact Nat.le_add_right ..

/-- Once p^t exceeds all the F-values through F(p), the value at
p^(p^t) uniquely determines its input. -/
theorem AdditiveOnPos.singleton (h : AdditiveOnPos F) (hp : p.Prime) (hf : 0 < F p)
    (t : ℕ) (ht : ∀ a, 0 < a → a ≤ F p → F a < p^t) (n : ℕ) :
    n*F n = p^(p^t)*(p^t*F p) ↔ n = p^(p^t) := by
  refine ⟨fun he => ?_,by rintro rfl; rw [h.pow hp]⟩
  have hp' := hp.pos
  have hy : 0 < n*F n := by rw [he]; positivity
  have hn := Nat.pos_of_mul_pos_right hy
  have hd := Nat.pos_of_mul_pos_left hy
  have hd' : 0 < p^t*F p := by positivity
  have hs := congrArg F he
  rw [h _ _ hn.ne' hd.ne',h _ _ (by positivity) hd'.ne',h.pow hp] at hs
  suffices F n = p^t*F p by
    rw [this] at he
    exact Nat.eq_of_mul_eq_mul_right hd' he
  have hv : F n ∣ p^(p^t+t)*F p := by
    rw [pow_add,mul_assoc,← he]
    exact dvd_mul_left ..
  obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hv
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  rcases le_or_gt i t with hi | hi
  · have hdiv : F n ∣ p^t*F p := huv ▸ mul_dvd_mul (pow_dvd_pow p hi) hv
    obtain ⟨h₁,h₂⟩ := h.mono hd' hdiv
    omega
  have hdiv : p^t ∣ F n := huv ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hi.le) v
  obtain ⟨r,hr⟩ := hdiv
  have hr' : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hd : 0 < p^t*r)
  rw [hr,h _ _ (by positivity) hr'.ne',h _ _ (by positivity) hf.ne'] at hs
  rw [hr]
  rcases lt_trichotomy r (F p) with hlt | heq | hgt
  · have hle := Nat.mul_le_mul_left (p^t) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hle
    have := ht r hr' hlt.le
    omega
  · rw [heq]
  · have hle := Nat.mul_le_mul_left (p^t) (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hle
    have := ht _ hf le_rfl
    omega

theorem AdditiveOnPos.singletons (h : AdditiveOnPos F) (hp : p.Prime) (hf : 0 < F p) :
    Set.Infinite {y : ℕ | 0 < y ∧ {n : ℕ | n*F n = y}.encard = 1} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let t := B + ∑ a ∈ range (F p+1), F a
  have ht (a : ℕ) (_ : 0 < a) (ha : a ≤ F p) : F a < p^t :=
    lt_of_le_of_lt ((single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le ha))).trans (Nat.le_add_left ..))
      (Nat.lt_pow_self hp.one_lt)
  have hb : B < p^(p^t)*(p^t*F p) :=
    ((show B ≤ t from Nat.le_add_right ..).trans_lt (Nat.lt_pow_self hp.one_lt)).trans
      ((Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_mul_of_pos_right _
        (Nat.mul_pos (pow_pos hp.pos _) hf)))
  refine ⟨_,⟨Nat.zero_lt_of_lt hb,?_⟩,hb⟩
  have he : {n : ℕ | n*F n = p^(p^t)*(p^t*F p)} = {p^(p^t)} :=
    Set.ext (h.singleton hp hf t ht)
  rw [he, Set.encard_singleton]

end NumberTheory.AdditiveFunctions
