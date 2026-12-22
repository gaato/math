module

public import NumberTheory.Counting.RadicalValues.Layers
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three groups of prime powers suffice for cubic growth
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.RadicalValues
open Finset
open scoped Classical

open UniqueFactorizationMonoid

variable {x K : ℕ}

private def Packed (x K : ℕ) : Prop :=
  ∃ a b c : ℕ, x = a*b*c ∧ radical a ≤ K ∧ radical b ≤ K ∧ radical c ≤ K ∧
    radical a * radical b * radical c ≤ radical x

private theorem joined (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

private theorem support {p t e : ℕ} (hp : p.Prime) (he : 0 < e) (ht : ¬p ∣ t) :
    radical (p^e*t) = p * radical t := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp
    ((hp.coprime_iff_not_dvd.mpr ht).pow_left e)),radical_pow_of_prime
    (Nat.prime_iff.mp hp) he.ne']
  simp

/-- If the fourth factor does not fit beside a, then b and c fit together.
This uses the full product budget only once. -/
private theorem pack (hx : 0 < x) (hk : radical x ≤ K^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ K) : Packed x K := by
  induction x using Nat.recOnPrimePow with
  | zero => omega
  | one =>
    have hK : 1 ≤ K := by
      by_contra! hn
      simp [show K = 0 by omega] at hk
    exact ⟨1,1,1,by simp,by simpa using hK,by simpa using hK,by simpa using hK,by simp⟩
  | prime_pow_mul t p e hp ht he ih =>
    have hpow : p^e ∣ p^e*t := dvd_mul_right ..
    have hp' := hs p hp ((dvd_pow_self _ he.ne').trans hpow)
    unfold Packed
    rw [support hp he ht] at hk ⊢
    have ht' : 0 < t := Nat.pos_of_dvd_of_pos (dvd_mul_left t (p^e)) hx
    have hr := (Nat.le_mul_of_pos_left (radical t) hp.pos).trans hk
    obtain ⟨a,b,c,eq,ha,hb,hc,hu⟩ :=
      ih ht' hr (fun q hq hd => hs q hq (hd.trans (dvd_mul_left ..)))
    have h : p * radical a * (radical b * radical c) ≤ p * radical t := by
      rw [mul_assoc,← mul_assoc (radical a)]
      exact Nat.mul_le_mul_left _ hu
    have hpe : radical (p^e) = p := by
      rw [radical_pow_of_prime (Nat.prime_iff.mp hp) he.ne']
      simp
    by_cases hpa : p * radical a ≤ K
    · have hj := joined (p^e) a
      rw [hpe] at hj
      refine ⟨p^e*a,b,c,by rw [eq]; ring,hj.trans hpa,hb,hc,?_⟩
      rw [mul_assoc]
      exact (Nat.mul_le_mul_right _ hj).trans h
    have hbc : radical b * radical c ≤ K := by
      by_contra! h'
      exact (h.trans hk).not_gt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) h')
    refine ⟨p^e,a,b*c,by rw [eq]; ring,hpe.le.trans hp',ha,(joined ..).trans hbc,?_⟩
    rw [hpe]
    exact (Nat.mul_le_mul_left _ (joined ..)).trans h

variable {n L : ℕ}

/-- The useful interval for a fixed modulus still has length K m / rad m. -/
def ShortInterval (n x K : ℕ) : Prop :=
  ∃ m : ℕ, m ∣ x ∧ radical m ≤ K ∧ n * radical m ≤ K*m

private def rep (a : ℕ) := a / radical a

private theorem prod_rep (a : ℕ) : radical a * rep a = a :=
  Nat.mul_div_cancel' radical_dvd_self

private theorem use_factor {a : ℕ} (hd : a ∣ x) (ha : radical a ≤ K)
    (h : n ≤ K*rep a) : ShortInterval n x K := by
  refine ⟨a,hd,ha, (Nat.mul_le_mul_right _ h).trans_eq ?_⟩
  rw [mul_assoc,mul_comm (rep a),prod_rep]

private theorem grouped (hg : Packed x K) (hk : radical x ≤ K^2) (hn : n^3 ≤ x) :
    ShortInterval n x K := by
  obtain ⟨a,b,c,he,ha,hb,hc,hr⟩ := hg
  let t := max (rep a) (max (rep b) (rep c))
  have hK : 0 < K := lt_of_lt_of_le (Nat.radical_pos a) ha
  have hu : n ≤ K*t := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    apply hn.trans
    calc
      x = radical a * radical b * radical c * (rep a * rep b * rep c) := by
        rw [mul_mul_mul_comm (radical a * radical b),mul_mul_mul_comm (radical a),
          prod_rep,prod_rep,prod_rep,he]
      _ ≤ K^3*(t*t*t) := Nat.mul_le_mul
        ((hr.trans hk).trans (Nat.pow_le_pow_right hK (by decide)))
        (Nat.mul_le_mul (Nat.mul_le_mul (le_max_left ..)
          ((le_max_left ..).trans (le_max_right ..))) ((le_max_right ..).trans (le_max_right ..)))
      _ = _ := by ring
  rcases max_choice (rep a) (max (rep b) (rep c)) with h|h
  · exact use_factor (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _) ha (h ▸ hu)
  rcases max_choice (rep b) (rep c) with h'|h'
  · exact use_factor (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _) hb
      (by rwa [← h',← h])
  exact use_factor (by rw [he]; exact dvd_mul_left ..) hc (by rwa [← h',← h])

def Covered (n x K L : ℕ) : Prop := ShortInterval n x K ∨
  ∃ k p e : ℕ, 0 < k ∧ radical k ≤ K ∧ p.Prime ∧ K < p ∧ 2 ≤ e ∧ e ≤ L ∧ x = k*p^e

private theorem from_packing (hx : 0 < x) (hk : radical x ≤ K^2)
    (hn : n^2 ≤ x) (hu : x ≤ K^L) (packed : Packed x K → ShortInterval n x K) :
    Covered n x K L := by
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ K
  · exact Or.inl (packed (pack hx hk hs))
  push Not at hs
  obtain ⟨p,hp,hd,hb⟩ := hs
  let e := x.factorization p
  let k := x / p^e
  have he : 0 < e := hp.factorization_pos_of_dvd hx.ne' hd
  have h : p^e*k = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have hc : ¬p ∣ k := hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp hx.ne')
  have hr : p * radical k ≤ K^2 := by rw [← support hp he hc,h]; exact hk
  have hy : radical k ≤ K := by
    by_contra! h'
    exact hr.not_gt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hb h')
  have hd' : k ∣ x := ⟨_,h.symm.trans (mul_comm ..)⟩
  have ht := Nat.pos_of_dvd_of_pos hd' hx
  rcases eq_or_lt_of_le (show 1 ≤ e from he) with he'|he'
  · left
    apply use_factor hd' hy
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    apply hn.trans
    calc
      x = p * radical k * rep k := by rw [mul_assoc,prod_rep,← h]; simp [← he']
      _ ≤ K^2*(rep k)^2 := Nat.mul_le_mul hr (Nat.le_pow (by decide))
      _ = _ := by rw [mul_pow]
  right
  refine ⟨k,p,e,ht,hy,hp,hb,he',?_,h.symm.trans (mul_comm ..)⟩
  by_contra! h'
  have hpow : p^e ≤ K^L := (Nat.le_mul_of_pos_right _ ht).trans (h.le.trans hu)
  exact hpow.not_gt ((Nat.pow_le_pow_left hb.le _).trans_lt
    (Nat.pow_lt_pow_right hp.one_lt h'))

/-- For cubic or faster growth, any obstruction to a short congruence
interval comes from a prime larger than K occurring at least twice. -/
theorem split_cubic (hx : 0 < x) (hk : radical x ≤ K^2) (hn : n^3 ≤ x) (hu : x ≤ K^L) :
    Covered n x K L := by
  have hl : n^2 ≤ x := by
    rcases n.eq_zero_or_pos with rfl|hp
    · simp
    exact (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans hn
  exact from_packing hx hk hl hu (fun hg => grouped hg hk hn)

private theorem two_groups {a b : ℕ} (ha : radical a ≤ K)
    (hb : radical b ≤ K) (hn : n^2 ≤ a*b) : ShortInterval n (a*b) K := by
  have upper : n ≤ K * max (rep a) (rep b) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    apply hn.trans
    rw [sq]
    have h1 : a ≤ K * max (rep a) (rep b) :=
      (prod_rep a).symm.le.trans (Nat.mul_le_mul ha (le_max_left ..))
    have h2 : b ≤ K * max (rep a) (rep b) :=
      (prod_rep b).symm.le.trans (Nat.mul_le_mul hb (le_max_right ..))
    exact Nat.mul_le_mul h1 h2
  rcases max_choice (rep a) (rep b) with h|h
  · exact use_factor (dvd_mul_right ..) ha (by rwa [← h])
  exact use_factor (dvd_mul_left ..) hb (by rwa [← h])

/-- In the quadratic case a smaller radical budget lets us merge two
groups. The three pairwise products multiply to the squared radical. -/
theorem split_quadratic (hx : 0 < x) (hk : radical x ^ 2 ≤ K^3)
    (hn : n^2 ≤ x) (hu : x ≤ K^L) : Covered n x K L := by
  have hK : 0 < K := by
    have := Nat.radical_pos x
    by_contra! h
    rw [show K = 0 by omega] at hk
    simp at hk
  have hr : radical x ≤ K^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul]
    exact hk.trans (Nat.pow_le_pow_right hK (by decide))
  apply from_packing hx hr hn hu
  rintro ⟨a,b,c,rfl,ha,hb,hc,h⟩
  by_cases h₁ : radical a * radical b ≤ K
  · exact two_groups ((joined ..).trans h₁) hc hn
  by_cases h₂ : radical b * radical c ≤ K
  · rw [mul_assoc] at hn ⊢
    exact two_groups ha ((joined ..).trans h₂) hn
  have h₃ : radical a * radical c ≤ K := by
    by_contra! h'
    have ht := (Nat.pow_le_pow_left h 2).trans hk
    exact ht.not_gt (calc
      K^3 = K*K*K := by ring
      _ < (radical a * radical b) * (radical b * radical c) * (radical a * radical c) :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) h'
      _ = _ := by ring)
  rw [mul_right_comm] at hn ⊢
  exact two_groups ((joined ..).trans h₃) hb hn

end NumberTheory.Counting.RadicalValues
