module

public import NumberTheory.Correlations.CompositePowers
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The closest pair containing a composite prime power

For every M ≥ 9, the unique minimizing pair in increasing order is
(p, p²), where p is the largest prime with p² ≤ M. Bertrand's postulate
suffices for this finite statement. The cutoff is sharp.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations

open Finset

variable {a b p q M : ℕ}

/-- Largest prime whose square fits, or zero if there is none. -/
def squarePrime (M : ℕ) : ℕ := M.sqrt.primesLE.sup id

theorem le_squarePrime (hp : p.Prime) (h : p^2 ≤ M) : p ≤ squarePrime M := by
  exact le_sup (f := id) (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr (by rwa [← sq]),hp⟩)

theorem squarePrime_spec (hm : 4 ≤ M) :
    (squarePrime M).Prime ∧ (squarePrime M)^2 ≤ M := by
  have h : M.sqrt.primesLE.Nonempty :=
    ⟨2,Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr hm,Nat.prime_two⟩⟩
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ h id
  rw [squarePrime,he,id_eq]
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hp,by rw [sq]; exact Nat.le_sqrt.mp hl⟩

theorem squarePrime_pair (hm : 4 ≤ M) :
    CompositePair M (squarePrime M) ((squarePrime M)^2) := by
  obtain ⟨hp,hle⟩ := squarePrime_spec hm
  refine ⟨hp.isPrimePow,hp.isPrimePow.pow (by decide),?_,hle,
    fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) h.2⟩
  rw [sq]
  exact lt_mul_self hp.one_lt

/-- For p ≥ 5 there is a prime q ≥ 2p whose square fits as soon as
p³ does. Bertrand's postulate suffices from 16 on. -/
private theorem twice_base (hp : p.Prime) (hs : 5 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ 2*p ≤ q ∧ q^2 ≤ p^3 := by
  by_cases h : 16 ≤ p
  · obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*p) (by omega)
    refine ⟨q,hq,hl.le,(Nat.pow_le_pow_left hu 2).trans ?_⟩
    nlinarith only [Nat.mul_le_mul_right (p^2) h]
  have hl : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have table : ∀ x : Fin 16, x.val.Prime → 5 ≤ x.val →
        x.val = 5 ∨ x.val = 7 ∨ x.val = 11 ∨ x.val = 13 := by decide
    exact table ⟨p,by omega⟩ hp hs
  rcases hl with rfl|rfl|rfl|rfl
  · exact ⟨11,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨23,by decide⟩
  · exact ⟨29,by decide⟩

/-- The cases 2 and 3 are the only ones where doubling the base
can fail. The next available squares are 25 and 49 respectively. -/
private theorem high_exponent {j : ℕ} (hm : 9 ≤ M) (hp : p.Prime)
    (hj : 3 ≤ j) (hle : p^j ≤ M) :
    p < squarePrime M ∧ p^(j+2) ≤ (squarePrime M)^4 := by
  let r := squarePrime M
  have hr : 3 ≤ r := le_squarePrime Nat.prime_three hm
  have hc : p^3 ≤ M := (Nat.pow_le_pow_right hp.pos hj).trans hle
  by_cases hs : 2*p ≤ r
  · obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
    have hM : M < q^2 := lt_of_not_ge (fun h => hl.not_ge (le_squarePrime hq h))
    have hn := hp.pos
    refine ⟨show p < r by omega,?_⟩
    rw [pow_add]
    calc
      _ ≤ q^2*p^2 := Nat.mul_le_mul_right _ (hle.trans hM.le)
      _ = (q*p)^2 := (mul_pow _ _ _).symm
      _ ≤ (r*r)^2 := Nat.pow_le_pow_left (by
        calc
          _ ≤ 2*r*p := Nat.mul_le_mul_right p hu
          _ = r*(2*p) := by ring
          _ ≤ _ := Nat.mul_le_mul_left r hs) 2
      _ = r^4 := by ring
  have hsmall : p < 5 := by
    by_contra! h
    obtain ⟨q,hq,h₁,h₂⟩ := twice_base hp h
    exact hs (h₁.trans (le_squarePrime hq (h₂.trans hc)))
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  rcases (by omega : p = 2 ∨ p = 3) with rfl|rfl
  · have hM : M < 5^2 := lt_of_not_ge fun h =>
      (show ¬5 ≤ r by omega) (le_squarePrime (by decide) h)
    have hf : j ≤ 4 := by
      by_contra! h
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ j by omega)).trans hle
      omega
    exact ⟨show 2 < r by omega,(Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hf 2)).trans
      ((by decide : 2^(4+2) ≤ 3^4).trans (Nat.pow_le_pow_left hr _))⟩
  have hr' : 5 ≤ r := le_squarePrime (by decide) ((by decide : 5^2 ≤ 3^3).trans hc)
  have hM : M < 7^2 := lt_of_not_ge fun h =>
    (show ¬7 ≤ r by omega) (le_squarePrime (by decide) h)
  have hf : j = 3 := by
    by_contra h
    have hh := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ j by omega)).trans hle
    omega
  subst j
  exact ⟨show 3 < r by omega,(by decide : 3^(3+2) ≤ 5^4).trans (Nat.pow_le_pow_left hr' _)⟩

private theorem gain_strict {j : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hpow : p^(j+2) ≤ q^4) : gain q 2 < gain p j := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hlt' : (p:ℝ) < q := by exact_mod_cast hlt
  have hlo := sub_pos.mpr hp'
  have hhi := sub_pos.mpr hq'
  have hn := hp.pos
  have hn' := hq.pos
  rw [gain,gain,div_lt_div_iff₀ (by positivity) (by positivity),← mul_assoc,← mul_assoc]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by nlinarith)
    (by exact_mod_cast hpow) (by positivity) (by positivity)

/-- A composite pair with gap at most the candidate gap has to be
the candidate itself. This holds for every cutoff from nine on. -/
theorem composite_minimum (hm : 9 ≤ M) :
    CompositePair M (squarePrime M) ((squarePrime M)^2) ∧
      ∀ a b : ℕ, CompositePair M a b →
        (|coefficient a - coefficient b| ≤ gain (squarePrime M) 2 ↔
          a = squarePrime M ∧ b = (squarePrime M)^2) := by
  have hm' : 4 ≤ M := by omega
  have hr := (squarePrime_spec hm').1
  refine ⟨squarePrime_pair hm',fun a b h => ⟨fun hle => ?_,?_⟩⟩
  · rcases h.split with ⟨p,hp,hs,hl⟩|⟨p,e,f,hp,he,hef,rfl,rfl⟩
    · have h3 : (3:ℝ) ≤ squarePrime M := by exact_mod_cast le_squarePrime Nat.prime_three hm
      have h₁ : 0 < (squarePrime M:ℝ)-1 := by linarith
      have hn := hp.pos
      have hn' := hr.pos
      apply False.elim (hl.not_ge (hle.trans ?_))
      rw [gain,div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (le_squarePrime hp hs)) 4) (by positivity) (by positivity)
    rw [abs_sub_comm] at hle
    have hg := (last_gain hp hef).trans ((le_abs_self _).trans hle)
    have hf : f = 2 := by
      by_contra hn
      obtain ⟨hl,hu⟩ := high_exponent hm hp (show 3 ≤ f by omega) h.le
      exact hg.not_gt (gain_strict hp hr hl hu)
    subst f
    have hex : p = squarePrime M :=
      (le_squarePrime hp h.le).eq_or_lt.resolve_right fun hl =>
        hg.not_gt (gain_strict hp hr hl (Nat.pow_le_pow_left hl.le 4))
    rw [show e = 1 by omega,pow_one,hex]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact (square_increment hr).le

/-- The set defining this infimum is nonempty for every M ≥ 4. -/
def compositeGap (M : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ a b : ℕ, CompositePair M a b ∧ |coefficient a - coefficient b| = x}

theorem compositeGap_eq (hm : 9 ≤ M) : compositeGap M = gain (squarePrime M) 2 := by
  have h := composite_minimum hm
  have he := square_increment (squarePrime_spec (show 4 ≤ M by omega)).1
  apply IsLeast.csInf_eq
  refine ⟨⟨_,_,h.1,he⟩,?_⟩
  rintro _ ⟨a,b,hab,rfl⟩
  by_contra! hl
  obtain ⟨rfl,rfl⟩ := (h.2 a b hab).mp hl.le
  exact hl.ne he

/-- At M = 8 the composite pair (4,8) already beats (2,4). -/
theorem eight_exception :
    squarePrime 8 = 2 ∧ CompositePair 8 4 8 ∧
      |coefficient 4 - coefficient 8| < |coefficient 2 - coefficient 4| := by
  have hp := Nat.prime_two
  have h4 : IsPrimePow 4 := hp.isPrimePow.pow (by decide : 2 ≠ 0)
  have h8 : IsPrimePow 8 := hp.isPrimePow.pow (by decide : 3 ≠ 0)
  have he : squarePrime 8 = 2 := by
    have h := (squarePrime_spec (by decide : 4 ≤ 8)).2
    have hl := le_squarePrime hp (by decide : 2^2 ≤ 8)
    exact le_antisymm (le_of_not_gt fun hg => (by decide : ¬3^2 ≤ 8)
      ((Nat.pow_le_pow_left hg 2).trans h)) hl
  refine ⟨he,⟨h4,h8,by decide,le_rfl,by decide⟩,?_⟩
  have hs : coefficient 8 - coefficient 4 = gain 2 3 := by
    have hd := prime_increment hp (by decide : (2:ℕ)^2 ≠ 0)
    rw [Nat.factorization_pow_self hp] at hd
    exact hd
  have hs' : |coefficient 2 - coefficient 4| = gain 2 2 := square_increment hp
  have hgap : |coefficient 4 - coefficient 8| = gain 2 3 :=
    (abs_sub_comm _ _).trans ((congrArg abs hs).trans (abs_of_pos (gain_pos hp 3)))
  exact hgap.trans_lt ((by norm_num [gain] : gain 2 3 < gain 2 2).trans_eq hs'.symm)

end NumberTheory.Correlations
