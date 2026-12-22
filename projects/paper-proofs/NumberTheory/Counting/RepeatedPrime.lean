module

public import NumberTheory.Counting.Smooth
public import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.Finset.Sigma

/-!
# Deleting the largest prime

If each cofactor determines its prime extension, deleting the largest prime
sends a family of integers into the set counted by the classical function
T₀ of Ivić and Pomerance, up to two endpoints.
-/

@[expose] public section
namespace NumberTheory.Rankin
open Finset

variable {m n N : ℕ}

/-- The integers up to N whose largest prime factor occurs at least twice. -/
def repeated (N : ℕ) := (Ioc 1 N).filter fun n => n.maxPrimeFac ^ 2 ∣ n

private theorem mul_largest (hm : 1 < m) :
    (m*m.maxPrimeFac).maxPrimeFac = m.maxPrimeFac := by
  have hp := Nat.prime_maxPrimeFac_of_one_lt hm
  rw [Nat.maxPrimeFac_mul (by omega) hp.ne_zero,hp.maxPrimeFac_eq_self,max_self]

/-- The inverse map is division by the largest prime. -/
theorem cofactor_card (N : ℕ) :
    ((Ioc 1 N).filter fun m => m*m.maxPrimeFac ≤ N).card = (repeated N).card := by
  refine card_bij (fun m _ => m*m.maxPrimeFac) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    have hl := (mem_Ioc.mp hm).1
    rw [repeated,mem_filter,mul_largest hl,sq]
    exact ⟨mem_Ioc.mpr ⟨one_lt_mul'' hl (Nat.one_lt_maxPrimeFac_iff.mpr hl),hu⟩,
      mul_dvd_mul Nat.maxPrimeFac_dvd (dvd_refl _)⟩
  · intro a ha b hb he
    have h := congrArg Nat.maxPrimeFac he
    have hl := (mem_Ioc.mp (mem_filter.mp ha).1).1
    rw [mul_largest hl,mul_largest (mem_Ioc.mp (mem_filter.mp hb).1).1] at h
    rw [← h] at he
    exact Nat.eq_of_mul_eq_mul_right (Nat.prime_maxPrimeFac_of_one_lt hl).pos he
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hp := Nat.prime_maxPrimeFac_of_one_lt hl
    have he : n/n.maxPrimeFac*n.maxPrimeFac = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hb : n.maxPrimeFac ∣ n/n.maxPrimeFac := by
      rw [sq] at hd
      exact Nat.dvd_of_mul_dvd_mul_right hp.pos (hd.trans (dvd_of_eq he.symm))
    have hm := Nat.div_pos (Nat.maxPrimeFac_le (n := n)) hp.pos
    have he' : (n/n.maxPrimeFac).maxPrimeFac = n.maxPrimeFac := by
      refine le_antisymm ?_ (Nat.le_maxPrimeFac hm.ne' hp hb)
      exact (Nat.maxPrimeFac_le_iff (hp.one_lt.trans_le (Nat.le_of_dvd hm hb))).mpr
        fun q hq h => Nat.le_maxPrimeFac (by omega) hq (h.trans (Nat.div_dvd_of_dvd Nat.maxPrimeFac_dvd))
    refine ⟨n/n.maxPrimeFac,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hp.one_lt.trans_le (Nat.le_of_dvd hm hb),(Nat.div_le_self ..).trans hu⟩,?_⟩,?_⟩
    · rwa [he',he]
    rwa [he']

/-- We count 1 separately both before and after deleting a prime. -/
theorem unique_card {P : ℕ → Prop} {S : Finset ℕ} (h : UniqueAbove P 0)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ P n) :
    S.card ≤ (repeated N).card + 2 := by
  let T := (Ioc 1 N).filter fun m => m*m.maxPrimeFac ≤ N
  have hc : (S.erase 1).card ≤ (insert 1 T).card := by
    have data (n : ℕ) (hn : n ∈ S.erase 1) :
        n.maxPrimeFac.Prime ∧ 0 < n/n.maxPrimeFac ∧ P (n/n.maxPrimeFac*n.maxPrimeFac) := by
      obtain ⟨hne,hn⟩ := mem_erase.mp hn
      obtain ⟨hl,_,hv⟩ := hS _ hn
      have hp := Nat.prime_maxPrimeFac_of_one_lt (n := n) (by omega)
      exact ⟨hp,Nat.div_pos Nat.maxPrimeFac_le hp.pos,by rwa [Nat.div_mul_cancel Nat.maxPrimeFac_dvd]⟩
    refine card_le_card_of_injOn (fun n => n/n.maxPrimeFac) ?_ ?_
    · intro n hn
      obtain ⟨hp,hl,_⟩ := data n hn
      have hu := (hS _ (mem_erase.mp hn).2).2.1
      by_cases he : n/n.maxPrimeFac = 1
      · exact mem_insert.mpr (.inl he)
      have hle := (Nat.maxPrimeFac_le_iff (n := n/n.maxPrimeFac) (m := n.maxPrimeFac)
        (by omega)).mpr fun q hq hd =>
          Nat.le_maxPrimeFac (hS n (mem_erase.mp hn).2).1.ne'
            hq (hd.trans (Nat.div_dvd_of_dvd Nat.maxPrimeFac_dvd))
      refine mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨show 1 < n/n.maxPrimeFac by omega,(Nat.div_le_self ..).trans hu⟩,(Nat.mul_le_mul_left _ hle).trans ?_⟩)
      rwa [Nat.div_mul_cancel Nat.maxPrimeFac_dvd]
    intro n hn m hm he
    obtain ⟨hp,hl,hp'⟩ := data n hn
    obtain ⟨hq,_,hq'⟩ := data m hm
    change n/n.maxPrimeFac = m/m.maxPrimeFac at he
    rw [← he] at hq'
    have heq := h _ _ _ hl hp hq (by positivity) (by positivity) hp' hq'
    calc
      n = n/n.maxPrimeFac*n.maxPrimeFac := (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
      _ = m/m.maxPrimeFac*m.maxPrimeFac := congrArg₂ (· * ·) he heq
      _ = m := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have h₁ := hc.trans (card_insert_le ..)
  rw [← cofactor_card]
  change S.card ≤ T.card + 2
  have h₃ : S.card ≤ (S.erase 1).card + 1 :=
    (card_le_card (show S ⊆ insert 1 (S.erase 1) by simp)).trans (card_insert_le ..)
  omega

theorem repeated_card_le (N : ℕ) :
    (repeated N).card ≤ ∑ p ∈ primesBelow N, (smooth (p+1) (N/p^2)).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun n => ⟨n.maxPrimeFac,n/n.maxPrimeFac^2⟩) ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hp := Nat.prime_maxPrimeFac_of_one_lt hl
    have hl' := Nat.le_of_dvd (by omega : 0 < n) hd
    have hlt : n.maxPrimeFac < N := by nlinarith [hp.two_le]
    refine mem_sigma.mpr ⟨mem_primesBelow.mpr ⟨hlt,hp⟩,mem_smooth.mpr
      ⟨Nat.div_pos hl' (pow_pos hp.pos _),Nat.div_le_div_right hu,fun q hq h => ?_⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_maxPrimeFac (by omega) hq (h.trans (Nat.div_dvd_of_dvd hd)))
  intro n hn m hm he
  have hp : n.maxPrimeFac = m.maxPrimeFac := congrArg Sigma.fst he
  have hv : n/n.maxPrimeFac^2 = m/m.maxPrimeFac^2 := congrArg (fun x => x.2) he
  exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
    ((congrArg₂ (· * ·) hv (congrArg (· ^ 2) hp)).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))

end NumberTheory.Rankin
