module

public import NumberTheory.Distribution.DyadicPatterns.Strength
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The progression that enforces the coarse tests

Each grid position is assigned one prime. The product of the resulting
moduli is bounded independently of the multiplier and the refinement.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicPatterns
open Finset Real Filter Topology PrimeArcs


variable {l J H k B i q : ℕ}

private theorem solve {d m : ℕ} (hm : 0 < m) (hd : m.Coprime d) (b : ℕ) :
    ∃ x, m ∣ d*x+b := by
  by_contra! h
  have hr := avg_dvd hm hd (dvd_refl m) hm b
  simp only [fun i => bit_no (h i),avg_const hm] at hr
  exact (by positivity : (0:ℝ) < 1/m).ne hr

namespace Selection

variable (S : Selection l (2^k) J H B) (a : ℕ → Bool)

def units (q i : ℕ) := strength (l*2^J) q i S.f (a i)
def exponent (q i : ℕ) := S.p i * S.units a q i
def baseMod (q : ℕ) := ∏ i ∈ grid l J, S.p i ^ S.exponent a q i
def step (q : ℕ) := 2^(l+2) * S.baseMod a q
def assigned (q p : ℕ) :=
  ∑ i ∈ grid l J, if S.p i = p then S.exponent a q i else 0

def Forced (q x : ℕ) : Prop :=
  x ≡ 1 [MOD 2^(l+2)] ∧ ∀ i ∈ grid l J,
    S.p i ^ S.exponent a q i ∣ argument (2^k) J x i (a i)

theorem step_pos (q : ℕ) : 0 < S.step a q := Nat.mul_pos (by positivity)
  (prod_pos fun i hi => pow_pos (S.prime i hi).pos _)

theorem step_le (hq : 0 < q) (hB : 0 < B) :
    S.step a q ≤ 2^(l+2)*(B^(B*peak l J q))^(l*2^J+1) := by
  apply Nat.mul_le_mul_left
  have he : (grid l J).card = l*2^J+1 := card_range _
  rw [← he,← prod_const]
  apply prod_le_prod₀ (by intros; omega)
  intro i hi
  exact (Nat.pow_le_pow_left (S.bound i hi) _).trans
    (Nat.pow_le_pow_right hB (Nat.mul_le_mul (S.bound i hi) (strength_le hi _ _ hq)))

theorem assigned_eq (hi : i ∈ grid l J) (q : ℕ) :
    S.assigned a q (S.p i) = S.exponent a q i := by
  rw [assigned,sum_eq_single_of_mem i hi (fun j hj hn =>
    ite_eq_right (fun he => hn (S.inj hj hi he))),ite_eq_left rfl]

theorem exact_step (q d : ℕ) {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    Exact (2^k*(2^d*S.step a q)) p (S.assigned a q p) := by
  have hc := odd_unit hp ho
  by_cases hm : ∃ i ∈ grid l J, S.p i = p
  · obtain ⟨i,hi,rfl⟩ := hm
    rw [S.assigned_eq a hi]
    let V := ∏ j ∈ (grid l J).erase i, S.p j ^ S.exponent a q j
    have hv : (S.p i).Coprime V := by
      apply Nat.Coprime.prod_right
      intro j hj
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      exact ((Nat.coprime_primes hp (S.prime j hj)).mpr
        (fun he => hn (S.inj hj hi he.symm))).pow_right _
    refine ⟨2^k*(2^d*(2^(l+2)*V)),?_,(hc.pow_right _).mul_right
      ((hc.pow_right _).mul_right ((hc.pow_right _).mul_right hv))⟩
    unfold step baseMod V
    rw [← mul_prod_erase _ _ hi]
    ring
  have h : S.assigned a q p = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (fun he => hm ⟨i,hi,he⟩)
  rw [h,Exact,pow_zero]
  refine ⟨_,(one_mul _).symm,(hc.pow_right _).mul_right
    ((hc.pow_right _).mul_right ((hc.pow_right _).mul_right ?_))⟩
  apply Nat.Coprime.prod_right
  intro j hj
  exact ((Nat.coprime_primes hp (S.prime j hj)).mpr (fun he => hm ⟨j,hj,he.symm⟩)).pow_right _

theorem prescribe (q : ℕ) :
    ∃ r : ℕ, ∀ z : ℕ, S.Forced a q (S.step a q*z+r) := by
  let m (i : ℕ) := S.p i ^ S.exponent a q i
  have hm (i) (hi : i ∈ grid l J) : 0 < m i := pow_pos (S.prime i hi).pos _
  have hc (i) (hi : i ∈ grid l J) : (m i).Coprime 2 :=
    (odd_unit (S.prime i hi) (S.odd i hi)).pow_left _
  have h (i : ℕ) : ∃ r, i ∈ grid l J → m i ∣ argument (2^k) J r i (a i) := by
    by_cases hi : i ∈ grid l J
    · have hd := ((hc i hi).pow_right k).mul_right ((hc i hi).pow_right J)
      obtain ⟨r,hr⟩ := solve (hm i hi) hd (2^k*i + if a i then 0 else 2^J)
      exact ⟨r,fun _ => by simpa only [argument,mul_add,mul_assoc,add_assoc] using hr⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose y hy using h
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset y m (grid l J) (fun i hi => (hm i hi).ne')
    (fun i hi j hj hn => (((Nat.coprime_primes (S.prime i hi) (S.prime j hj)).mpr
      (fun he => hn (S.inj hi hj he))).pow_left _).pow_right _)
  have h₂ : (S.baseMod a q).Coprime 2 :=
    (Nat.Coprime.prod_right (fun i hi => (hc i hi).symm)).symm
  obtain ⟨r,hr,hu'⟩ := Nat.chineseRemainder (h₂.symm.pow_left (l+2)) 1 u
  refine ⟨r,fun z => ?_⟩
  have he : S.step a q*z+r ≡ r [MOD S.step a q] := by simp [Nat.ModEq]
  refine ⟨(he.of_dvd (dvd_mul_right ..)).trans hr,fun i hi => ?_⟩
  have hi' : m i ∣ S.baseMod a q := dvd_prod_of_mem m hi
  have ht := ((he.of_dvd (hi'.trans (dvd_mul_left _ _))).trans
    (hu'.of_dvd hi')).trans (hu i hi)
  have ht' := (((ht.mul_left (2^J)).add_right i).mul_left (2^k)).add_right
    (if a i then 0 else 2^J)
  exact (ht'.dvd_iff (dvd_refl _)).mpr (hy i hi)

end Selection

end NumberTheory.Distribution.DyadicPatterns
