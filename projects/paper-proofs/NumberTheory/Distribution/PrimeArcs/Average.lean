module

public import NumberTheory.Distribution.PrimeArcs.Cover
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging functions with pairwise coprime periods
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

def avg (P : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range P, f i) / P

theorem avg_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) :
    avg P f ≤ avg P g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const (hp : 0 < P) (x : ℝ) : avg P (fun _ => x) = x := by
  rw [avg,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_mul (P : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    avg P (fun i => f i * x) = avg P f * x := by
  rw [avg,avg,← sum_mul,div_mul_eq_mul_div]

theorem mul_avg (P : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    avg P (fun i => x * f i) = x * avg P f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_add (P : ℕ) (f g : ℕ → ℝ) :
    avg P (fun i => f i + g i) = avg P f + avg P g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sum {ι : Type} (P : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    avg P (fun n => ∑ p ∈ s, f p n) = ∑ p ∈ s, avg P (f p) := by
  simp only [avg]
  rw [sum_comm,sum_div]

theorem avg_crt (hp : 0 < P) (hq : 0 < Q) (hc : P.Coprime Q) (f : ℕ → ℕ → ℝ)
    (hf : ∀ n i j, n ≡ i [MOD P] → n ≡ j [MOD Q] → f n n = f i j) :
    avg (P*Q) (fun n => f n n) = avg P (fun i => avg Q (f i)) := by
  let g := fun n => (n % P,n % Q)
  have hi : Set.InjOn g ↑(range (P*Q)) := by
    intro a ha b hb he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩).eq_of_lt_of_lt
        (mem_range.mp ha) (mem_range.mp hb)
  have hs : (range (P*Q)).image g = range P ×ˢ range Q := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨n,_,rfl⟩ := mem_image.mp hr
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ hq)⟩
    simp only [card_product,card_image_iff.mpr hi,card_range,le_refl]
  have he : (∑ n ∈ range (P*Q), f n n) = ∑ i ∈ range P, ∑ j ∈ range Q, f i j := by
    rw [←sum_product' _ _ f,←hs,sum_image hi]
    exact sum_congr rfl fun n _ => hf _ _ _ (Nat.mod_modEq ..).symm (Nat.mod_modEq ..).symm
  simp only [avg,he,← sum_div,Nat.cast_mul]
  ring

def period (N : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p ^ N

def Periodic (N : ℕ) (v : ℕ → ℕ → ℝ) (s : Finset ℕ) :=
  ∀ p ∈ s, ∀ {i j : ℕ}, i ≡ j [MOD p^N] → v p i = v p j

theorem Periodic.mono {v : ℕ → ℕ → ℝ} (h : Periodic N v s) (ht : t ⊆ s) :
    Periodic N v t := fun p hp => h p (ht hp)

theorem Periodic.eq {v : ℕ → ℕ → ℝ} {i j : ℕ} (h : Periodic N v s)
    (he : i ≡ j [MOD period N s]) (hp : p ∈ s) : v p i = v p j :=
  h p hp (he.of_dvd (dvd_prod_of_mem (fun p => p^N) hp))

theorem period_pos (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : 0 < period N s :=
  prod_pos fun _ h => pow_pos (hs _ h).pos _

theorem coprime (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (hp : p.Prime) (hn : p ∉ s) :
    (p^N).Coprime (period N s) :=
  Nat.Coprime.prod_right fun q hq =>
    ((Nat.coprime_primes hp (hs q hq)).mpr (by rintro rfl; contradiction)).pow _ _

def tilt (w : ℕ → ℕ → ℝ) (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, w p n
def shift (v : ℕ → ℕ → ℝ) (s : Finset ℕ) (n : ℕ) := ∑ p ∈ s, v p n

theorem periodic_tilt {w : ℕ → ℕ → ℝ} (hw : Periodic N w s)
    {i j} (he : i ≡ j [MOD period N s]) : tilt w s i = tilt w s j :=
  prod_congr rfl fun _ hp => hw.eq he hp

theorem periodic_shift {v : ℕ → ℕ → ℝ} (hv : Periodic N v s)
    {i j} (he : i ≡ j [MOD period N s]) : shift v s i = shift v s j :=
  sum_congr rfl fun _ hp => hv.eq he hp

theorem avg_product {w : ℕ → ℕ → ℝ} (hs : ∀ p ∈ s, Nat.Prime p) (hw : Periodic N w s) :
    avg (period N s) (tilt w s) = ∏ p ∈ s, avg (p^N) (w p) := by
  induction s using Finset.induction_on with
  | empty => simp [period,avg,tilt]
  | @insert p s hp ih =>
    have ht : s ⊆ insert p s := subset_insert _ _
    have hu : ∀ q ∈ s, Nat.Prime q := fun _ hq => hs _ (ht hq)
    have h := hs _ (mem_insert_self p s)
    have he := avg_crt (pow_pos h.pos N) (period_pos N hu) (coprime N hu h hp)
      (fun i j => w p i * tilt w s j)
      (fun _ _ _ hi hj => congrArg₂ (· * ·) (hw p (mem_insert_self ..) hi)
        (periodic_tilt (hw.mono ht) hj))
    simp_rw [mul_avg,avg_mul,ih hu (hw.mono ht)] at he
    change avg _ (fun n => tilt w (insert p s) n) = _
    simpa only [period,tilt,prod_insert hp] using he

end NumberTheory.Distribution.PrimeArcs
