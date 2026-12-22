module

public import NumberTheory.Distribution.PrimeArcs.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deleting one or two active coordinates

The average after a deletion only needs a uniform bound over all
translated arcs. We keep this condition explicit for the induction.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

variable {v w : ℕ → ℕ → ℝ}

def group (N : ℕ) (v w : ℕ → ℕ → ℝ) (s : Finset ℕ) (δ x : ℝ) (f : ℕ → ℝ) :=
  avg (period N s) fun n => tilt w s n * bit (Hit δ x (shift v s n)) * f n

def mass (N : ℕ) (v w : ℕ → ℕ → ℝ) (s : Finset ℕ) (δ x : ℝ) :=
  group N v w s δ x (fun _ => 1)

def unitMass (N : ℕ) (w : ℕ → ℕ → ℝ) (p : ℕ) (f : ℕ → ℝ) :=
  avg (p^N) fun n => w p n * f n

/-- Local estimates after dividing by the mass of the zero choice. -/
structure Control (N : ℕ) (v w : ℕ → ℕ → ℝ) (s : Finset ℕ) (δ : ℝ) : Prop where
  prime : ∀ p ∈ s, Nat.Prime p
  size : ∀ p ∈ s, 9 ≤ p ∧ δ ≤ 1/(2*(p:ℝ))
  pv : Periodic N v s
  pw : Periodic N w s
  pos : ∀ p ∈ s, ∀ n, 0 ≤ w p n
  empty : ∀ p ∈ s, unitMass N w p (fun n => bit (v p n = 0)) ≤ 1
  first : ∀ p ∈ s, unitMass N w p (fun n => active (v p n)) ≤ 32/(p:ℝ)
  second : ∀ p ∈ s, unitMass N w p (fun n => repeated p (v p n)) ≤ 32/(p:ℝ)^2

namespace Control

variable (h : Control N v w s δ)
include h

theorem mono (ht : t ⊆ s) : Control N v w t δ where
  prime p hp := h.prime p (ht hp)
  size p hp := h.size p (ht hp)
  pv := h.pv.mono ht
  pw := h.pw.mono ht
  pos p hp := h.pos p (ht hp)
  empty p hp := h.empty p (ht hp)
  first p hp := h.first p (ht hp)
  second p hp := h.second p (ht hp)

theorem tilt_nonneg (n : ℕ) : 0 ≤ tilt w s n :=
  prod_nonneg fun _ hp => h.pos _ hp n

theorem none :
    group N v w s δ x (fun n => bit (∀ p ∈ s, v p n = 0)) ≤ 1 := by
  let f := fun p n => w p n * bit (v p n = 0)
  have hf : Periodic N f s := by
    intro p hp i j he
    simp only [f,h.pv p hp he,h.pw p hp he]
  have ht : (∏ p ∈ s, avg (p^N) (f p)) ≤ 1 :=
    prod_le_one₀ (fun p hp => div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (h.pos p hp i) (bit_nonneg _)) (by positivity)) (fun _ hp => h.empty _ hp)
  rw [← avg_product h.prime hf] at ht
  refine le_trans (avg_mono fun i => ?_) ht
  dsimp only
  have hl : 0 ≤ tilt f s i :=
    prod_nonneg fun _ hp => mul_nonneg (h.pos _ hp i) (bit_nonneg _)
  by_cases hz : ∀ p ∈ s, v p i = 0
  · have he : tilt f s i = tilt w s i :=
      prod_congr rfl fun p hp => by simp only [f,bit_yes (hz p hp),mul_one]
    rw [bit_yes hz,mul_one,he]
    exact mul_le_of_le_one_right (h.tilt_nonneg _) (bit_le _)
  rw [bit_no hz,mul_zero]
  exact hl

theorem delete (hp : p ∈ s) {f g : ℕ → ℝ}
    (hf : ∀ {i j : ℕ}, i ≡ j [MOD p^N] → f i = f j)
    (hg : ∀ {i j : ℕ}, i ≡ j [MOD period N (s.erase p)] → g i = g j)
    (hp' : ∀ n, 0 ≤ f n)
    (hb : ∀ y, group N v w (s.erase p) δ y g ≤ C) :
    group N v w s δ x (fun n => f n * g n) ≤ unitMass N w p f * C := by
  let t := s.erase p
  have ht : t ⊆ s := erase_subset _ _
  have hu := h.mono ht
  let F := fun i j => w p i * f i *
    (tilt w t j * bit (Hit δ (x - v p i) (shift v t j)) * g j)
  have he := avg_crt (pow_pos (h.prime p hp).pos N) (period_pos N hu.prime)
    (coprime N hu.prime (h.prime p hp) (notMem_erase _ _)) F (by
      intro n i j hi hj
      simp only [F,h.pw p hp hi,hf hi,periodic_tilt hu.pw hj,h.pv p hp hi,
        periodic_shift hu.pv hj,hg hj])
  have ha : group N v w s δ x (fun n => f n * g n) =
      avg (p^N*period N t) (fun n => F n n) := by
    have hd : period N s = p^N*period N t := (mul_prod_erase _ (fun p => p^N) hp).symm
    rw [group,hd]
    refine congrArg (avg _) (funext fun n => ?_)
    have hv : shift v s n = v p n + shift v t n := (add_sum_erase _ (fun p => v p n) hp).symm
    have hw : tilt w s n = w p n * tilt w t n := (mul_prod_erase _ (fun p => w p n) hp).symm
    have hb : Hit δ x (shift v s n) = Hit δ (x-v p n) (shift v t n) := by
      rw [hv,Hit,Hit]
      simp_rw [← sub_sub,sub_right_comm x _ (v p n)]
    rw [hw,hb]
    unfold F
    ring
  rw [ha,he,unitMass,←avg_mul]
  refine avg_mono fun i => ?_
  unfold F
  rw [mul_avg]
  exact mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (h.pos p hp _) (hp' _))

theorem single (hp : p ∈ s) (f : ℝ → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hb : ∀ y, mass N v w (s.erase p) δ y ≤ C) :
    group N v w s δ x (fun i => f (v p i)) ≤
      unitMass N w p (fun i => f (v p i)) * C := by
  simpa only [mul_one] using (h.delete (x := x) hp
    (f := fun i => f (v p i)) (g := fun _ => 1) (fun hi => congrArg f (h.pv _ hp hi))
    (fun _ => rfl) (fun _ => hf _) hb)

theorem double (hp : p ∈ s) (hq : q ∈ s) (hne : p < q)
    (hb : ∀ t, t ⊂ s → ∀ y, mass N v w t δ y ≤ 2) :
    group N v w s δ x (fun n => active (v p n) * active (v q n)) ≤
      32/(p:ℝ)*(32/q*2) := by
  have he := mem_erase.mpr ⟨hne.ne',hq⟩
  have hu := h.mono (erase_subset p s)
  have hh : ∀ y, group N v w (s.erase p) δ y (fun n => active (v q n)) ≤ 32/(q:ℝ)*2 :=
    fun y => (hu.single he active active_nonneg (hb _ (Finset.ssubset_of_subset_of_ssubset
      (erase_subset _ _) (erase_ssubset hp))) (x := y)).trans
      (mul_le_mul_of_nonneg_right (h.first q hq) (by norm_num))
  refine le_trans (h.delete hp ?_ ?_ (fun _ => active_nonneg _) hh)
    (mul_le_mul_of_nonneg_right (h.first p hp) (by positivity))
  · exact fun hi => congrArg active (h.pv _ hp hi)
  · exact fun hi => congrArg active (hu.pv.eq hi he)

end Control

end NumberTheory.Distribution.PrimeArcs
