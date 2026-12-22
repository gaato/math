module

public import NumberTheory.Distribution.PrimeArcs.Concentration
public import NumberTheory.Distribution.Consecutive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two capped valuations over a full period

The affine forms n and d n + 1 cannot both vanish at the same prime.
For primes coprime to d they each give the geometric divisibility law
up to the cap.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset Filter Real Topology
variable {p q N P Q Y n : ℕ} {s t : Finset ℕ} {x y δ C : ℝ}

variable {d j i : ℕ}

/-- Truncate the valuation at N, including the residue zero. -/
def cap (N p n : ℕ) := Nat.findGreatest (fun j => p^j ∣ n) N

theorem cap_le (N p n : ℕ) : cap N p n ≤ N := Nat.findGreatest_le _

theorem cap_dvd (N p n : ℕ) : p^cap N p n ∣ n :=
  Nat.findGreatest_spec (P := fun j => p^j ∣ n) (m := 0) (Nat.zero_le N) (by simp)

theorem le_cap (hj : j ≤ N) : j ≤ cap N p n ↔ p^j ∣ n :=
  ⟨fun h => dvd_trans (Nat.pow_dvd_pow _ h) (cap_dvd ..),Nat.le_findGreatest (P := fun j => p^j ∣ n) hj⟩

theorem cap_pos (hn : 0 < N) : 0 < cap N p n ↔ p ∣ n := by
  change 1 ≤ cap N p n ↔ p ∣ n
  simpa using (le_cap (p := p) (n := n) (j := 1) hn)

theorem cap_eq (hp : p.Prime) (hn : 0 < n) :
    cap N p n = min (n.factorization p) N := by
  apply le_antisymm (le_min ((hp.pow_dvd_iff_le_factorization hn.ne').mp (cap_dvd ..))
    (cap_le ..))
  exact (le_cap (min_le_right _ _)).mpr
    ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (min_le_left _ _))

theorem cap_mod (h : i ≡ j [MOD p^N]) : cap N p i = cap N p j := by
  apply le_antisymm
  · exact (le_cap (cap_le ..)).mpr ((h.dvd_iff
      (Nat.pow_dvd_pow _ (cap_le ..))).mp (cap_dvd ..))
  exact (le_cap (cap_le ..)).mpr ((h.dvd_iff
    (Nat.pow_dvd_pow _ (cap_le ..))).mpr (cap_dvd ..))

def displacement (d N p n : ℕ) :=
  2*((cap N p n:ℝ) - cap N p (d*n+1))/p

theorem displacement_mod (d : ℕ) (h : i ≡ j [MOD p^N]) :
    displacement d N p i = displacement d N p j := by
  rw [displacement,displacement,cap_mod h,cap_mod ((h.mul_left d).add_right 1)]

theorem disjoint (hp : p.Prime) (d n : ℕ) : ¬(p ∣ n ∧ p ∣ d*n+1) := by
  rintro ⟨h,h'⟩
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h d)).mpr h')

theorem one_zero (hp : p.Prime) (hn : 0 < N) (d n : ℕ) :
    cap N p n = 0 ∨ cap N p (d*n+1) = 0 := by
  by_contra! h
  exact disjoint hp d n ⟨(cap_pos hn).mp (Nat.pos_of_ne_zero h.1),
    (cap_pos hn).mp (Nat.pos_of_ne_zero h.2)⟩

theorem zero_iff (hp : p.Prime) (hn : 0 < N) (d n : ℕ) :
    displacement d N p n = 0 ↔ ¬p ∣ n ∧ ¬p ∣ d*n+1 := by
  have hp' := hp.pos
  rw [←cap_pos hn,←cap_pos hn,displacement,div_eq_zero_iff,
    or_iff_left (by positivity : (p:ℝ) ≠ 0),mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    sub_eq_zero,Nat.cast_inj]
  rcases one_zero hp hn d n with h|h <;> omega

theorem avg_dvd (hp : 0 < p) (hd : p.Coprime d) (hb : p ∣ P) (hP : 0 < P) (b : ℕ) :
    avg P (fun n => bit (p ∣ d*n+b)) = 1/(p:ℝ) := by
  have ht (n : ℕ) : bit (p ∣ d*(n+P)+b) = bit (p ∣ d*n+b) := by
    rw [mul_add,add_right_comm,← Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hb d)]
  have hh (r : ℕ) :
      (∑ i ∈ range p, bit (p ∣ d*(r+1*i)+b)) = 1 * (1:ℝ) := by
    simp_rw [one_mul,mul_add,Nat.add_right_comm _ _ b]
    exact sum_divisible_step hp hd (d*r+b)
  rw [avg,sum_step (f := fun n => bit (p ∣ d*n+b)) (g := fun _ => 1)
    (d := 1) hp ht hh,sum_const,card_range,nsmul_eq_mul,mul_one,
    mul_div_cancel_right₀ _ (by positivity)]

theorem avg_level (hp : 0 < p) (hd : p.Coprime d) (hj : j ≤ N) (b : ℕ) :
    avg (p^N) (fun n => bit (j ≤ cap N p (d*n+b))) = 1/(p:ℝ)^j := by
  simp only [le_cap hj]
  simpa only [Nat.cast_pow] using
    avg_dvd (pow_pos hp j) (hd.pow_left j) (Nat.pow_dvd_pow p hj) (pow_pos hp N) b

theorem avg_exact (hp : 0 < p) (hd : p.Coprime d) (hj : j ≤ N) (b : ℕ) :
    avg (p^N) (fun n => bit (cap N p (d*n+b) = j)) ≤ 1/(p:ℝ)^j := by
  rw [←avg_level hp hd hj b]
  refine avg_mono fun n => ?_
  by_cases he : cap N p (d*n+b) = j
  · simp [he]
  simp only [bit_no he]
  exact bit_nonneg _

theorem avg_zero (hp : p.Prime) (hd : p.Coprime d) (hn : 0 < N) :
    avg (p^N) (fun n => bit (displacement d N p n = 0)) = 1-2/(p:ℝ) := by
  have he (n : ℕ) :
      bit (displacement d N p n = 0) + (bit (p ∣ 1*n+0) + bit (p ∣ d*n+1)) = 1 := by
    rw [zero_iff hp hn,one_mul,add_zero]
    have := disjoint hp d n
    by_cases h : p ∣ n
    · simp [h,show ¬p ∣ d*n+1 from fun h' => this ⟨h,h'⟩]
    by_cases h' : p ∣ d*n+1 <;> simp [h,h']
  have hu := pow_pos hp.pos N
  have hb := dvd_pow_self p hn.ne'
  have h : avg (p^N) (fun n => bit (displacement d N p n = 0) +
      (bit (p ∣ 1*n+0) + bit (p ∣ d*n+1))) = 1 := by
    simp only [he,avg_const hu]
  rw [avg_add,avg_add,avg_dvd hp.pos (Nat.coprime_one_right p) hb hu,avg_dvd hp.pos hd hb hu] at h
  rw [show 2/(p:ℝ) = 1/p+1/p by ring]
  linarith only [h]

end NumberTheory.Distribution.PrimeArcs
