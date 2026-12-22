module

public import ArithmeticDerivative.Concentration.Windows.PhaseLimits
public import ArithmeticDerivative.Concentration.Windows.Tables
public import NumberTheory.Distribution.DyadicGaps.Averaging
public import NumberTheory.Distribution.DyadicGaps.Subgrid
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gap laws at a fixed phase and stable odd residues

For instance one may take X = floor(t B^k) with k = n! + b.
The law in units of 2^k converges in total variation. In units of
X^θ we have a weak limit supported on a scaled dyadic grid.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Filter Topology Real Finset NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps NumberTheory.Distribution.Moving

namespace Phase

theorem stable_of_settles {k : ℕ → ℕ} (h : Settles k) : StablePowers k := by
  intro b hb ho
  obtain ⟨r,hr⟩ := h b.totient (Nat.totient_pos.mpr hb)
  refine ⟨2^(r%b.totient),hr.mono fun n hn => ?_⟩
  have he : k n = r%b.totient + b.totient*(k n/b.totient) := by
    rw [← show k n%b.totient = r%b.totient from hn, Nat.mod_add_div]
  rw [he,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using
    ((Nat.ModEq.pow_totient ho.symm).pow (k n/b.totient)).mul_left (2^(r%b.totient))

theorem factorial_residues (b : ℕ) {q : ℕ} (hq : 0 < q) (ho : q.Coprime 2) :
    ∀ᶠ n : ℕ in atTop, 2^(n.factorial+b) ≡ 2^b [MOD q] := by
  filter_upwards [eventually_ge_atTop q.totient] with n hn
  obtain ⟨l,hl⟩ := Nat.dvd_factorial (Nat.totient_pos.mpr hq) hn
  rw [pow_add,hl,pow_mul]
  simpa only [one_pow,one_mul] using ((Nat.ModEq.pow_totient ho.symm).pow l).mul_right (2^b)

theorem factorial_stable (b : ℕ) : StablePowers (fun n => n.factorial+b) :=
  fun _ hq ho => ⟨2^b,factorial_residues b hq ho⟩

theorem factorial_top (b : ℕ) : Tendsto (fun n : ℕ => n.factorial+b) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.self_le_factorial n).trans (Nat.le_add_right ..)) tendsto_id

end Phase

namespace Windows
open Phase

variable {m : ℕ} {a t : ℝ} {X k : ℕ → ℕ}

theorem grid_patterns (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hres : StablePowers k) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) (j : ℕ) :
    Multiplier (fun n => scale m a (k n))
      (fun n u => 2^(k n)*(u+j) ∈ block m K a (X n)) := by
  have hs := (scale_top m ha).comp hk
  have hp (n : ℕ) := scale_pos m a (k n)
  have hlo := shifted_cutoff hs hp (M := fun n => X n / 2^(k n)) (grid_length ha hk ht h) j
  have hhi := shifted_cutoff hs hp (M := fun n => 2*X n / 2^(k n))
    (grid_length ha hk (by positivity : 0 < 2*t) (X := fun n => 2*X n) (twice_phase h)) j
  have hv := (grid_approximation hm K ha hk hres).shift hs hp j
  apply ((hlo.not.and hhi).and hv).congr
  intro n u
  have hq : 0 < 2^(k n) := by positivity
  simp only [Nat.le_div_iff_mul_le hq,not_le,mul_comm (u+j),mem_block,success]

theorem grid_link_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hres : StablePowers k) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) {l : ℕ} (hl : 0 < l) :
    ∃ c : ℝ, Tendsto (fun n => (links (block m K a (X n)) (2^(k n)) l).card /
      ((starts (block m K a (X n))).card:ℝ)) atTop (𝓝 c) := by
  have hw := multiplier_word (F := fun n u => 2^(k n)*u ∈ block m K a (X n))
    (grid_patterns hm K ha hk hres ht h) l
  obtain ⟨y,hy⟩ := hw.count ((scale_top m ha).comp hk) (M := fun n => 2*X n / 2^(k n))
    (grid_length ha hk (by positivity : 0 < 2*t) (X := fun n => 2*X n) (twice_phase h))
  obtain ⟨z,hz,hd⟩ := start_phase hm K ha hk ht h
  refine ⟨y/z,(hy.div hd hz.ne').congr fun n => ?_⟩
  have he : block m K a (X n) ⊆ Ioc 0 (2*X n) := fun i hi =>
    mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_block.mp hi).1.1,(mem_block.mp hi).1.2⟩
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (scale_pos ..).ne',link_count he (by positivity) hl]

/-- A sufficient criterion for an individual limiting law. The real
phase and each odd residue of the grid step must converge. -/
theorem gap_law (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hres : StablePowers k) (ht : 0 < t)
    (h : Tendsto (fun n => (X n:ℝ)/size m a (k n)) atTop (𝓝 t)) :
    ∃ p, AtomicLimit (block m K a) (topRate/a) X k ((t * unitScale m) ^ (topRate/a))⁻¹ p := by
  have hu := unit_pos m
  apply (concentrated hm K ha).of_links ((div_lt_one (topRate_pos.trans ha)).mpr ha)
    (phase_top ha hk ht h) hk (by positivity) (phase_ratio ha ht h)
  intro j l hl
  have hb := base_pos a
  have hj : Tendsto (fun n => (X n:ℝ)/size m a (k n-j)) atTop (𝓝 (t*base a^j)) := by
    refine (h.mul_const (base a^j)).congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop j)] with n hn
    have he := size_add m a (k n-j) j
    rw [Nat.sub_add_cancel hn] at he
    rw [he,← div_div,div_mul_cancel₀ _ (pow_pos hb j).ne']
  exact grid_link_limit hm K ha ((tendsto_sub_atTop_nat j).comp hk) (hres.sub hk j)
    (mul_pos ht (pow_pos hb j)) hj hl

theorem floor_phase (m : ℕ) (ha : topRate < a) (hk : Tendsto k atTop atTop) (ht : 0 < t) :
    Tendsto (fun n => (⌊t * base a ^ k n⌋₊:ℝ) / size m a (k n)) atTop (𝓝 (t/unitScale m)) := by
  have hu := unit_pos m
  refine ((tendsto_nat_floor_mul_div_atTop (div_pos ht hu).le).comp
    ((size_top m ha).comp hk)).congr fun n => ?_
  simp only [Function.comp_apply,size_eq,← mul_assoc,div_mul_cancel₀ _ hu.ne']

/-- Geometric windows require no modulus correction in their definition.
It enters the weights of the limiting distribution. -/
theorem geometric_gap_law (hm : 0 < m) (K : ℕ) (ha : topRate < a)
    (hk : Tendsto k atTop atTop) (hres : StablePowers k) (ht : 0 < t) :
    ∃ p, AtomicLimit (block m K a) (topRate/a) (fun n => ⌊t * base a ^ k n⌋₊)
      k (t ^ (topRate/a))⁻¹ p := by
  have hu := unit_pos m
  simpa only [div_mul_cancel₀ _ hu.ne'] using
    gap_law hm K ha hk hres (div_pos ht hu) (floor_phase m ha hk ht)

/-- A concrete convergent sequence for every geometric phase and every
fixed offset of the factorial exponents. -/
theorem factorial_gap_law (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) (b : ℕ) :
    ∃ p, AtomicLimit (block m K a) (topRate/a)
      (fun n => ⌊t * base a ^ (n.factorial+b)⌋₊)
      (fun n => n.factorial+b) (t ^ (topRate/a))⁻¹ p :=
  geometric_gap_law hm K ha (factorial_top b) (factorial_stable b) ht

/-- Equal weight for each geometric window gives a discrete limiting
law. A window with many gaps has the same weight as one with few gaps. -/
theorem geometric_mean_law (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    ∃ p, MeanLimit (block m K a) (topRate/a)
      (fun k : ℕ => ⌊t * base a ^ k⌋₊) id (t ^ (topRate/a))⁻¹ p := by
  have hu := unit_pos m
  have h := floor_phase m ha (k := id) tendsto_id ht
  have hx := phase_top ha (k := id) tendsto_id (div_pos ht hu) h
  have hr := phase_ratio ha (div_pos ht hu) h
  rw [div_mul_cancel₀ _ hu.ne'] at hr
  apply (concentrated hm K ha).mean_limit ((div_lt_one (topRate_pos.trans ha)).mpr ha)
    hx tendsto_id (by positivity) hr
  intro d x hx' hx''
  obtain ⟨p,hp⟩ := geometric_gap_law hm K ha hx' (stable_of_settles hx'') ht
  exact ⟨p d,hp.pointwise d⟩

end Windows
end ArithmeticDerivative.Collision.Ordinary
