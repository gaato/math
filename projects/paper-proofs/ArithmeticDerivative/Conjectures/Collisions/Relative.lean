module

public import ArithmeticDerivative.Conjectures.Collisions.Slopes
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Collisions with a large common value and prescribed gap divisor

A second elementary approach proves unboundedness of the drops by ruling
out monotonicity after adding a linear term. It also gives a general
criterion for realizing any sufficiently large drop.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ}

private def shifted (d : ℕ → ℤ) (C : ℤ) (n : ℕ) := d n + (n : ℤ) * C

private theorem shifted_mul_pow (h : LeibnizZ d) {u : ℕ} {a : ℤ}
    (hu : d u = u * a) (C : ℤ) (M k : ℕ) :
    shifted d C (M * u ^ k) =
      (u ^ k : ℕ) * shifted d C M + ↑(M * u ^ k) * (k * a) := by
  unfold shifted
  rw [h, h.pow hu k, Nat.cast_mul]
  ring

/-- If adding a linear term made d monotone, its integral slopes would be
ordered as well. The constant loss in rounding is absorbed by taking M large. -/
private theorem ordered_slopes (h : LeibnizZ d) {C : ℤ} (hm : Monotone (shifted d C))
    {u v : ℕ} {a b : ℤ} (hu : 0 < u) (huv : u < v) (hb : 0 ≤ b)
    (hdu : d u = u * a) (hdv : d v = v * b) : a ≤ b := by
  by_contra! hba
  have hpos (i : ℕ) : 0 ≤ shifted d C i := by
    simpa [shifted, h.zero] using hm (Nat.zero_le i)
  let M := b.toNat + 1
  have hM : 0 < M := by omega
  have hgap : (M : ℤ) * a ≥ ((M : ℤ) + 1) * b + 1 := by
    have he : (M : ℤ) = b + 1 := by omega
    rw [he]
    nlinarith [Int.mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega)
      (show 0 ≤ b + 1 by omega)]
  let k := (shifted d C (M * v)).toNat + 1
  have hk : shifted d C (M * v) < (k : ℤ) := by omega
  obtain ⟨j, t, hj, ht, hw, hlo, hhi⟩ := round_up hu huv M k hM
  have hn : 0 < (↑(u ^ k) : ℤ) := by positivity
  have hcmp := hm hlo.le
  rw [shifted_mul_pow h hdu, shifted_mul_pow h hdv] at hcmp
  have h₁ : (↑(v ^ j) : ℤ) * shifted d C t ≤ ↑(u ^ k) * shifted d C (M * v) :=
    mul_le_mul (by exact_mod_cast hw) (hm ht) (hpos t) hn.le
  have h₂ : (↑(t * v ^ j) : ℤ) * (j * b) ≤ ↑((M + 1) * u ^ k) * (k * b) :=
    mul_le_mul (by exact_mod_cast hhi)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb) (by positivity) (by positivity)
  have hn' : (0 : ℤ) ≤ ↑(u ^ k) * shifted d C M := mul_nonneg hn.le (hpos M)
  have hbound : (M : ℤ) * a * k ≤ shifted d C (M * v) + ((M : ℤ) + 1) * b * k := by
    apply le_of_mul_le_mul_left _ hn
    rw [Nat.cast_mul] at hcmp
    rw [Nat.cast_mul (M + 1), Nat.cast_add M 1, Nat.cast_one] at h₂
    linarith only [h₁, h₂, hcmp, hn']
  linarith only [hbound, hk, mul_le_mul_of_nonneg_right hgap (Int.natCast_nonneg k)]

private theorem nonnegative (h : LeibnizZ d) {C : ℤ} (hm : Monotone (shifted d C))
    {x : ℕ} (hx : 0 < x) : 0 ≤ d x := by
  by_contra! hneg
  let k := C.toNat + 1
  let u := x ^ x
  have hu : 0 < u := by unfold u; positivity
  have hk : C < (k : ℤ) := by omega
  have hn : 0 ≤ shifted d C (u ^ k) := by
    simpa [shifted, h.zero] using hm (Nat.zero_le (u ^ k))
  unfold shifted at hn
  rw [h.pow (show d u = u * d x from h.self_pow x) k, ← mul_add] at hn
  have hw := nonneg_of_mul_nonneg_right hn (show (0 : ℤ) < ↑(u ^ k) by positivity)
  linarith only [hw, hk, mul_le_mul_of_nonneg_left (show d x ≤ -1 by omega) (Int.natCast_nonneg k)]

/-- Every generalized derivative with a positive value has unbounded drops
on consecutive arguments. -/
theorem LeibnizZ.drops (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (hdp : 0 < d p)
    (B : ℤ) : ∃ n : ℕ, 0 < n ∧ B < d n - d (n + 1) := by
  by_contra! hsmall
  let C := max 0 B
  have hm : Monotone (shifted d C) := by
    apply monotone_nat_of_le_succ
    intro n
    unfold shifted
    rw [Nat.cast_succ, add_mul, one_mul]
    by_cases hzero : n = 0
    · subst n
      simp [h.zero, h.one, C]
    · linarith only [hsmall n (by omega), show B ≤ C from le_max_right _ _]
  obtain ⟨u, v, A, b, hu, huv, hgt, du, dv⟩ := h.reversal hp hdp
  have hb : 0 ≤ b := by
    have hv := nonnegative h hm (show 0 < v by omega)
    rw [dv] at hv
    exact nonneg_of_mul_nonneg_right hv (by exact_mod_cast (show 0 < v by omega) : (0 : ℤ) < v)
  exact hgt.not_ge ((ordered_slopes h hm (by omega) huv hb du dv).trans (le_max_right _ _))

/-- If a positive value exists, arbitrarily large drops can start at
a strictly positive value, even when d has both signs. -/
theorem LeibnizZ.positive_drops (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (hdp : 0 < d p)
    (B : ℤ) : ∃ n : ℕ, 0 < n ∧ 0 < d n ∧ B < d n - d (n + 1) := by
  by_cases hs : ∀ x, 0 ≤ d x
  · obtain ⟨n, hn, hd⟩ := h.drops hp hdp (max B 0)
    exact ⟨n, hn, by have := hs (n+1); omega, by omega⟩
  push Not at hs
  obtain ⟨x, hx⟩ := hs
  have hx' : 1 < x := by
    have h₀ := h.zero
    have h₁ := h.one
    by_contra! ha
    rcases (show x = 0 ∨ x = 1 by omega) with he | he <;> subst x <;> omega
  by_contra! hsmall
  let C := max 0 B
  -- A bound on drops starting above zero would bound every drop of the
  -- positive part by C. Adding C at each step would then make it monotone.
  let g (i : ℕ) := max 0 (d i) + (i : ℤ) * C
  have hc : 0 ≤ C := le_max_left _ _
  have hm : Monotone g := by
    apply monotone_nat_of_le_succ
    intro i
    unfold g
    rw [Nat.cast_succ, add_mul, one_mul]
    have hstep : 0 < d i → d i - d (i + 1) ≤ B := by
      intro hi
      apply hsmall i _ hi
      by_contra! he
      have hi' : i = 0 := by omega
      rw [hi', h.zero] at hi
      omega
    omega
  -- At u = (p^p)^k the slope is k * d p. At the first power of q above u
  -- the positive part vanishes. That power is at most q*u, so k > q*C
  -- contradicts monotonicity.
  let q := x ^ x
  have hq : 1 < q := Nat.one_lt_pow (by omega) hx'
  let k := ((q : ℤ) * C).toNat + 1
  let u := (p ^ p) ^ k
  have hu : 0 < u := by unfold u; positivity
  let j := Nat.log q u
  have hlow : q ^ j ≤ u := Nat.pow_log_le_self q hu.ne'
  have hhigh : u < q ^ (j + 1) := Nat.lt_pow_succ_log_self hq _
  have hsize : (↑(q ^ (j+1)) : ℤ) ≤ (u : ℤ) * q := by
    rw [pow_succ]
    exact_mod_cast Nat.mul_le_mul_right q hlow
  have hdq : d (q ^ (j + 1)) ≤ 0 := by
    rw [h.pow (show d q = q * d x from h.self_pow x)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le)
  have hcmp := hm hhigh.le
  unfold g at hcmp
  rw [max_eq_left hdq] at hcmp
  have hdu : d u = u * (k * d p) := h.pow (h.self_pow p) k
  have hk : (q : ℤ) * C < (k : ℤ) := by unfold k; omega
  have hlt : (u : ℤ) * ((q : ℤ) * C) < d u := by
    rw [hdu]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply hk.trans_le
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ d p by omega) (Int.natCast_nonneg k)
  linarith only [hlt, hcmp, le_max_right (0 : ℤ) (d u),
    mul_nonneg (Int.natCast_nonneg u) hc, mul_le_mul_of_nonneg_right hsize hc]

/-- Every represented residue class contains an entire upper tail of that class.
A single threshold works for all residues. -/
private theorem residue_tail {R : ℤ → Prop} {a : ℤ} (ha : 0 < a)
    (add : ∀ z, R z → ∀ k : ℕ, R (z + k * a)) :
    ∃ T : ℤ, ∀ x, T ≤ x → (∃ y, R y ∧ y % a = x % a) → R x := by
  classical
  have rep (r : ℤ) : ∃ z, (∃ y, R y ∧ y % a = r) → R z ∧ z % a = r := by
    by_cases hr : ∃ y, R y ∧ y % a = r
    · obtain ⟨y, hy⟩ := hr
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun he => (hr he).elim⟩
  let f (r : ℤ) := Classical.choose (rep r)
  obtain ⟨T, hT⟩ := ((Set.finite_Ico 0 a).image f).bddAbove
  refine ⟨T, fun x hx hy => ?_⟩
  let z := f (x % a)
  have hz : R z ∧ z % a = x % a := Classical.choose_spec (rep (x % a)) hy
  have hzx : z ≤ x := le_trans (hT ⟨x % a,
    ⟨Int.emod_nonneg x ha.ne', Int.emod_lt_of_pos x ha⟩, rfl⟩) hx
  have hdiv : a ∣ x - z :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz.2.symm)
  obtain ⟨k, hk⟩ := hdiv
  have hk' : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ sub_nonneg.mpr hzx) ha
  have he : z + (k.toNat : ℤ) * a = x := by
    rw [Int.toNat_of_nonneg hk', mul_comm, ← hk]
    omega
  exact he ▸ add z hz.1 k.toNat

/-- An integral logarithmic slope attained at a positive multiple of m. -/
private def Realized (d : ℕ → ℤ) (m : ℕ) (z : ℤ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ m ∣ t ∧ d t = t * z

private theorem Realized.add (h : LeibnizZ d) {m : ℕ} {z : ℤ} (hz : Realized d m z)
    {p : ℕ} (hp : 0 < p) (k : ℕ) : Realized d m (z + k * d p) := by
  obtain ⟨t, ht, hmt, hdt⟩ := hz
  exact ⟨t * (p ^ p) ^ k, by positivity, dvd_mul_of_dvd_left hmt _,
    h.mul hdt (h.pow (h.self_pow p) k)⟩

/-- All sufficiently large consecutive drops are integral slopes, even if
the argument realizing the slope must be a multiple of a given m. -/
theorem LeibnizZ.realize_drops (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (hdp : 0 < d p)
    {m : ℕ} (hm : 0 < m) :
    ∃ T : ℤ, ∀ n : ℕ, 0 < n → T ≤ dropAt d n →
      ∃ c : ℕ, 0 < c ∧ m ∣ c ∧ d c = c * dropAt d n := by
  obtain ⟨T, hT⟩ := residue_tail (R := Realized d m) hdp
    (fun _ hz k => Realized.add h hz hp k)
  refine ⟨T, fun n hn hlarge => hT _ hlarge ?_⟩
  obtain ⟨w, z, hw, dw, hz⟩ := h.seed hdp hn
  let c := w * (m ^ m) ^ (d p).toNat
  have hmc : m ∣ c := dvd_mul_of_dvd_right
    (dvd_trans (dvd_pow_self m hm.ne') (dvd_pow_self _ (by omega))) _
  have he : d c = c * (z + d p * d m) := by
    simpa only [Int.toNat_of_nonneg hdp.le] using h.mul dw (h.pow (h.self_pow m) (d p).toNat)
  exact ⟨_, ⟨c, by unfold c; positivity, hmc, he⟩, (Int.add_mul_emod_self_left _ _ _).trans hz⟩

/-- A collision on adjacent multiples of a common step, with control of
the ratio and the divisibility of that step. -/
def CloseCollisions (d : ℕ → ℤ) : Prop :=
  ∀ m N : ℕ, 0 < m → ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ d (c * n) = d (c * (n + 1))

/-- A positive value on a positive input forces collisions at which the common
value exceeds any prescribed multiple of the larger input. The common value
is divisible by the gap between the inputs. -/
theorem LeibnizZ.large_close_relative (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (hdp : 0 < d p)
    (m N : ℕ) (hm : 0 < m) (K : ℕ) :
    ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ (c : ℤ) ∣ d (c * n) ∧
      (K : ℤ) * ↑(c * (n + 1)) < d (c * n) ∧ d (c * n) = d (c * (n + 1)) := by
  obtain ⟨T, hT⟩ := h.realize_drops hp hdp hm
  -- A drop above T can be realized, one above U must occur after N,
  -- and one above 2*K gives the required lower bound via scaled_drop.
  obtain ⟨U, hU⟩ :=
    ((Set.finite_Icc 0 N).image (fun n : ℕ => d n - d (n + 1))).bddAbove
  obtain ⟨n, hn, hdn, hdrop⟩ := h.positive_drops hp hdp (max (max T U) (2 * (K : ℤ)))
  have hN : N < n := by
    by_contra! hle
    have hsmall : d n - d (n + 1) ≤ U := hU ⟨n, ⟨hn.le, hle⟩, rfl⟩
    omega
  obtain ⟨c, hc, hmc, hdc⟩ := hT n hn (by unfold dropAt; omega)
  obtain ⟨ha, hb, hbound⟩ := h.scaled_drop (K := K) hc hn hdn hdc (by unfold dropAt; omega)
  exact ⟨n, c, hN, hc, hmc, ⟨_, ha⟩, hbound, ha.trans hb.symm⟩

/-- If any value is positive, the common value can be arbitrarily large.
Both inputs and their common value are multiples of the prescribed m. -/
theorem LeibnizZ.large_close (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (hdp : 0 < d p)
    (m N : ℕ) (hm : 0 < m) (B : ℤ) :
    ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ (m : ℤ) ∣ d (c * n) ∧
      B < d (c * n) ∧ d (c * n) = d (c * (n + 1)) := by
  obtain ⟨n, c, hn, hc, hmc, hd, hb, he⟩ := h.large_close_relative hp hdp m N hm B.toNat
  have hdiv : (m : ℤ) ∣ (c : ℤ) := by exact_mod_cast hmc
  have hsize : (1 : ℤ) ≤ ↑(c * (n + 1)) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hc (Nat.succ_pos n))
  have hB : B ≤ (B.toNat : ℤ) * ↑(c * (n + 1)) :=
    le_trans (Int.self_le_toNat B) (le_mul_of_one_le_right (by positivity) hsize)
  exact ⟨n, c, hn, hc, hmc, dvd_trans hdiv hd, hB.trans_lt hb, he⟩

private theorem close_of_positive (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (hdp : 0 < d p) :
    CloseCollisions d := by
  intro m N hm
  obtain ⟨n, c, hn, hc, hd, _, _, he⟩ := h.large_close hp hdp m N hm 0
  exact ⟨n, c, hn, hc, hd, he⟩

theorem LeibnizZ.close (h : LeibnizZ d) : CloseCollisions d := by
  by_cases hp : ∃ p : ℕ, 0 < p ∧ 0 < d p
  · obtain ⟨p, hp, hdp⟩ := hp
    exact close_of_positive h hp hdp
  by_cases hn : ∃ p : ℕ, 0 < p ∧ d p < 0
  · obtain ⟨p, hp, hdp⟩ := hn
    intro m N hm
    obtain ⟨n, c, hN, hc, hmc, he⟩ := close_of_positive h.negate hp (neg_pos.mpr hdp) m N hm
    exact ⟨n, c, hN, hc, hmc, neg_injective he⟩
  push Not at hp hn
  intro m N hm
  refine ⟨N + 1, m, by omega, hm, dvd_refl m, ?_⟩
  exact le_antisymm ((hp _ (by positivity)).trans (hn _ (by positivity)))
    ((hp _ (by positivity)).trans (hn _ (by positivity)))

/-- Strong form on the restriction of an integer derivative to positive inputs. -/
theorem close_collisions {f : ℤ → ℤ} (hf : ∀ x y : ℤ, f (x * y) = f x * y + x * f y) :
    CloseCollisions (fun n => f n) := by
  apply LeibnizZ.close
  intro m n
  simpa using hf (m : ℤ) (n : ℤ)

end ArithmeticDerivative.Collision
