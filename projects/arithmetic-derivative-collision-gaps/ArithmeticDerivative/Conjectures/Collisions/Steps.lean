module

public import ArithmeticDerivative.Conjectures.Collisions.Slopes
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed residue class with arbitrarily large drops

The elementary argument only needs a large drop in the right residue class.
To control the rate later, we also bound the index by an integer power.
-/

@[expose] public section
namespace ArithmeticDerivative.Collision

variable {d : ℕ → ℤ}

/-- The last field bounds the index by a power whose exponent is small
compared to the drop. This gives the logarithmic estimate later. -/
structure SteepDrop (d : ℕ → ℤ) (n T : ℕ) : Prop where
  index : T < n
  start : 0 < d n
  large : (T : ℤ) < dropAt d n
  slope : (T : ℤ) * d n < (n : ℤ) * dropAt d n
  size : ∃ u k : ℕ, 1 < u ∧ n + 1 ≤ (k + 1) * u ^ k ∧
    (T : ℤ) * (1 + u) * k < dropAt d n

/-- At the steepest decline of the positive part, both the total decline and
the height of the starting point are controlled by this same one-step drop. -/
private theorem select_drop (d : ℕ → ℤ) {x y q : ℕ} (hxy : x < y) (hw : y ≤ x + q)
    {L : ℤ} (hL : 0 ≤ L) (hgap : max 0 (d y) + (q : ℤ) * L < d x) :
    ∃ n : ℕ, x ≤ n ∧ n < y ∧ 0 < d n ∧ L < dropAt d n ∧
      d n ≤ max 0 (d y) + (q : ℤ) * dropAt d n := by
  let f (i : ℕ) := max 0 (d i)
  let r (i : ℕ) := f i - f (i + 1)
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Ico x y) r
    ⟨x, Finset.mem_Ico.mpr ⟨le_rfl, hxy⟩⟩
  obtain ⟨hx, hy⟩ := Finset.mem_Ico.mp hn
  -- Sum the one-step bound backwards from y. Starting at x forces r n > L.
  -- Starting at n then bounds the height d n in terms of that same drop.
  have bound (i : ℕ) (hi : x ≤ i) (hiy : i ≤ y) :
      f i ≤ f y + ((y : ℤ) - i) * r n := by
    induction hiy using Nat.decreasingInduction with
    | self => simp
    | of_succ i hlt ih =>
      have hstep := hmax i (Finset.mem_Ico.mpr ⟨hi, hlt⟩)
      change f i - f (i + 1) ≤ r n at hstep
      have hnext := ih (by omega)
      rw [Nat.cast_succ] at hnext
      linarith only [hnext, hstep]
  have hr : L < r n := by
    by_contra! hsmall
    have he : f x ≤ f y + (q : ℤ) * L := (bound x le_rfl hxy.le).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hsmall (by omega) |>.trans
        (mul_le_mul_of_nonneg_right (by omega) hL)) _)
    exact hgap.not_ge ((le_max_right _ _).trans he)
  -- A strict fall of the positive part starts above zero. If the step
  -- crosses zero, the actual fall of d is even larger.
  have hnpos : 0 < d n := by
    unfold r f at hr
    omega
  have hle : r n ≤ dropAt d n := by
    unfold r f dropAt
    omega
  refine ⟨n, hx, hy, hnpos, hr.trans_le hle, ?_⟩
  have hi : d n ≤ f n := le_max_right _ _
  exact hi.trans ((bound n hx hy.le).trans (add_le_add_right
    (mul_le_mul (by omega) hle (by omega) (by positivity)) _))

private theorem bound_right (h : LeibnizZ d) {u v t j k M : ℕ} {b B : ℤ}
    (hv : d v = v * b) (hb : b ≤ B) (hB : 0 ≤ B)
    (hw : v ^ j ≤ u ^ k) (hjk : j ≤ k) (ht : d t < (k : ℤ))
    (hhi : t * v ^ j ≤ (M + 1) * u ^ k) :
    max 0 (d (t * v ^ j)) ≤ ↑(u ^ k) * (k + ((M : ℤ) + 1) * k * B) := by
  refine max_le (by positivity) ?_
  rw [h, h.pow hv]
  have h₁ : d t * (v ^ j : ℕ) ≤ (k : ℤ) * (u ^ k : ℕ) :=
    mul_le_mul ht.le (by exact_mod_cast hw) (by positivity) (by positivity)
  have h₂ : (↑(t * v ^ j) : ℤ) * (j * b) ≤ ↑((M + 1) * u ^ k) * (k * B) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg j))
      (Int.natCast_nonneg _)).trans
      (mul_le_mul (by exact_mod_cast hhi)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hB)
        (by positivity) (by positivity))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₂
  linarith only [h₁, h₂]

private theorem bound_height {n u k M T : ℕ} {B P : ℤ} (hB : 0 ≤ B)
    (hP : 1 ≤ P) (hMP : (M : ℤ) + 1 ≤ 2 * P) (hTM : (T : ℤ) * (2 + 2*B) < M)
    (hl : M * u ^ k ≤ n) (hd : P * k < dropAt d n)
    (he : d n ≤ ↑(u ^ k) * (k + ((M : ℤ) + 1) * k * B) + ↑(u ^ k) * dropAt d n)
    (hu : 0 < u) : (T : ℤ) * d n < (n : ℤ) * dropAt d n := by
  have hk : (k : ℤ) < dropAt d n :=
    (le_mul_of_one_le_left (by positivity) hP).trans_lt hd
  have h₁ : ((M : ℤ) + 1) * k * B ≤ 2 * dropAt d n * B := by
    apply mul_le_mul_of_nonneg_right _ hB
    linarith only [hd, mul_le_mul_of_nonneg_right hMP (Int.natCast_nonneg k)]
  have h₂ : d n ≤ ↑(u ^ k) * ((2 + 2 * B) * dropAt d n) := by
    rw [← mul_add] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁, hk]) (by positivity))
  have hpos : 0 < dropAt d n := by omega
  calc
    _ ≤ (T : ℤ) * (↑(u ^ k) * ((2 + 2 * B) * dropAt d n)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = ↑(u ^ k) * ((T : ℤ) * (2 + 2 * B)) * dropAt d n := by ring
    _ < ↑(u ^ k) * (M : ℤ) * dropAt d n :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hTM (by positivity)) hpos
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact_mod_cast hl) hpos.le

/-- One fixed base works on all sufficiently fine multiplicative scales.
The threshold on the exponent may depend on the leading multiplier. -/
theorem LeibnizZ.steep_windows (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) :
    ∃ u : ℕ, 1 < u ∧ ∀ T : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ K : ℕ, ∀ k : ℕ, K < k → ∃ n : ℕ,
        M * u ^ k ≤ n ∧ n < (M + 1) * u ^ k ∧ SteepDrop d n T := by
  obtain ⟨u, v, A, b, hu, huv, hAB, du, dv⟩ := h.reversal hp ha
  let B := max 0 b
  have hB : 0 ≤ B := le_max_left _ _
  have hAB' : B + 1 ≤ A := hAB
  refine ⟨u, hu, ?_⟩
  intro T
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt
    (max ((T : ℤ) * (2 + 2*B)) (max ((T : ℤ) * (1 + u) + B + 2) (2*B + 5)))
  refine ⟨M₀, ?_⟩
  intro M hM
  let P := (M : ℤ) - B - 2
  have hP : 1 ≤ P := by omega
  have hMP : (M : ℤ) + 1 ≤ 2*P := by omega
  have hTM : (T : ℤ) * (2 + 2*B) < M := by omega
  have hTP : (T : ℤ) * (1 + u) ≤ P := by omega
  have hm : 0 < M := by omega
  -- Round M*u^k up to t*v^j. The multiplier t depends on k, but t ≤ M*v,
  -- so we can bound d t before choosing k. We need d t < k and d M > −k.
  obtain ⟨U, hU⟩ := ((Set.finite_Icc 0 (M*v)).image d).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt (max (max U (-d M)) (max (M : ℤ) T))
  refine ⟨K, ?_⟩
  intro k hk
  have hMk : M < k := by omega
  obtain ⟨j, t, hj, ht, hw, hlo, hhi⟩ := round_up (by omega) huv M k hm
  have htd : d t ≤ U := hU ⟨t, ⟨Nat.zero_le _, ht⟩, rfl⟩
  have hr := bound_right h dv (show b ≤ B from le_max_right _ _) hB hw hj (by omega) hhi
  -- Divide both endpoint estimates by u^k. The left exceeds M*k*A − k
  -- and the right is at most (M+1)*k*B + k. Since A ≥ B+1, the difference
  -- exceeds (M − B − 2)*k = P*k.
  have hgap : max 0 (d (t * v ^ j)) + (↑(u ^ k) : ℤ) * (P * k) < d (M * u ^ k) := by
    refine (add_le_add_left hr _).trans_lt ?_
    rw [← mul_add, h, h.pow du, mul_comm (d M), ← mul_assoc (M : ℤ), mul_comm (M : ℤ),
      mul_assoc _ (M : ℤ), ← mul_add]
    apply mul_lt_mul_of_pos_left _ (by positivity : (0 : ℤ) < ↑(u ^ k))
    have hab := mul_le_mul_of_nonneg_left hAB' (show (0 : ℤ) ≤ (M : ℤ) * k by positivity)
    unfold P
    linarith only [hab, show -(k : ℤ) < d M by omega]
  -- There are at most u^k steps, so one drop exceeds P*k. The two bounds
  -- hTM and hTP make this drop dominate T*d(n)/n and T*log(n+1), respectively.
  have hwidth : t * v ^ j ≤ M * u ^ k + u ^ k := by rwa [add_mul, one_mul] at hhi
  obtain ⟨n, hl, hupp, hd, hbig, hheight⟩ :=
    select_drop d hlo hwidth (mul_nonneg (by omega) (by positivity)) hgap
  have htop := hupp.trans_le hhi
  have hkn : k < n :=
    (Nat.lt_pow_self (show 1 < u from hu)).trans_le
      ((Nat.le_mul_of_pos_left _ hm).trans hl)
  have hstep : (k : ℤ) ≤ P * k := le_mul_of_one_le_left (by positivity) hP
  refine ⟨n, hl, htop, by omega, hd, by omega, ?_, u, k, hu, ?_, ?_⟩
  · exact bound_height hB hP hMP hTM hl hbig (hheight.trans (add_le_add_left hr _)) (by omega)
  · exact htop.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ hMk.le))
  · exact (mul_le_mul_of_nonneg_right hTP (Int.natCast_nonneg k)).trans_lt hbig

theorem LeibnizZ.steep_drop (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p)
    (T : ℕ) : ∃ n : ℕ, SteepDrop d n T := by
  obtain ⟨_, _, H⟩ := h.steep_windows hp ha
  obtain ⟨M, hM⟩ := H T
  obtain ⟨K, hK⟩ := hM M le_rfl
  obtain ⟨n, _, _, hn⟩ := hK (K + 1) (by omega)
  exact ⟨n, hn⟩

/-- Pick a single seed before specifying the required quality of the drop.
Among the drops chosen for T = 0, 1, …, one residue occurs infinitely often. -/
theorem LeibnizZ.fixed_seed (h : LeibnizZ d) {p : ℕ} (hp : 0 < p) (ha : 0 < d p) :
    ∃ w : ℕ, ∃ z : ℤ, 0 < w ∧ d w = w * z ∧
      ∀ T : ℕ, ∃ t n : ℕ, T < t ∧ SteepDrop d n t ∧ dropAt d n % d p = z % d p := by
  choose n g using h.steep_drop hp ha
  let r : ℕ → Set.Ico 0 (d p) := fun i =>
    ⟨dropAt d (n i) % d p, Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber r
  have hs := Set.infinite_coe_iff.mp hs
  obtain ⟨i, hi⟩ := hs.nonempty
  obtain ⟨w, z, hw, dw, hz⟩ := h.seed ha ((Nat.zero_le i).trans_lt (g i).index)
  refine ⟨w, z, hw, dw, fun T => ?_⟩
  obtain ⟨t, ht, hT⟩ := Set.Infinite.exists_gt hs T
  have heq : r t = r i := (show r t = s from ht).trans (show r i = s from hi).symm
  exact ⟨t, n t, hT, g t, (congrArg Subtype.val heq).trans hz.symm⟩

variable {n p m w : ℕ} {z : ℤ}

/-- The variable part is a power of the fixed base p^p. -/
def geometricGap (d : ℕ → ℤ) (p w m j : ℕ) : ℕ :=
  w * (m ^ m) ^ (d p).toNat * (p ^ p) ^ j

/-- Raise the seed slope by a multiple of d p to reach this drop exactly.
The last equality records the exponent for the later rate calculation. -/
theorem LeibnizZ.integral_gap (h : LeibnizZ d) (hp : 0 < p) (ha : 0 < d p)
    (hw : 0 < w) (hwz : d w = w * z) (hm : 0 < m) (J : ℕ)
    (hmod : dropAt d n % d p = z % d p)
    (hdrop : z + d p * d m + d p * J < dropAt d n) :
    ∃ j : ℕ, J < j ∧ let c := geometricGap d p w m j
      0 < c ∧ m ∣ c ∧ d c = c * dropAt d n ∧
      dropAt d n - (z + d p * d m) = d p * j := by
  -- The factor (m^m)^(d p) forces divisibility by m and adds a multiple
  -- of d p to the slope z. Each further factor p^p adds exactly d p.
  let y := z + d p * d m
  have hmod' : dropAt d n % d p = y % d p := by
    unfold y
    rw [Int.add_mul_emod_self_left, hmod]
  have hdvd : d p ∣ dropAt d n - y :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod')
  obtain ⟨l, hl⟩ := hdvd
  -- The congruence gives an integer quotient. The size of the drop makes
  -- it a usable exponent even when d m or z is negative.
  have hlt : (J : ℤ) < l := by
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [← hl]
    omega
  let j := l.toNat
  have hj : (j : ℤ) = l := Int.toNat_of_nonneg (by omega)
  have hj' : J < j := by omega
  let c := geometricGap d p w m j
  have hc : 0 < c := by unfold c geometricGap; positivity
  have hmc : m ∣ c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (dvd_pow_self m hm.ne') (dvd_pow_self _ (by omega))) w) _
  have hdc : d c = c * dropAt d n := by
    have he := h.mul (h.mul hwz (h.pow (h.self_pow m) (d p).toNat))
      (h.pow (h.self_pow p) j)
    rw [Int.toNat_of_nonneg ha.le, hj] at he
    change d c = (c : ℤ) * (y + l * d p) at he
    rwa [mul_comm l, ← hl, add_sub_cancel] at he
  exact ⟨j, hj', hc, hmc, hdc, by rw [hj, hl]⟩

end ArithmeticDerivative.Collision
