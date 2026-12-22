module

public import ArithmeticDerivative.Conjectures.Collisions.Variation
import NumberTheory.AdditiveFunctions.LocalVariation
import NumberTheory.AdditiveFunctions.OneSided
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-valued collisions under a bound on prime numerators

We need no common denominator. A small average cost of representing residues
forces arbitrarily large drops after paying for the residues, unless the slope
is a multiple of log. A rational slope of that form vanishes identically.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Rational

open Finset Filter Topology Real NumberTheory.AdditiveFunctions

variable {L : ℕ → ℚ}

/-- A rational-valued multiple of the logarithm vanishes. -/
private theorem zero_of_log {t : ℝ} (hl : ∀ k : ℕ, 0 < k → (L k:ℝ) = t * log k)
    {n : ℕ} (hn : 0 < n) : L n = 0 := by
  by_cases h₀ : t = 0
  · simpa [h₀] using hl n hn
  have ht := hl 2 (by decide)
  rw [Nat.cast_ofNat] at ht
  let q := L 3 / L 2
  have hlog : (q:ℝ) = log 3 / log 2 := by
    have h₃ := hl 3 (by decide)
    rw [Nat.cast_ofNat] at h₃
    unfold q
    rw [Rat.cast_div,h₃,ht]
    field_simp
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hq : 0 < q := by
    have : (0:ℝ) < q := hlog.symm ▸ div_pos (log_pos (by norm_num)) hp
    exact_mod_cast this
  have he : (3:ℝ)^q.den = (2:ℝ)^q.num.natAbs := by
    apply log_injOn_pos (by simp) (by simp)
    rw [log_pow,log_pow,← Int.cast_natCast q.num.natAbs,
      Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]
    rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast q.den_ne_zero) hp.ne'] at hlog
    linarith only [hlog]
  have hd : (3:ℕ) ∣ 3 ^ q.den := dvd_pow dvd_rfl q.den_ne_zero
  rw [show (3:ℕ)^q.den = 2^q.num.natAbs by exact_mod_cast he] at hd
  exact False.elim ((by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))

/-- A rational-valued completely additive function of sublinear variation
vanishes on the positive integers. -/
theorem zero_of_small_variation (h : AdditiveSlope L)
    (hv : Tendsto (fun n => variation (fun i => (L i:ℝ)) n / n) atTop (𝓝 0))
    {n : ℕ} (hn : 0 < n) : L n = 0 := by
  have hl (k : ℕ) (hk : 0 < k) : (L k:ℝ) = L 2 / log 2 * log k :=
    log_multiple (f := fun i => L i) (fun x y hx hy => by rw [h _ _ hx hy,Rat.cast_add]) hv hk
  exact zero_of_log hl hn

private theorem num_bound (a b : ℚ) :
    |((a*b).num:ℝ)| ≤ |(a.num:ℝ)| * |(b.num:ℝ)| := by
  by_cases h : a.num*b.num = 0
  · simp only [mul_eq_zero,Rat.num_eq_zero] at h
    rcases h with rfl|rfl <;> simp
  have hd : (a*b).num ∣ a.num*b.num := ⟨_,Rat.num_mul_num_eq_num_mul_gcd a b⟩
  have he := Nat.cast_le (α := ℝ) |>.mpr (Int.natAbs_le_of_dvd_ne_zero hd h)
  simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,abs_mul] using he

private theorem mass_bound (a : ℚ) (L : ℕ → ℚ) (X : ℕ) :
    primeMass (fun p => a*L p) X ≤ |(a.num:ℝ)| * primeMass L X := by
  rw [primeMass,primeMass,mul_sum]
  exact sum_le_sum fun p _ => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (num_bound a (L p)) (Nat.cast_nonneg _)

theorem primeMass_scale (a : ℚ)
    (hs : Tendsto (fun X => primeMass L X / X) atTop (𝓝 0)) :
    Tendsto (fun X => primeMass (fun p => a*L p) X / X) atTop (𝓝 0) := by
  refine squeeze_zero (fun X => div_nonneg (primeMass_nonneg _ _) (Nat.cast_nonneg _)) ?_
    (show Tendsto (fun X => |(a.num:ℝ)| * (primeMass L X / X)) atTop (𝓝 0) by
      simpa using hs.const_mul |(a.num:ℝ)|)
  intro X
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mass_bound _ _ _) (Nat.cast_nonneg _)

theorem SmallPrimeMass.scale (hs : SmallPrimeMass L) {a : ℚ} (ha : a ≠ 0) :
    SmallPrimeMass (fun p => a*L p) := by
  intro ε hε
  have hp : 0 < |(a.num:ℝ)| := abs_pos.mpr (by exact_mod_cast mt Rat.num_eq_zero.mp ha)
  refine (hs (ε / |(a.num:ℝ)|) (by positivity)).mono fun X hX =>
    (mass_bound a L X).trans_lt ?_
  rw [div_mul_eq_mul_div,lt_div_iff₀' hp] at hX
  exact hX

/-- After paying both residue costs and the next absolute slope,
the drop still exceeds a fixed positive multiple of n infinitely often. -/
theorem linear_drop_of_liminf (h : AdditiveSlope L) {r : ℕ} (hr : 0 < r) (hu : L r ≠ 0)
    (hs : SmallPrimeMass L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      cost L n + (cost L (n+1):ℝ) + |(L (n+1):ℝ)| + δ*n <
        (n:ℝ)*L n - (n+1:ℕ)*(L (n+1):ℝ) := by
  by_contra! hd
  have hadd (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : (L (x*y):ℝ) = L x + (L y:ℝ) := by
    rw [h _ _ hx hy,Rat.cast_add]
  obtain ⟨c,hc,hv⟩ := dyadic_variation_lower (f := fun n => L n) hadd
    (fun ⟨_,hl⟩ => hu (zero_of_log hl hr))
  suffices hf : ∃ᶠ X : ℕ in atTop, variation (fun i => (L i:ℝ)) (2*X) -
      variation (fun i => (L i:ℝ)) X < c*X by
    obtain ⟨X,hx,hx'⟩ := (hf.and_eventually hv).exists
    exact hx.not_ge hx'
  refine small_dyadic_variation h hs ?_ hc
  intro δ hδ
  obtain ⟨N,hN⟩ := hd δ hδ
  filter_upwards [eventually_gt_atTop N] with n hn using hN n hn

/-- The same linear rate works for every prescribed divisor of the gap. -/
theorem linear_match_of_liminf (h : AdditiveSlope L) {r : ℕ} (hr : 0 < r) (hu : L r = 1)
    (hs : SmallPrimeMass L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m N : ℕ, 0 < m →
      ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ δ*n < (L (c*(n+1)):ℝ) ∧
        (↑(c*n):ℚ)*L (c*n) = (↑(c*(n+1)):ℚ)*L (c*(n+1)) := by
  obtain ⟨δ,hδ,hd⟩ := linear_drop_of_liminf h hr (hu ▸ one_ne_zero : L r ≠ 0) hs
  refine ⟨δ,hδ,?_⟩
  intro m N hm
  obtain ⟨B,hB⟩ := exists_nat_gt (((L m).num:ℝ) / δ)
  obtain ⟨n,hn,hnm⟩ := hd (max N B)
  have hn' := Nat.zero_lt_of_lt hn
  have ht := (div_lt_iff₀ hδ).mp (hB.trans (Nat.cast_lt.mpr ((le_max_right N B).trans_lt hn)))
  obtain ⟨c,hc,hmc,he⟩ := match_drop h hr hu hm hn' (by
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast]
    linarith only [hnm,ht,abs_nonneg (L (n+1):ℝ)])
  refine ⟨n,c,(le_max_left _ _).trans_lt hn,hc,hmc,?_,collision_of_match h hc hn' he⟩
  rw [h _ _ hc (Nat.succ_pos _),he]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast]
  have hp (n : ℕ) : 0 ≤ (cost L n : ℝ) :=
    Rat.cast_nonneg.mpr (sum_nonneg fun _ _ => abs_nonneg _)
  linarith only [hnm,neg_le_abs (L (n+1):ℝ),hp n,hp (n+1)]

theorem linear_drop (h : AdditiveSlope L) {r : ℕ} (hr : 0 < r) (hu : L r ≠ 0)
    (hs : Tendsto (fun X => primeMass L X / X) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      cost L n + (cost L (n+1):ℝ) + |(L (n+1):ℝ)| + δ*n <
        (n:ℝ)*L n - (n+1:ℕ)*(L (n+1):ℝ) :=
  linear_drop_of_liminf h hr hu (.of_tendsto hs)

theorem linear_match (h : AdditiveSlope L) {r : ℕ} (hr : 0 < r) (hu : L r = 1)
    (hs : Tendsto (fun X => primeMass L X / X) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m N : ℕ, 0 < m →
      ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ δ*n < (L (c*(n+1)):ℝ) ∧
        (↑(c*n):ℚ)*L (c*n) = (↑(c*(n+1)):ℚ)*L (c*(n+1)) :=
  linear_match_of_liminf h hr hu (.of_tendsto hs)

/-- Product rule only on positive integers. No hypothesis on D(0). -/
def ProductRule (D : ℕ → ℚ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → D (x*y) = y*D x + x*D y

variable {D : ℕ → ℚ}

theorem ProductRule.slope (h : ProductRule D) : AdditiveSlope (fun n => D n / n) := by
  intro x y hx hy
  dsimp only
  rw [h x y hx hy,Nat.cast_mul]
  field_simp

/-- Even without the prime-mass hypothesis there are drops of linear size.
They need not pay the residue costs required to construct a collision. -/
theorem ProductRule.drops (h : ProductRule D) (hne : ∃ r, 0 < r ∧ D r ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ δ*n < (D n:ℝ) - D (n+1) := by
  obtain ⟨r,hr,hdr⟩ := hne
  by_contra! hd
  apply div_ne_zero hdr (by positivity : (r:ℚ) ≠ 0)
  apply zero_of_small_variation h.slope _ hr
  refine variation_of_weighted (fun x y hx hy => ?_) ?_
  · rw [show D (x*y) / ↑(x*y) = D x / x + D y / y from h.slope x y hx hy,Rat.cast_add]
  intro δ hδ
  obtain ⟨N,hN⟩ := hd δ hδ
  filter_upwards [eventually_gt_atTop N] with n hn
  have he (m : ℕ) (hm : 0 < m) : (m:ℝ) * ↑(D m / ↑m) = D m := by
    rw [Rat.cast_div,Rat.cast_natCast]
    field_simp
  rw [he _ (Nat.zero_lt_of_lt hn),he _ (Nat.succ_pos n)]
  exact hN n hn

/-- Both signs of linear increments occur arbitrarily far out. -/
theorem ProductRule.oscillation (h : ProductRule D) (hne : ∃ r, 0 < r ∧ D r ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ,
      (∃ n : ℕ, N < n ∧ δ*n < (D n:ℝ) - D (n+1)) ∧
      (∃ n : ℕ, N < n ∧ δ*n < (D (n+1):ℝ) - D n) := by
  obtain ⟨a,ha,h₁⟩ := h.drops hne
  obtain ⟨r,hr,hdr⟩ := hne
  have hh : ProductRule (fun n => -D n) := by
    intro x y hx hy
    simp only [h x y hx hy,mul_neg,neg_add]
  obtain ⟨b,hb,h₂⟩ := hh.drops ⟨r,hr,neg_ne_zero.mpr hdr⟩
  refine ⟨min a b,lt_min ha hb,fun N => ?_⟩
  obtain ⟨i,hi,hd⟩ := h₁ N
  obtain ⟨j,hj,hu⟩ := h₂ N
  rw [Rat.cast_neg,Rat.cast_neg,neg_sub_neg] at hu
  exact ⟨⟨i,hi,(mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity)).trans_lt hd⟩,
    ⟨j,hj,(mul_le_mul_of_nonneg_right (min_le_right a b) (by positivity)).trans_lt hu⟩⟩

/-- For x = cn and y = c(n+1) the common absolute value exceeds
κxy/(y-x), uniformly in the prescribed divisor of y-x. -/
theorem linear_collisions_of_liminf (h : ProductRule D) (hne : ∃ r, 0 < r ∧ D r ≠ 0)
    (hs : SmallPrimeMass (fun p => D p / p)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ m N : ℕ, 0 < m →
      ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ κ*n*(↑(c*(n+1)):ℝ) < |(D (c*n):ℝ)| ∧
        D (c*n) = D (c*(n+1)) := by
  obtain ⟨r,hr,hd⟩ := hne
  let a := (D r / r)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (div_ne_zero hd (by positivity))
  let A (n : ℕ) := a * (D n / n)
  have hA : AdditiveSlope A := by
    intro x y hx hy
    unfold A
    rw [← mul_add]
    exact congrArg (a * ·) (h.slope x y hx hy)
  have hu : A r = 1 := inv_mul_cancel₀ (div_ne_zero hd (by positivity))
  obtain ⟨δ,hδ,hmul⟩ := linear_match_of_liminf hA hr hu (hs.scale ha)
  have hap : 0 < |(a:ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr ha)
  refine ⟨δ / |(a:ℝ)|,div_pos hδ hap,?_⟩
  intro m N hm
  obtain ⟨n,c,hn,hc,hmc,hK,he⟩ := hmul m N hm
  have hn' := Nat.zero_lt_of_lt hn
  have heq (x : ℕ) (hx : 0 < x) : x * A x = a * D x := by
    unfold A
    field_simp
  rw [heq _ (mul_pos hc hn'),heq _ (mul_pos hc (Nat.succ_pos _))] at he
  have he' := mul_left_cancel₀ ha he
  refine ⟨n,c,hn,hc,hmc,?_,he'⟩
  have heA := congrArg (fun q : ℚ => (q:ℝ)) (heq (c*(n+1)) (by positivity))
  simp only [Rat.cast_mul,Rat.cast_natCast] at heA
  rw [he',div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hap,mul_comm _ |(a:ℝ)|,
    ← abs_mul,← heA,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ↑(c*(n+1):ℕ) by positivity),
    mul_comm (↑(c*(n+1)):ℝ)]
  exact mul_lt_mul_of_pos_right (hK.trans_le (le_abs_self _)) (by positivity)

/-- The original little-o criterion follows by taking all cutoffs. -/
theorem linear_collisions (h : ProductRule D) (hne : ∃ r, 0 < r ∧ D r ≠ 0)
    (hs : primeMass (fun p => D p / p) =o[atTop] (fun X : ℕ => (X:ℝ))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ m N : ℕ, 0 < m →
      ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ κ*n*(↑(c*(n+1)):ℝ) < |(D (c*n):ℝ)| ∧
        D (c*n) = D (c*(n+1)) :=
  linear_collisions_of_liminf h hne (.of_tendsto hs.tendsto_div_nhds_zero)

/-- With nonzero derivative on the positive integers, the common output
can dominate the larger input, even with prescribed divisibility of the gap. -/
theorem relative_collisions (h : ProductRule D) (hne : ∃ r, 0 < r ∧ D r ≠ 0)
    (hs : primeMass (fun p => D p / p) =o[atTop] (fun X : ℕ => (X:ℝ)))
    (m N : ℕ) (hm : 0 < m) (K : ℝ) :
    ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ K * (↑(c*(n+1)):ℝ) < |(D (c*n):ℝ)| ∧
      D (c*n) = D (c*(n+1)) := by
  obtain ⟨κ,hκ,hs'⟩ := linear_collisions h hne hs
  obtain ⟨B,hB⟩ := exists_nat_gt (K / κ)
  obtain ⟨n,c,hn,hc,hmc,hK,he⟩ := hs' m (max N B) hm
  have ht := (div_lt_iff₀ hκ).mp (hB.trans (Nat.cast_lt.mpr ((le_max_right N B).trans_lt hn)))
  rw [mul_comm] at ht
  exact ⟨n,c,(le_max_left _ _).trans_lt hn,hc,hmc,
    (mul_lt_mul_of_pos_right ht (by positivity)).trans hK,he⟩

/-- Consecutive factors can be taken arbitrarily large, even for the zero map. -/
theorem close_collisions_of_liminf (h : ProductRule D)
    (hs : SmallPrimeMass (fun p => D p / p))
    (m N : ℕ) (hm : 0 < m) :
    ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ D (c*n) = D (c*(n+1)) := by
  by_cases hne : ∃ r, 0 < r ∧ D r ≠ 0
  · obtain ⟨_,_,hmul⟩ := linear_collisions_of_liminf h hne hs
    obtain ⟨n,c,hn,hc,hmc,_,he⟩ := hmul m N hm
    exact ⟨n,c,hn,hc,hmc,he⟩
  push Not at hne
  exact ⟨N+1,m,by omega,hm,dvd_rfl,by rw [hne _ (by positivity),hne _ (by positivity)]⟩

theorem close_collisions (h : ProductRule D)
    (hs : primeMass (fun p => D p / p) =o[atTop] (fun X : ℕ => (X:ℝ)))
    (m N : ℕ) (hm : 0 < m) :
    ∃ n c : ℕ, N < n ∧ 0 < c ∧ m ∣ c ∧ D (c*n) = D (c*(n+1)) :=
  close_collisions_of_liminf h (.of_tendsto hs.tendsto_div_nhds_zero) m N hm

/-- Injectivity forces a linear lower bound at every sufficiently large cutoff. -/
theorem mass_lower_of_injOn (h : ProductRule D) (hi : Set.InjOn D (Set.Ioi 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c*X ≤ primeMass (fun p => D p / p) X := by
  by_contra! he
  obtain ⟨n,k,hn,hk,_,hEq⟩ := close_collisions_of_liminf h he 1 0 Nat.one_pos
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hk).ne
    (hi (Nat.mul_pos hk hn) (Nat.mul_pos hk (Nat.succ_pos _)) hEq)

/-- Theorem 4.1 for D on positive integers. -/
theorem collision (h : ProductRule D)
    (hs : primeMass (fun p => D p / p) =o[atTop] (fun X : ℕ => (X:ℝ))) :
    ∃ n c : ℕ, 0 < n ∧ 0 < c ∧ D (c*n) = D (c*(n+1)) := by
  obtain ⟨n,c,hn,hc,_,he⟩ := close_collisions h hs 1 0 Nat.one_pos
  exact ⟨n,c,hn,hc,he⟩

/-- Sublinear prime mass follows from a_p = o(p log p) along the primes.
The part before the cutoff contributes a single constant. -/
theorem primeMass_small
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop, p.Prime →
      |((L p).num : ℝ)| ≤ δ * log p * p) :
    primeMass L =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hl : 0 < log 4 := log_pos (by norm_num)
  let δ := ε / 2 / log 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P,hP⟩ := eventually_atTop.mp (h δ hδ)
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop (primeMass L P)).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_gt_atTop 0,ht] with X hX hx
  change primeMass L P / X < ε/2 at hx
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < X)] at hx
  rw [Real.norm_of_nonneg (primeMass_nonneg L X),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    primeMass L X ≤ ∑ p ∈ X.primesLE,
        ((if p ≤ P then |((L p).num:ℝ)| / p else 0) + δ * log p) := by
      refine sum_le_sum fun p hp => ?_
      have hpr := Nat.prime_of_mem_primesLE hp
      split_ifs with hle
      · exact le_add_of_nonneg_right (mul_nonneg hδ.le (log_nonneg (by exact_mod_cast hpr.pos)))
      · rw [zero_add,div_le_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
        exact hP p (by omega) hpr
    _ ≤ primeMass L P + δ * (log 4 * X) := by
      rw [sum_add_distrib,← sum_filter,← mul_sum,← Chebyshev.theta_eq_sum_primesLE_log]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
        (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) hδ.le)
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp',Nat.prime_of_mem_primesLE hp⟩
    _ ≤ ε*X := by
      rw [← mul_assoc,show δ * log 4 = ε/2 from div_mul_cancel₀ _ hl.ne']
      linarith only [hx]

theorem primeMass_of_linear
    (h : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → |((L p).num : ℝ)| ≤ C*p) :
    primeMass L =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  obtain ⟨C,hC⟩ := h
  refine primeMass_small fun δ hδ => ?_
  have hl : Tendsto (fun p : ℕ => log p) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC,hl.eventually (eventually_ge_atTop (C/δ))] with p hp he
  exact fun hpr => (hp hpr).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀' hδ).mp he) (Nat.cast_nonneg _))

/-- The pointwise O(p) corollary permits any finite set of exceptions. -/
theorem collision_of_linear (h : ProductRule D)
    (hb : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → |((D p / p).num : ℝ)| ≤ C*p) :
    ∃ n c : ℕ, 0 < n ∧ 0 < c ∧ D (c*n) = D (c*(n+1)) :=
  collision h (primeMass_of_linear hb)

end ArithmeticDerivative.Collision.Rational
