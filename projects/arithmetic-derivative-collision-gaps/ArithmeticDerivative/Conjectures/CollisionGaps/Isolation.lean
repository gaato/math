module

public import ArithmeticDerivative.Conjectures.CollisionRates.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A prime separated from all the other rates

The largest rate H is attained at p and all other primes have rates
at most C < H. Removing the common p-power from a collision leaves
at least one input with rate at most C, unless that input is one.
This gives a bound on the common p-power before taking any limits.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision

open Real Filter Topology

variable {d : ℕ → ℤ} {a b p q x : ℕ} {H C : ℝ}

/-- Only the prime p can reach the positive rate H. The constant C
also bounds the rates of products of all the other primes. -/
structure IsolatedRate (d : ℕ → ℤ) (p : ℕ) (H C : ℝ) : Prop where
  prime : p.Prime
  nonneg : 0 ≤ C
  lt : C < H
  at_prime : rate d p = H
  others : ∀ q : ℕ, q.Prime → q ≠ p → rate d q ≤ C

namespace IsolatedRate

theorem upper (s : IsolatedRate d p H C) (q : ℕ) (hq : q.Prime) : rate d q ≤ H := by
  by_cases e : q = p
  · exact e ▸ s.at_prime.le
  exact (s.others q hq e).trans s.lt.le

private theorem slope_bound (h : LeibnizZ d) (hx : 0 < x)
    (hc : ∀ q : ℕ, q.Prime → q ∣ x → rate d q ≤ C) :
    slope d x ≤ C * log x := by
  induction x using Nat.recOnMul with
  | zero => omega
  | one => simp [slope,h.one]
  | prime q hq =>
    rw [← rate_mul_log d hq.one_lt]
    exact mul_le_mul_of_nonneg_right (hc _ hq (dvd_refl _))
      (log_nonneg (by exact_mod_cast hq.one_le))
  | mul a b ha hb =>
    have ha' := Nat.pos_of_mul_pos_right hx
    have hb' := Nat.pos_of_mul_pos_left hx
    rw [h.slope_mul ha' hb',Nat.cast_mul,log_mul (by positivity) (by positivity),mul_add]
    exact add_le_add (ha ha' fun q hq hd => hc q hq (dvd_mul_of_dvd_left hd _))
      (hb hb' fun q hq hd => hc q hq (dvd_mul_of_dvd_right hd _))

theorem gap_loss (s : IsolatedRate d p H C) (h : LeibnizZ d)
    (ha : 0 < a) (hab : a < b) (he : d a = d b) :
    H * log b * ↑(b-a : ℕ) ≤ (H * log b - slope d b) * b := by
  have hb := ha.trans hab
  have h₁ := mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab.le)) (s.nonneg.trans s.lt.le)
  have h₂ := mul_le_mul_of_nonneg_right
    ((slope_bound h ha (fun q hq _ => s.upper q hq)).trans h₁) (Nat.cast_nonneg (α := ℝ) a)
  rw [slope,he,div_mul_cancel₀ _ (by positivity)] at h₂
  rw [Nat.cast_sub hab.le,sub_mul,slope,div_mul_cancel₀ _ (by positivity)]
  linarith only [h₂]

private theorem split_bound (s : IsolatedRate d p H C) (h : LeibnizZ d)
    {c : ℕ} (hc : 0 < c) (hx : 0 < x) (hd : c ∣ x) (ho : ¬ p ∣ x/c) :
    slope d x ≤ H * log c + C * (log x-log c) := by
  have hp := Nat.div_pos (Nat.le_of_dvd hx hd) hc
  have he := Nat.mul_div_cancel' hd
  have hl : log x - log c = log ↑(x/c : ℕ) := by
    have e := congrArg (fun t : ℕ => log t) he
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at e
    linarith only [e]
  have h₁ := h.slope_mul hc hp
  rw [he] at h₁
  rw [h₁,hl]
  exact add_le_add (slope_bound h hc (fun q hq _ => s.upper q hq))
    (slope_bound h hp (fun q hq hdq => s.others q hq (fun e => ho (e ▸ hdq))))

/-- One may take a = b to get the single-input estimate. -/
theorem prime_loss (s : IsolatedRate d p H C) (h : LeibnizZ d)
    (ha : 0 < a) (hab : a ≤ b) (he : d a = d b) :
    (H-C)*(log b-log ↑(ordProj[p] (a.gcd b) : ℕ)) ≤ H*log b-slope d b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hb := ha.trans_le hab
  let c : ℕ := ordProj[p] (a.gcd b)
  have hc : 0 < c := Nat.ordProj_pos _ _
  have hd : c ∣ a.gcd b := Nat.ordProj_dvd _ _
  have hd₁ := hd.trans (Nat.gcd_dvd_left ..)
  have hd₂ := hd.trans (Nat.gcd_dvd_right ..)
  have hl := log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)
  have upper : slope d b ≤ H*log c + C*(log b-log c) := by
    by_cases ho : p ∣ b / c
    · have hn : ¬p ∣ a / c := by
        intro h₂
        apply Nat.not_dvd_ordCompl s.prime hg.ne'
        exact (Nat.dvd_div_iff_mul_dvd hd).mpr (Nat.dvd_gcd
          ((Nat.dvd_div_iff_mul_dvd hd₁).mp h₂) ((Nat.dvd_div_iff_mul_dvd hd₂).mp ho))
      rcases le_total 0 (d b) with hd' | hd'
      · have hs : slope d b ≤ slope d a := by
          rw [slope,slope,he]
          exact div_le_div_of_nonneg_left (by exact_mod_cast hd') (by positivity)
            (by exact_mod_cast hab)
        exact (hs.trans (s.split_bound h hc ha hd₁ hn)).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) s.nonneg) _)
      have hs : slope d b ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd') (by positivity)
      have hlc := log_le_log (Nat.cast_pos.mpr hc) (Nat.cast_le.mpr (Nat.le_of_dvd hb hd₂))
      exact hs.trans (add_nonneg (mul_nonneg (s.nonneg.trans s.lt.le)
        (log_nonneg (by exact_mod_cast hc))) (mul_nonneg s.nonneg (sub_nonneg.mpr hlc)))
    exact s.split_bound h hc hb hd₂ ho
  unfold c at upper
  linarith only [upper]

/-- A finite bound on the common p-power and the gap, valid for
signed integer-valued product rules. -/
theorem gap_sandwich (s : IsolatedRate d p H C) (h : LeibnizZ d)
    (ha : 0 < a) (hab : a < b) (he : d a = d b) :
    (b:ℝ)^(1-(H-rate d b)/(H-C)) ≤ ↑(ordProj[p] (a.gcd b) : ℕ) ∧
    ordProj[p] (a.gcd b) ≤ a.gcd b ∧ a.gcd b ≤ b-a ∧
    (↑(b-a : ℕ):ℝ) ≤ (H-rate d b)/H*b := by
  have hb : 1 < b := by omega
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hl := log_pos (show (1:ℝ) < b by exact_mod_cast hb)
  have ht := s.nonneg.trans_lt s.lt
  have hd : H*log b-slope d b = (H-rate d b)*log b := by
    rw [sub_mul,rate_mul_log d hb]
  refine ⟨?_,Nat.ordProj_le p hg.ne',Nat.le_of_dvd (Nat.sub_pos_of_lt hab)
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)),?_⟩
  · have h₁ := s.prime_loss h ha hab.le he
    rw [hd] at h₁
    rw [rpow_def_of_pos (by positivity),← le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.ordProj_pos _ _)),mul_sub,mul_one,
      ← mul_div_assoc,sub_le_comm,le_div_iff₀' (sub_pos.mpr s.lt)]
    linarith only [h₁]
  have h₁ := s.gap_loss h ha hab he
  rw [hd] at h₁
  apply (mul_le_mul_iff_right₀ (mul_pos ht hl)).mp
  exact h₁.trans_eq (by field_simp)

/-- At the top rate the difference is sublinear but exceeds every
fixed smaller power of the larger input. The same exponent is
forced even for the common p-power. -/
theorem gap_limits (s : IsolatedRate d p H C) (h : LeibnizZ d)
    {u v : ℕ → ℕ} (he : ∀ᶠ i in atTop, 0 < u i ∧ u i < v i ∧ d (u i) = d (v i))
    (hr : Tendsto (fun i => rate d (v i)) atTop (𝓝 H)) :
    Tendsto (fun i => (↑(v i-u i : ℕ):ℝ)/v i) atTop (𝓝 0) ∧
    ∀ z : ℕ → ℕ, (∀ᶠ i in atTop, ordProj[p] ((u i).gcd (v i)) ≤ z i ∧ z i ≤ v i) →
      Tendsto (fun i => log (z i) / log (v i)) atTop (𝓝 1) := by
  constructor
  · have ht : Tendsto (fun i => (H-rate d (v i))/H) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := H)).sub hr).div_const H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun i => by positivity) ?_
    filter_upwards [he] with i hi
    have hb := hi.1.trans hi.2.1
    exact (div_le_iff₀ (by positivity : (0:ℝ) < v i)).mpr
      (s.gap_sandwich h hi.1 hi.2.1 hi.2.2).2.2.2
  intro z hz
  have ht : Tendsto (fun i => 1-(H-rate d (v i))/(H-C)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (((tendsto_const_nhds (x := H)).sub hr).div_const (H-C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [he,hz] with i hi hzi
    have hb : 1 < v i := lt_of_le_of_lt hi.1 hi.2.1
    have hl := log_pos (show (1:ℝ) < v i by exact_mod_cast hb)
    have hp := (s.gap_sandwich h hi.1 hi.2.1 hi.2.2).1.trans (Nat.cast_le.mpr hzi.1)
    have l := log_le_log (by positivity) hp
    rw [log_rpow (by positivity)] at l
    exact (le_div_iff₀ hl).mpr l
  filter_upwards [he,hz] with i hi hzi
  have hb : 1 < v i := lt_of_le_of_lt hi.1 hi.2.1
  have hl := log_pos (show (1:ℝ) < v i by exact_mod_cast hb)
  have hp := (Nat.ordProj_pos _ _).trans_le hzi.1
  exact (div_le_one hl).mpr (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hzi.2))

end IsolatedRate

/-- Distinct primes cannot tie at a nonzero rate. Clearing the
denominators of two equal rates would give equal positive prime powers. -/
theorem prime_eq_of_rate_eq (hp : p.Prime) (hq : q.Prime)
    (hr : rate d p ≠ 0) (he : rate d p = rate d q) : p = q := by
  have hp' := hp.pos
  have hq' := hq.pos
  have hlp := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hlq := log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)
  let m : ℤ := d q * p
  let n : ℤ := d p * q
  have hm : m ≠ 0 := mul_ne_zero (by
    intro e
    exact hr (by rw [he,rate,e]; simp)) (by positivity)
  have hl : (m:ℝ) * log p = (n:ℝ) * log q := by
    unfold rate at he
    field_simp at he
    unfold m n
    push_cast
    linarith only [he]
  have hpow : (p:ℝ)^m.natAbs = (q:ℝ)^n.natAbs := by
    apply log_injOn_pos (show 0 < _ by positivity) (show 0 < _ by positivity)
    rw [log_pow,log_pow]
    simpa [abs_mul,abs_of_pos hlp,abs_of_pos hlq] using congrArg abs hl
  have hn : p^m.natAbs = q^n.natAbs := by exact_mod_cast hpow
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  apply hp.dvd_of_dvd_pow (n := n.natAbs)
  rw [← hn]
  exact dvd_pow_self _ (Int.natAbs_ne_zero.mpr hm)

/-- It suffices for one positive prime rate to exceed a uniform
upper bound for the tail. The largest rate is then attained at one
prime and separated from every other one. -/
theorem exists_isolatedRate (hq : q.Prime) (hc : 0 ≤ C) (hr : C < rate d q)
    (ht : ∀ᶠ n : ℕ in atTop, n.Prime → rate d n ≤ C) :
    ∃ p K, IsolatedRate d p (rate d p) K := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  let S := insert q ((Finset.range N).filter Nat.Prime)
  have hqS : q ∈ S := Finset.mem_insert_self _ _
  have hs (n : ℕ) (hn : n ∈ S) : n.Prime := by
    rcases Finset.mem_insert.mp hn with rfl | h
    · exact hq
    exact (Finset.mem_filter.mp h).2
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image S (rate d) ⟨q,hqS⟩
  have hcp := hr.trans_le (hmax q hqS)
  let T := insert C ((S.erase p).image (rate d))
  have hct : C ∈ T := Finset.mem_insert_self _ _
  obtain ⟨K,hK,hKmax⟩ := Finset.exists_max_image T id ⟨C,hct⟩
  refine ⟨p,K,hs _ hp,hc.trans (hKmax _ hct),?_,rfl,?_⟩
  · rcases Finset.mem_insert.mp hK with rfl | h
    · exact hcp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
    exact lt_of_le_of_ne (hmax z hz) fun he =>
      hne (prime_eq_of_rate_eq (hs _ hp) (hs _ hz) (hc.trans_lt hcp).ne' he.symm).symm
  intro z hz hne
  rcases lt_or_ge z N with h | h
  · have hzS : z ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hz⟩)
    exact hKmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨hne,hzS⟩)))
  exact (hN z h hz).trans (hKmax _ hct)

/-- In particular a linear upper bound on the prime values suffices.
Negative values at other primes are allowed. -/
theorem isolatedRate_of_linear (hq : q.Prime) (hd : 0 < d q)
    (M : ℝ) (hm : ∀ n : ℕ, n.Prime → (d n : ℝ) ≤ M*n) :
    ∃ p K, IsolatedRate d p (rate d p) K := by
  have hq' := hq.pos
  have hpos : 0 < rate d q := by
    have := log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)
    unfold rate
    positivity
  have hc := half_pos hpos
  apply exists_isolatedRate hq hc.le (half_lt_self hpos)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (M / (rate d q / 2)))] with n hn hp
  have hn' := hp.pos
  rw [rate,div_le_iff₀ (log_pos (show (1:ℝ) < n by exact_mod_cast hp.one_lt))]
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (hm n hp)).trans
    ((div_le_iff₀' hc).mp hn)

/-- Positive maximum and forced gap sizes under a linear upper bound on
prime values. No prior limit of the gap or of the input ratio is needed. -/
theorem LeibnizZ.linear_gap_limits (h : LeibnizZ d) (hq : q.Prime) (hd : 0 < d q)
    (M : ℝ) (hm : ∀ n : ℕ, n.Prime → (d n : ℝ) ≤ M*n) :
    ∃ p : ℕ, p.Prime ∧ 0 < rate d p ∧ (∀ n : ℕ, 1 < n → rate d n ≤ rate d p) ∧
      ∀ u v : ℕ → ℕ, (∀ i, 0 < u i ∧ u i < v i ∧ d (u i) = d (v i)) →
        Tendsto (fun i => rate d (v i)) atTop (𝓝 (rate d p)) →
        Tendsto (fun i => (↑(v i-u i : ℕ):ℝ)/v i) atTop (𝓝 0) ∧
        Tendsto (fun i => log ↑(ordProj[p] ((u i).gcd (v i)) : ℕ) / log (v i)) atTop (𝓝 1) ∧
        Tendsto (fun i => log ↑(v i-u i : ℕ) / log (v i)) atTop (𝓝 1) := by
  obtain ⟨p,K,s⟩ := isolatedRate_of_linear hq hd M hm
  refine ⟨p,s.prime,s.nonneg.trans_lt s.lt,fun n hn => (h.rate_mem hn).2 _ s.upper,?_⟩
  intro u v he hr
  obtain ⟨ht,hl⟩ := s.gap_limits h (Eventually.of_forall he) hr
  have hdv (i) : ordProj[p] ((u i).gcd (v i)) ≤ v i-u i :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (he i).2.1) ((Nat.ordProj_dvd _ _).trans
      (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)))
  exact ⟨ht,hl _ (Eventually.of_forall fun i => ⟨le_rfl,(hdv i).trans (Nat.sub_le ..)⟩),
    hl _ (Eventually.of_forall fun i => ⟨hdv i,Nat.sub_le ..⟩)⟩

end ArithmeticDerivative.Collision
