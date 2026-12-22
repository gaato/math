module

public import ArithmeticDerivative.Pasten.Radical
public import NumberTheory.RadicalBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A height bound for the least norm

An input of the form log rad(abc) ≥ (1-η) log c gives an explicit
logarithmic estimate. The only use of an abc theorem is to supply
this hypothesis in the optional target.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten

open Real UniqueFactorizationMonoid

variable {a b k : ℕ} {η : ℝ}

theorem total_pos (ha : 0 < a) (hb : 0 < b) : 0 < total a b :=
  Nat.add_pos_right _ (D_pos (by omega : 1 < a+b))

theorem total_le (ha : 0 < a) (hb : 0 < b) :
    (total a b : ℝ) ≤ 2 * ↑(a+b : ℕ) * log ↑(a+b : ℕ) := by
  have bound (x : ℕ) (hx : 0 < x) (hl : x ≤ a+b) :
      (D x:ℝ) ≤ (x:ℝ) * log ↑(a+b : ℕ) :=
    (le_mul_of_one_le_left (by positivity) one_le_two_log_two).trans
      ((derivative_log_two x).trans (mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) (Nat.cast_le.mpr hl)) (Nat.cast_nonneg x)))
  rw [total,Nat.cast_add,Nat.cast_add]
  have he : (↑a:ℝ) + b = ↑(a+b : ℕ) := (Nat.cast_add _ _).symm
  linarith only [bound a ha (by omega),bound b hb (by omega),
    bound (a+b) (by omega) le_rfl,congrArg (fun x => x * log ↑(a+b : ℕ)) he]

theorem log_total (ha : 0 < a) (hb : 0 < b) :
    log (total a b) ≤ log ↑(a+b : ℕ) + log (2 * log ↑(a+b : ℕ)) := by
  have ht := total_pos ha hb
  have h := log_le_log (by positivity) (total_le ha hb)
  have hc : 1 < (↑(a+b : ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
  have hp := log_pos hc
  rwa [mul_comm 2,mul_assoc,log_mul (by positivity) (by positivity)] at h

private theorem gain {R H E k T A : ℝ}
    (hk : 0 < k) (hm' : T ≤ 2*R - (1-2*η)*H)
    (he : 2*k*(E+R) ≤ k*(2*A+T) + 6*H) :
    E ≤ A - (1/2-η)*H + 3*H/k := by
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add,mul_div_cancel₀ _ hk.ne']
  linarith only [he,mul_le_mul_of_nonneg_left hm' hk.le]

private theorem log_reduction {e R C T U k : ℕ} (he : 0 < e) (hr : 0 < R) (hc : 0 < C)
    (ht : 0 < T) (hu : 0 < U) (hk : 0 < k)
    (hU : log U ≤ 2*log R - (1-2*η)*log C)
    (h : (e*R)^(2*k) ≤ ((2*k.factorial*T)^2 * U)^k * C^6) :
    log e ≤ log (2*(k.factorial:ℝ)) + log T - (1/2-η)*log C + 3*log C/k := by
  have hf := Nat.factorial_pos k
  have h' : ((e:ℝ)*R)^(2*k) ≤ ((2*(k.factorial:ℝ)*T)^2 * (U:ℝ))^k * (C:ℝ)^6 := by
    exact_mod_cast h
  have he' := log_le_log (by positivity) h'
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity)] at he'
  push_cast at he'
  exact gain (by positivity) hU he'

/-- The logarithmic step needs only an upper bound for the square of
the chosen second prime, measured against the radical. -/
theorem energy_log_of_layout {x y z q : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (t : Layout a b x y z) (hx : 2 ∈ x.primeFactors) (hq : q ∈ y.primeFactors)
    (hk : 0 < k) (hη : 0 ≤ η) (hc : 1 ≤ log ↑(a+b : ℕ))
    (hu : 2*log q ≤ 2*log ↑(radical (a*b*(a+b)) : ℕ) - (1-2*η)*log ↑(a+b : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ 0 < e ∧ Small a b e ∧
      log e ≤ (1/2+η)*log ↑(a+b : ℕ) + 3*log ↑(a+b : ℕ)/k +
        log (4*(k.factorial:ℝ)*log ↑(a+b : ℕ)) := by
  have hq' := (Nat.prime_of_mem_primeFactors hq).pos
  obtain ⟨e,he,he',hs,hbnd⟩ := energy_radical_of_layout ha hb hab t hx hq le_rfl k
  refine ⟨e,he,he',hs,?_⟩
  have hf := Nat.factorial_pos k
  have hh : 0 < log ↑(a+b : ℕ) := by linarith
  rw [show 4*(k.factorial:ℝ)*log ↑(a+b : ℕ) =
      (2*(k.factorial:ℝ))*(2*log ↑(a+b : ℕ)) by ring,
    log_mul (by positivity) (by positivity)]
  rcases hbnd with hl|hl
  · have ht := log_le_log (by positivity) (show (e:ℝ)^2 ≤ total a b by exact_mod_cast hl)
    rw [log_pow,Nat.cast_ofNat] at ht
    have hf' : (1:ℝ) ≤ k.factorial := by exact_mod_cast hf
    have hk' : (0:ℝ) ≤ 3*log ↑(a+b : ℕ)/k := by positivity
    linarith only [ht,log_total ha hb,mul_nonneg hη hh.le,hk',
      log_nonneg (show 1 ≤ 2*(k.factorial:ℝ) by linarith),
      log_nonneg (show 1 ≤ 2*log ↑(a+b : ℕ) by linarith)]
  · have hu' : log ↑(q^2 : ℕ) ≤ 2*log ↑(radical (a*b*(a+b)) : ℕ) - (1-2*η)*log ↑(a+b : ℕ) := by
      rwa [Nat.cast_pow,log_pow,Nat.cast_ofNat]
    have hh' := log_reduction he' (Nat.radical_pos _) (by omega) (total_pos ha hb)
      (by positivity) hk hu' hl
    linarith only [hh',log_total ha hb]

/-- Retain the cutoff k to allow an arbitrary trade-off between the
factorial prefactor and the exponent 3/k. -/
theorem energy_log (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) (hk : 0 < k) (hη : 0 ≤ η)
    (hc : 1 ≤ log ↑(a+b : ℕ)) (hr : (1-η)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ 0 < e ∧ Small a b e ∧
      log e ≤ (1/2+η)*log ↑(a+b : ℕ) + 3*log ↑(a+b : ℕ)/k +
        log (4*(k.factorial:ℝ)*log ↑(a+b : ℕ)) := by
  obtain ⟨x,y,z,q,t,hx,hq,hl⟩ := anchors ha hb hab h
  apply energy_log_of_layout ha hb hab t hx hq hk hη hc
  have hq' := (Nat.prime_of_mem_primeFactors hq).pos
  have hh := log_le_log (by positivity : (0:ℝ) < ↑(q^2 : ℕ)) (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,max_def] at hh
  split at hh <;> linarith only [hr,hh,mul_nonneg hη (zero_le_one.trans hc)]

def cutoff (η : ℝ) : ℕ := ⌈3/η⌉₊

/-- A sufficient lower bound on log c to absorb the factorial and logarithm. -/
def threshold (η : ℝ) : ℝ :=
  max 1 (2 * log (8*((cutoff η).factorial:ℝ)/η) / η)

theorem prefactor {H : ℝ} (hη : 0 < η) (hH : threshold η ≤ H) :
    log (4*((cutoff η).factorial:ℝ)*H) < η*H := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hH
  rw [div_le_iff₀ hη] at h₂
  have hh : 0 < H := by linarith
  have hf := Nat.factorial_pos (cutoff η)
  rw [show 4*((cutoff η).factorial:ℝ)*H =
      (8*((cutoff η).factorial:ℝ)/η)*(η*H/2) by field_simp; ring,
    log_mul (by positivity) (by positivity)]
  linarith only [h₂,log_le_sub_one_of_pos (show 0 < η*H/2 by positivity)]

/-- Absorb the factorial and the logarithm at a threshold independent
of the chosen primes and of the radical loss. -/
theorem finish_transfer {e : ℕ} {δ ε : ℝ} (he : 0 < e) (hη : 0 < η)
    (heps : δ + 2*η ≤ ε) (hc : threshold η ≤ log ↑(a+b : ℕ))
    (h₄ : log e ≤ (1/2+δ)*log ↑(a+b : ℕ) + 3*log ↑(a+b : ℕ)/(cutoff η:ℝ) +
        log (4*((cutoff η).factorial:ℝ)*log ↑(a+b : ℕ))) :
    (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  have hk : 0 < cutoff η := Nat.ceil_pos.mpr (by positivity)
  have hh : 0 < log ↑(a+b : ℕ) := lt_of_lt_of_le zero_lt_one (max_le_iff.mp hc).1
  have hpos : 0 < (↑(a+b : ℕ):ℝ) := by
    by_contra! hn
    rw [hn.antisymm (Nat.cast_nonneg _),log_zero] at hh
    exact lt_irrefl _ hh
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  have hle : 3 ≤ (cutoff η:ℝ)*η := (div_le_iff₀ hη).mp (Nat.le_ceil (3/η))
  have h₅ : 3*log ↑(a+b : ℕ)/(cutoff η:ℝ) ≤ η*log ↑(a+b : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hle hh.le]
  linarith only [h₄,h₅,prefactor hη hc,mul_le_mul_of_nonneg_right heps hh.le]

/-- The loss δ in the radical bound may vary independently of the cutoff η. -/
theorem energy_transfer (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) {δ ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (heps : δ + 2*η ≤ ε)
    (hc : threshold η ≤ log ↑(a+b : ℕ))
    (hr : (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  have hk : 0 < cutoff η := Nat.ceil_pos.mpr (by positivity)
  have hl := (max_le_iff.mp hc).1
  obtain ⟨e,h₁,h₂,h₃,h₄⟩ := energy_log ha hb hab h hk hδ hl hr
  exact ⟨e,h₁,h₃,finish_transfer h₂ hη heps hc h₄⟩

/-- The square-root exponent with an explicit height hypothesis.
For each ε > 0 choose η at most ε / 3. -/
theorem energy_of_radical (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) {ε : ℝ} (hη : 0 < η) (heps : 3*η ≤ ε)
    (hc : threshold η ≤ log ↑(a+b : ℕ))
    (hr : (1-η)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  exact energy_transfer ha hb hab h hη.le hη (by linarith only [heps]) hc hr

def radicalLoss (ε : ℝ) := min (ε/3) (1/3)

def logThreshold (H : ℝ → ℝ) (ε : ℝ) : ℝ :=
  max (threshold (radicalLoss ε)) (H (radicalLoss ε))

/-- An explicit uniform bound for each positive exponent increment. -/
theorem energy_lt_of_radical_bound {H : ℝ → ℝ} (hr : NumberTheory.RadicalBound H)
    {ε : ℝ} (hε : 0 < ε) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h : Nonexceptional a b)
    (hc : logThreshold H ε ≤ log ↑(a+b : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  have hη : 0 < radicalLoss ε := lt_min (by positivity) (by norm_num)
  have hη' : radicalLoss ε < 1/2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have hl : 3*radicalLoss ε ≤ ε := by
    unfold radicalLoss
    linarith only [min_le_left (ε/3) ((1:ℝ)/3)]
  obtain ⟨hlow,hhigh⟩ := max_le_iff.mp hc
  refine energy_of_radical ha hb hab h hη hl hlow ?_
  exact hr hη hη' ha hb hab hhigh

/-- A strict real bound for the minimum is equivalent to a pointwise
bound for weights supported on the primes of the triple. Rounding up
handles integral and nonintegral cutoffs in the same way. -/
theorem energy_lt_iff (ha : 0 < a) (hb : 0 < b) {B : ℝ} :
    (∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧ (e:ℝ) < B) ↔
      ∃ f : ℕ → ℤ, (AdditiveAt a b f ∧ W a b f ≠ 0) ∧
        (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧ ∀ p, |(f p:ℝ)| < B := by
  classical
  constructor
  · rintro ⟨e,_,hs,he⟩
    obtain ⟨f,hf,had,hw,hsup⟩ := hs.supported ha hb
    refine ⟨f,⟨had,hw⟩,hsup,fun p => lt_of_le_of_lt ?_ he⟩
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (hf p)
  · rintro ⟨f,⟨had,hw⟩,_,hf⟩
    have hlt (p) : (f p).natAbs < ⌈B⌉₊ := by
      rw [Nat.lt_ceil]
      simpa only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] using hf p
    have hs : Small a b (⌈B⌉₊ - 1) :=
      ⟨f,fun p => Nat.le_sub_one_of_lt (hlt p),had,hw⟩
    have h : ∃ e, Small a b e := ⟨_,hs⟩
    have hc : 0 < ⌈B⌉₊ := (Nat.zero_le _).trans_lt (hlt 0)
    refine ⟨Nat.find h,by rw [energy,dite_eq_left h],Nat.find_spec h,Nat.lt_ceil.mp ?_⟩
    exact (Nat.find_min' h hs).trans_lt (Nat.sub_lt hc one_pos)

/-- Uniform in the nonnegative radical loss δ, even when it varies with the triple. -/
theorem transfer
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Nonexceptional a b →
      C ≤ log ↑(a+b : ℕ) → ∀ δ : ℝ, 0 ≤ δ →
      (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ) →
      ∃ f : ℕ → ℤ, AdditiveAt a b f ∧ W a b f ≠ 0 ∧
        (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
        ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ (1/2+δ+ε) := by
  refine ⟨threshold (ε/2),fun a b ha hb hab h hc δ hδ hr => ?_⟩
  rw [add_assoc]
  obtain ⟨f,⟨had,hw⟩,hsup,hf⟩ := (energy_lt_iff ha hb).mp
    (energy_transfer ha hb hab h hδ (half_pos hε) (ε := δ+ε) (by linarith) hc hr)
  exact ⟨f,had,hw,hsup,hf⟩

/-- Existence of actual integral weights, with a bound uniform in the prime. -/
theorem small_derivatives_of_radical_bound {H : ℝ → ℝ} (hr : NumberTheory.RadicalBound H)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Nonexceptional a b →
      C ≤ log ↑(a+b : ℕ) →
      ∃ f : ℕ → ℤ, AdditiveAt a b f ∧ W a b f ≠ 0 ∧
        (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
        ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  refine ⟨logThreshold H ε,fun a b ha hb hab h hc => ?_⟩
  obtain ⟨f,⟨had,hw⟩,hsup,hf⟩ := (energy_lt_iff ha hb).mp
    (energy_lt_of_radical_bound hr hε ha hb hab h hc)
  exact ⟨f,had,hw,hsup,hf⟩

/-- On rad(abc) ≥ c, the exponent 1/2 + ε follows by setting δ = 0. -/
theorem small_derivatives_of_large_radical (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Nonexceptional a b →
      C ≤ log ↑(a+b : ℕ) → a+b ≤ radical (a*b*(a+b)) →
      ∃ f : ℕ → ℤ, AdditiveAt a b f ∧ W a b f ≠ 0 ∧
        (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
        ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  obtain ⟨C,hC⟩ := transfer ε hε
  refine ⟨C,fun a b ha hb hab h hc hr => ?_⟩
  have hl : log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ) :=
    log_le_log (by positivity) (by exact_mod_cast hr)
  simpa using hC a b ha hb hab h hc 0 le_rfl (by simpa using hl)

/-- The asymptotic abc hypothesis suffices, without a specified threshold
function. Split ε equally between the radical loss and the transfer. -/
theorem small_derivatives_of_asymptotic_abc
    (habc : ∀ η : ℝ, 0 < η → ∃ H : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      H ≤ log ↑(a+b : ℕ) → (1-η)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Nonexceptional a b →
      C ≤ log ↑(a+b : ℕ) →
      ∃ f : ℕ → ℤ, AdditiveAt a b f ∧ W a b f ≠ 0 ∧
        (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
        ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) := by
  obtain ⟨C,hC⟩ := transfer (ε/2) (half_pos hε)
  obtain ⟨H,hH⟩ := habc (ε/2) (half_pos hε)
  refine ⟨max C H,fun a b ha hb hab h hc => ?_⟩
  obtain ⟨hc₁,hc₂⟩ := max_le_iff.mp hc
  have hw := hC a b ha hb hab h hc₁ (ε/2) (half_pos hε).le (hH a b ha hb hab hc₂)
  rwa [add_assoc,add_halves] at hw

end ArithmeticDerivative.Pasten
