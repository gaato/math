module

public import ArithmeticDerivative.Pasten.Neighbours

/-!
# Halving the loss from a radical bound

On the complement of the thin prime-power cases this follows from the
finite count alone. In full generality we give an equivalence to a
radical estimate on the two neighbours of odd prime powers. The
equivalence also holds after any restriction on the sum and radical.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten
open Real UniqueFactorizationMonoid

variable {a b q x j : ℕ} {δ ε η : ℝ}

/-- Use the second prime directly. An excess of η log c in its doubled
logarithm costs η/2 in the exponent. -/
theorem half_of_balance (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) (hδ : 0 ≤ δ) (hε : 0 < ε) (hη : 0 ≤ η)
    (hc : threshold (ε/2) ≤ log ↑(a+b : ℕ))
    (hr : (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ))
    (bal : ∀ x q j : ℕ, Neighbours x q j → max x (q^j) = a+b →
      radical x < q → (a = 1 ∨ b = 1) →
      log q ≤ log ↑(radical x : ℕ) + η*log ↑(a+b : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+η/2+ε) := by
  obtain ⟨x,y,z,q,t,hx,hq,he⟩ := chosen ha hb hab h
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq' := hqp.pos
  have hcl := (max_le_iff.mp hc).1
  have hq₂ : 2*log q ≤ log ↑(radical (a*b*(a+b)) : ℕ) + η*log ↑(a+b : ℕ) := by
    rcases le_or_gt (q^2) (radical (a*b*(a+b))) with hl|hl
    · have hv := log_le_log (by positivity : (0:ℝ) < ↑(q^2 : ℕ)) (Nat.cast_le.mpr hl)
      rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hv
      exact hv.trans (le_add_of_nonneg_right (mul_nonneg hη (zero_le_one.trans hcl)))
    obtain ⟨j,rfl,rfl,hj,hd⟩ := t.power_case ha hb h hx hq he hl
    obtain ⟨_,ht,hu⟩ := t.neighbours
    have hrx := Nat.radical_pos x
    have hj' := hj.2.2.1
    rw [t.prime_radical hqp (by omega),Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith only [bal x q j hj ht hd hu]
  let loss := δ/2+η/2
  have hu : 2*log q ≤ 2*log ↑(radical (a*b*(a+b)) : ℕ) - (1-2*loss)*log ↑(a+b : ℕ) := by
    dsimp [loss]
    linarith only [hq₂,hr]
  have hk : 0 < cutoff (ε/2) := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨e,he,hpos,hs,hle⟩ := energy_log_of_layout ha hb hab t hx hq hk
    (by unfold loss; positivity : 0 ≤ loss) hcl hu
  refine ⟨e,he,hs,?_⟩
  rw [show (1:ℝ)/2+δ/2+η/2+ε = 1/2+(loss+ε) by unfold loss; ring]
  exact finish_transfer hpos (half_pos hε) (by linarith) hc hle

/-- The pointwise implication with half the loss, including unit terms
except for the stated thin family. No global radical estimate enters. -/
theorem half_transfer (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : Nonexceptional a b) (hthin : ¬ Thin a b) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hc : threshold (ε/2) ≤ log ↑(a+b : ℕ))
    (hr : (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+ε) := by
  simpa only [zero_div,add_zero] using half_of_balance ha hb hab h hδ hε (η := 0)
    le_rfl hc hr (fun x q j hn hm hl hu => (hthin ⟨x,q,j,hn,hm,hl,hu⟩).elim)

/-- Select admissible triples by their sum and radical. -/
def SumsIn (S : ℕ → ℕ → Prop) : ℕ → ℕ → Prop :=
  fun a b => Nonexceptional a b ∧ S (a+b) (radical (a*b*(a+b)))

/-- The same selection on a unit triple with terms 1, x, q^j. -/
def NeighboursIn (S : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop :=
  fun x q j => Neighbours x q j ∧ S (max x (q^j)) (radical x * q)

/-- Uniform transfer on a family of primitive sums, with δ chosen per sum. -/
def HalfTransferFor (A : ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    A a b → C ≤ log ↑(a+b : ℕ) → ∀ δ : ℝ, 0 ≤ δ →
    (1-δ)*log ↑(a+b : ℕ) ≤ log ↑(radical (a*b*(a+b)) : ℕ) →
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+δ/2+ε)

/-- The desired uniform transfer for all admissible triples. -/
def HalfTransfer : Prop := HalfTransferFor Nonexceptional

/-- Uniformly over all exponents j ≥ 2 and odd primes q, each even
neighbour x of q^j should have radical at least q/max(x,q^j)^ε. -/
def NeighbourRadicalsFor (N : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x q j : ℕ, N x q j →
    C ≤ log ↑(max x (q^j) : ℕ) →
    log q ≤ log ↑(radical x : ℕ) + ε*log ↑(max x (q^j) : ℕ)

def NeighbourRadicals : Prop := NeighbourRadicalsFor Neighbours

variable {S : ℕ → ℕ → Prop}

theorem NeighbourRadicalsFor.half (h : NeighbourRadicalsFor (NeighboursIn S)) :
    HalfTransferFor (SumsIn S) := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  refine ⟨max C (threshold (ε/2/2)),fun a b ha hb hab h hc δ hδ hr => ?_⟩
  obtain ⟨hc,hc'⟩ := max_le_iff.mp hc
  rw [show (1:ℝ)/2+δ/2+ε = 1/2+δ/2+ε/2+ε/2 by ring]
  apply half_of_balance ha hb hab h.1 hδ (half_pos hε) hε.le hc' hr
  intro x q j hn he _ hu
  have t := hn.layout_of_unit he hu
  have hS := h.2
  rw [t.prime_radical hn.1 (by have := hn.2.2.1; omega)] at hS
  rw [← he]
  exact hC x q j ⟨hn,he ▸ hS⟩ (he ▸ hc)

private theorem log_exponent (hq : q.Prime) (hj : 2 ≤ j) {c : ℕ} (hc : q^j ≤ c) :
    2 * log q ≤ log c ∧ (j:ℝ) ≤ 2 * log c := by
  have hq' := hq.pos
  have hu := log_le_log (by positivity : (0:ℝ) < ↑(q^j : ℕ)) (Nat.cast_le.mpr hc)
  rw [Nat.cast_pow,log_pow] at hu
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hq.two_le : (2:ℝ) ≤ q)
  have hn := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq.one_lt.le)
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · exact (mul_le_mul_of_nonneg_right hj' hn).trans hu
  linarith only [hu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left one_le_two_log_two (Nat.cast_nonneg j)]

/-- The reverse direction tests the transfer at the actual radical loss
of the triple, rather than at a fixed positive loss. -/
theorem HalfTransferFor.neighbours (h : HalfTransferFor (SumsIn S)) :
    NeighbourRadicalsFor (NeighboursIn S) := by
  intro ε hε
  have heps : 0 < ε/4 := by positivity
  obtain ⟨C,hC⟩ := h (ε/4) heps
  refine ⟨max C (threshold (ε/4)),fun x q j hn hc => ?_⟩
  obtain ⟨hn,hS⟩ := hn
  obtain ⟨b,hb,hgood,t,he⟩ := hn.layout
  rw [he] at hc hS ⊢
  obtain ⟨hc,hth⟩ := max_le_iff.mp hc
  let H := log ↑(1+b : ℕ)
  have hH : 0 < H := zero_lt_one.trans_le (max_le_iff.mp hth).1
  obtain ⟨hq,_,hj,hxy⟩ := hn
  have hx := t.posX
  have hq' := hq.pos
  have hj' : 0 < j := by omega
  have hrx := Nat.radical_pos x
  by_cases hsmall : q ≤ radical x
  · exact (log_le_log (by positivity) (Nat.cast_le.mpr hsmall)).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le hH.le))
  have hlt : log ↑(radical x : ℕ) < log q := log_lt_log (by positivity)
    (Nat.cast_lt.mpr (lt_of_not_ge hsmall))
  have ⟨hqH,hjH⟩ := log_exponent hq hj (show q^j ≤ 1+b by omega)
  let R := log ↑(radical (1*b*(1+b)) : ℕ)
  have hr : R = log ↑(radical x : ℕ) + log q := by
    unfold R
    rw [t.prime_radical hq hj',Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hrH : R ≤ H := by unfold H; linarith only [hr,hlt,hqH]
  let δ := 1-R/H
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((div_le_one hH).mpr hrH)
  have heq : (1-δ)*H = R := by unfold δ; rw [sub_sub_cancel,mul_comm,mul_div_cancel₀ _ hH.ne']
  rw [← t.prime_radical hq hj'] at hS
  obtain ⟨e,_,hs,hu⟩ := hC 1 b one_pos hb (Nat.coprime_one_left _) ⟨hgood,hS⟩ hc δ hδ heq.le
  have he' : 0 < e := Nat.pos_of_ne_zero (fun hz => not_small_zero 1 b (hz ▸ hs))
  have ht := log_lt_log (by positivity : (0:ℝ) < e) hu
  rw [log_rpow (by positivity)] at ht
  have hlo : 1+b ≤ 2*x := by omega
  have hlow := log_le_log (by positivity : (0:ℝ) < ↑(1+b : ℕ)) (Nat.cast_le.mpr
    (hlo.trans (Nat.mul_le_mul_left _ (neighbour_lower one_pos hb t hq hs))))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity)
    (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hlow
  have hu' : log 2 + log j < ε/4*H := by
    rw [← log_mul (by positivity) (by positivity)]
    apply lt_of_le_of_lt _ (prefactor heps hth)
    apply log_le_log (by positivity)
    have hf : (1:ℝ) ≤ (cutoff (ε/4)).factorial := by exact_mod_cast Nat.factorial_pos _
    change (j:ℝ) ≤ 2*H at hjH
    change (2:ℝ)*j ≤ 4*((cutoff (ε/4)).factorial:ℝ)*H
    linarith only [hjH,mul_le_mul_of_nonneg_right hf hH.le]
  unfold H at *
  linarith only [heq,hr,hlow,ht,hu']

/-- Restricting both sides to the same pairs (c, R) preserves the equivalence. -/
theorem half_transfer_iff_on (S : ℕ → ℕ → Prop) :
    HalfTransferFor (SumsIn S) ↔ NeighbourRadicalsFor (NeighboursIn S) :=
  ⟨HalfTransferFor.neighbours,NeighbourRadicalsFor.half⟩

theorem sumsIn_all : SumsIn (fun _ _ => True) = Nonexceptional := by
  funext a b
  simp [SumsIn]

theorem neighboursIn_all : NeighboursIn (fun _ _ => True) = Neighbours := by
  funext x q j
  simp [NeighboursIn]

/-- Uniform half loss is equivalent to a bound involving only the
even neighbours of odd prime powers. Neither assertion is assumed. -/
theorem half_transfer_iff : HalfTransfer ↔ NeighbourRadicals := by
  simpa only [sumsIn_all,neighboursIn_all,HalfTransfer,NeighbourRadicals] using
    half_transfer_iff_on (fun _ _ => True)

theorem NeighbourRadicals.half (h : NeighbourRadicals) : HalfTransfer := half_transfer_iff.mpr h

theorem HalfTransfer.neighbours (h : HalfTransfer) : NeighbourRadicals := half_transfer_iff.mp h

end ArithmeticDerivative.Pasten
