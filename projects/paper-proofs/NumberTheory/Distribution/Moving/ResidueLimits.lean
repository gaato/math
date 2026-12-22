module

public import NumberTheory.Distribution.Moving.Approximation
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence on sequences with settled residues

If a real sequence has a limit along every sequence tending to infinity
and eventually constant modulo each fixed integer, it can be approximated
on a tail by periodic sequences. In particular its arithmetic means
converge.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving

open Filter Topology Finset

def Settles (x : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ r, ∀ᶠ n in atTop, x n ≡ r [MOD b]

def ResidueLimits (f : ℕ → ℝ) : Prop :=
  ∀ x : ℕ → ℕ, Tendsto x atTop atTop → Settles x → ∃ c : ℝ, Tendsto (f ∘ x) atTop (𝓝 c)

theorem settle_subseq (x : ℕ → ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Settles (x ∘ φ) := by
  have hc : IsCompact {g : ℕ → ℕ | ∀ b, g b ∈ (Iic b : Finset ℕ)} :=
    isCompact_pi_infinite (fun b => (Finset.finite_toSet _).isCompact)
  let g := fun n b => x n % (b+1)
  obtain ⟨z,_,φ,hφ,h⟩ := hc.tendsto_subseq (x := g)
    (fun n b => mem_Iic.mpr (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))))
  refine ⟨φ,hφ,fun b hb => ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have he := tendsto_pi_nhds.mp h a
  rw [nhds_discrete,tendsto_pure] at he
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨x (φ n),he.mono fun i hi => Eq.trans hi hn.symm⟩

variable {f g : ℕ → ℝ}

theorem ResidueLimits.tail (hf : ResidueLimits f) {ε : ℝ} (he : 0 < ε) :
    ∃ b N : ℕ, 0 < b ∧ ∀ i j, N ≤ i → N ≤ j → i ≡ j [MOD b] → |f i - f j| ≤ ε := by
  by_contra! h
  choose x y hx hy hxy hdiff using fun n => h n.factorial n (Nat.factorial_pos n)
  obtain ⟨φ,hφ,hx'⟩ := settle_subseq x
  let z (n : ℕ) := if n % 2 = 0 then x (φ (n/2)) else y (φ (n/2))
  have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have ht := hφ.tendsto_atTop.comp hd
  have hz : Tendsto z atTop atTop := by
    apply tendsto_atTop_mono _ ht
    intro n
    unfold z
    split
    · exact hx _
    exact hy _
  have hs : Settles z := by
    intro b hb
    obtain ⟨r,hr⟩ := hx' b hb
    refine ⟨r,?_⟩
    filter_upwards [hd.eventually hr,ht.eventually (eventually_ge_atTop b)] with n hn hm
    unfold z
    split
    · exact hn
    exact ((hxy _).of_dvd (Nat.dvd_factorial hb hm)).symm.trans hn
  obtain ⟨c,hc⟩ := hf z hz hs
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq ε he
  have H := hN (2*N) (by omega) (2*N+1) (by omega)
  rw [Real.dist_eq] at H
  have h₀ : z (2*N) = x (φ N) := by unfold z; simp [show 2*N/2=N by omega]
  have h₁ : z (2*N+1) = y (φ N) := by
    unfold z
    rw [ite_eq_right (by omega),show (2*N+1)/2=N by omega]
  simp only [Function.comp_apply,h₀,h₁] at H
  exact (hdiff _).not_ge H.le

/-- Approximation by a periodic function with an arbitrarily small
uniform error after a finite initial segment. -/
theorem ResidueLimits.periodic (hf : ResidueLimits f) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ ∃ g : ℕ → ℝ, ∀ᶠ n in atTop, |f n - g (n%b)| ≤ ε := by
  obtain ⟨b,N,hb,h⟩ := hf.tail he
  refine ⟨b,hb,fun r => f (r+b*N),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  apply h _ _ hn
  · exact (Nat.le_mul_of_pos_left N hb).trans (Nat.le_add_left ..)
  simp [Nat.ModEq,Nat.add_mul_mod_self_left]

end NumberTheory.Distribution.Moving
