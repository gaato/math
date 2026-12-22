module

public import NumberTheory.Distribution.PrimeArcs.Valuations
import Mathlib.Tactic.Positivity

/-!
# Reindexing finite residue averages
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.PrimeArcs

open Finset
variable {P N p e d : ℕ} {f g : ℕ → ℝ}

theorem avg_nonneg (hf : ∀ n, 0 ≤ f n) : 0 ≤ avg P f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (by positivity)

theorem avg_sub (P : ℕ) (f g : ℕ → ℝ) :
    avg P (fun n => f n - g n) = avg P f - avg P g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_congr (h : ∀ n, f n = g n) : avg P f = avg P g :=
  congrArg (avg P) (funext h)

theorem avg_comm (P N : ℕ) (F : ℕ → ℕ → ℝ) :
    avg P (fun i => avg N (F i)) = avg N (fun j => avg P (fun i => F i j)) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem avg_reindex (hP : 0 < P) (u : ℕ → ℕ)
    (hu : ∀ i < P, ∀ j < P, u i ≡ u j [MOD P] → i = j)
    (hf : ∀ {i j}, i ≡ j [MOD P] → f i = f j) :
    avg P (fun n => f (u n)) = avg P f := by
  let v := fun i => u i % P
  have hv : Set.InjOn v ↑(range P) :=
    fun i hi j hj he => hu i (mem_range.mp hi) j (mem_range.mp hj) he
  have he : (range P).image v = range P := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hv).ge
    intro r hr
    obtain ⟨n,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hP)
  have h : (∑ n ∈ range P, f (v n)) = ∑ i ∈ range P, f i := by
    rw [← sum_image hv,he]
  rw [avg,avg,← h]
  exact congrArg (· / (P:ℝ)) (sum_congr rfl fun i _ => hf (Nat.mod_modEq _ _).symm)

theorem avg_affine (hP : 0 < P) (hd : P.Coprime d)
    (hf : ∀ {i j}, i ≡ j [MOD P] → f i = f j) (b : ℕ) :
    avg P (fun n => f (d*n+b)) = avg P f :=
  avg_reindex hP (fun i => d*i+b)
    (fun _ hi _ hj h => ((h.add_right_cancel' b).cancel_left_of_coprime hd).eq_of_lt_of_lt hi hj) hf

theorem avg_translate (hP : 0 < P) (hf : ∀ {i j}, i ≡ j [MOD P] → f i = f j) (b : ℕ) :
    avg P (fun n => f (n+b)) = avg P f := by
  simpa only [one_mul] using avg_affine hP (Nat.coprime_one_right _) hf b

/-- Compare a function with a reflected one, shifting by two residues.
The choice corresponds to interchanging the pairs (0,1) and (1,2). -/
theorem avg_reflect (hP : 0 < P) (hf : ∀ {i j}, i ≡ j [MOD P] → f i = f j)
    (h : ∀ i j, P ∣ i+j+2 → f i = g j) :
    avg P f = avg P g := by
  let u := fun i => 2*P-(i+2)
  have hu (i) (hi : i < P) : u i + (i+2) = 2*P := by unfold u; omega
  have hinj : ∀ i < P, ∀ j < P, u i ≡ u j [MOD P] → i = j := by
    intro i hi j hj he
    have h' : u i + (i+2) ≡ u j + (j+2) [MOD P] := by rw [hu i hi,hu j hj]
    exact ((he.add_left_cancel h').add_right_cancel' 2).eq_of_lt_of_lt hi hj
  rw [← avg_reindex hP u hinj hf,avg,avg]
  refine congrArg (· / (P:ℝ)) (sum_congr rfl fun i hi => h _ i ?_)
  rw [add_assoc,hu _ (mem_range.mp hi)]
  exact dvd_mul_left ..

theorem cap_reflect {i j : ℕ} (h : p^e ∣ i+j) : cap e p i = cap e p j := by
  have hu {a b : ℕ} (hab : p^e ∣ a+b) : cap e p a ≤ cap e p b := by
    apply (le_cap (cap_le ..)).mpr
    exact (Nat.dvd_add_iff_right (cap_dvd ..)).mpr ((Nat.pow_dvd_pow _ (cap_le ..)).trans hab)
  exact le_antisymm (hu h) (hu (by rw [add_comm]; exact h))

theorem avg_cap (hp : 0 < p) (hd : p.Coprime d) (he : e ≤ N) (g : ℕ → ℝ) (b : ℕ) :
    avg (p^N) (fun n => g (cap e p (d*n+b))) = avg (p^N) (fun n => g (cap e p n)) :=
  avg_affine (pow_pos hp _) (hd.pow_left _) (f := fun n => g (cap e p n))
    (fun h => congrArg g (cap_mod (h.of_dvd (Nat.pow_dvd_pow _ he)))) b

end NumberTheory.Distribution.PrimeArcs
