module

public import NumberTheory.Distribution.Means
public import NumberTheory.Congruences

/-!
# Counting a simultaneous pair of divisibility tests
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Correlations
open Finset Distribution

variable {r s h m : ℕ}

theorem simultaneous_class (hr : 0 < r) (hs : 0 < s) (hh : r.gcd s ∣ h) :
    ∃ a, ∀ n : ℕ, (r ∣ n ∧ s ∣ n+h) ↔ n ≡ a [MOD r.lcm s] := by
  let g := r.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hgc := Nat.coprime_div_gcd_div_gcd hg
  have ht : 0 < s/g := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right r s)) hg
  obtain ⟨i,hi,he⟩ := linear_residue ht hgc.symm (h/g)
  have hv := (he i).mpr (Nat.mod_eq_of_lt hi)
  have hd : s ∣ r*i+h := by
    have hu := Nat.mul_dvd_mul_left g hv
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right r s),mul_add,Nat.mul_div_cancel' hh,
      ← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left r s),add_comm] at hu
    exact hu
  have ha := Nat.modEq_zero_iff_dvd.mpr (show r ∣ r*i from dvd_mul_right _ _)
  have hb := Nat.modEq_zero_iff_dvd.mpr hd
  refine ⟨r*i,fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm,← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans ha.symm,Nat.ModEq.add_right_cancel' h (h₂.trans hb.symm)⟩,
    fun ⟨h₁,h₂⟩ => ⟨h₁.trans ha,(h₂.add_right h).trans hb⟩⟩

theorem residue_count (hm : 0 < m) (a N : ℕ) :
    |total (fun n => bit (n ≡ a [MOD m])) N - (N:ℝ)/m| ≤ 1 := by
  let f (n : ℕ) := bit (n ≡ a [MOD m])
  have start (X : ℕ) : total f X = ∑ n ∈ range X, f (1+n) := by
    rw [total,show Ioc 0 X = Ico 1 (X+1) by ext; simp; omega,sum_Ico_eq_sum_range]
    simp
  let b := (a + (m-1)) % m
  have hba : 1+b ≡ a [MOD m] := by
    have ht : b ≡ a+(m-1) [MOD m] := by simp [b,Nat.ModEq]
    apply (ht.add_left 1).trans
    rw [show 1 + (a + (m-1)) = a+m by omega,Nat.ModEq]
    simp
  have full (k : ℕ) : total f (m*k) = k := by
    rw [start,blocks (fun n => f (1+n))]
    have he (j : ℕ) : (∑ i ∈ range m, f (1+(i+m*j))) = 1 := by
      have hb : b < m := Nat.mod_lt _ hm
      have hf (i : ℕ) (hi : i ∈ range m) : f (1+(i+m*j)) = if i = b then 1 else 0 := by
        have hiff : 1 + (i+m*j) ≡ a [MOD m] ↔ i = b := by
          have hr : 1 + (i+m*j) ≡ a [MOD m] ↔ i+m*j ≡ b [MOD m] :=
            ⟨fun h => Nat.ModEq.add_left_cancel' 1 (h.trans hba.symm),
              fun h => (h.add_left 1).trans hba⟩
          rw [hr,Nat.ModEq,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hi),
            Nat.mod_eq_of_lt hb]
        simp [f,bit,hiff]
      rw [sum_congr rfl hf,sum_ite_eq',ite_eq_left (mem_range.mpr hb)]
    simp [he]
  have hmono : Monotone (total f) := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (fun _ _ _ => bit_nonneg _)
  have lower := hmono (Nat.mul_div_le N m)
  have hu : N ≤ m*(N/m+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_lt N hm
    have := Nat.div_add_mod N m
    omega
  have upper := hmono hu
  rw [full] at lower upper
  have hl : (↑(N/m):ℝ) ≤ N/(m:ℝ) := Nat.cast_div_le
  have hh : (N:ℝ)/m ≤ ↑(N/m+1:ℕ) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hu
  change |total f N - (N:ℝ)/m| ≤ 1
  push_cast at upper hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Natural density for the compatible pair, zero for an incompatible pair. -/
def overlap (r s h : ℕ) : ℝ := bit (r.gcd s ∣ h) / (r.lcm s : ℝ)

theorem overlap_nonneg (r s h : ℕ) : 0 ≤ overlap r s h :=
  div_nonneg (bit_nonneg _) (Nat.cast_nonneg _)

theorem overlap_count (hr : 0 < r) (hs : 0 < s) (h N : ℕ) :
    |total (fun n => bit (r ∣ n) * bit (s ∣ n+h)) N - N * overlap r s h| ≤ 1 := by
  by_cases hd : r.gcd s ∣ h
  · obtain ⟨a,ha⟩ := simultaneous_class hr hs hd
    have he (n : ℕ) :
        bit (r ∣ n) * bit (s ∣ n+h) = bit (n ≡ a [MOD r.lcm s]) := by
      rw [← ha]
      by_cases hv : r ∣ n <;> simp [hv]
    simp_rw [he,overlap,bit_yes hd,← mul_div_assoc,mul_one]
    exact residue_count (Nat.lcm_pos hr hs) a N
  have he (n : ℕ) : bit (r ∣ n) * bit (s ∣ n+h) = 0 := by
    by_cases hv : r ∣ n
    · have hx : ¬s ∣ n+h := fun hh => hd ((Nat.dvd_add_right
        (dvd_trans (Nat.gcd_dvd_left r s) hv)).mp (dvd_trans (Nat.gcd_dvd_right r s) hh))
      simp [hx]
    simp [hv]
  simp [total,he,overlap,hd]

theorem overlap_le (hr : 0 < r) (hs : 0 < s) (h : ℕ) (hm : 0 < m)
    (hle : m ≤ r ∨ m ≤ s) : overlap r s h ≤ 1 / (m:ℝ) := by
  have hl := Nat.lcm_pos hr hs
  have ht : m ≤ r.lcm s := hle.elim
    (fun h => h.trans (Nat.le_of_dvd hl (Nat.dvd_lcm_left _ _)))
    (fun h => h.trans (Nat.le_of_dvd hl (Nat.dvd_lcm_right _ _)))
  exact div_le_div₀ zero_le_one (bit_le _) (by positivity) (by exact_mod_cast ht)

end NumberTheory.Correlations
