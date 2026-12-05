import AFTD.Prelude
import AFTD.Kb.Tcs.RectPartitions
import AFTD.Kb.Tcs.PartitionMinGap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# partitionMinGap_le_div

Topic: combinatorics   Node: 691064c59380

Provenance: helper lemma. arXiv:2612.01900 proof of Theorem 3.1

For natural numbers k and L with 2 ≤ k, and any λ ∈ rectPartitions k L, partitionMinGap k λ ≤ L / (k - 1).
-/

/-- The minimum gap of any partition in a k by L rectangle is at most ⌊L / (k - 1)⌋. -/
theorem partitionMinGap_le_div (k L : ℕ) (hk : 2 ≤ k) (lam : Fin k → ℕ) (hlam : lam ∈ rectPartitions k L) : partitionMinGap k lam ≤ L / (k - 1) := by
  have hk1pos : 0 < k - 1 := by omega
  have hlam' : (∀ i, lam i ≤ L) ∧ Antitone lam := by simpa [rectPartitions] using hlam
  have hbound := hlam'.1
  have hanti := hlam'.2
  let H : (Finset.univ : Finset (Fin (k - 1))).Nonempty := ⟨⟨0, hk1pos⟩, Finset.mem_univ _⟩
  have hmin_eq : partitionMinGap k lam =
      Finset.univ.inf' H (fun i : Fin (k - 1) => lam ⟨i.1, by omega⟩ - lam ⟨i.1 + 1, by omega⟩) := by
    simp only [partitionMinGap, dif_pos hk1pos]
  have hsum_le : (∑ i : Fin (k - 1), (lam ⟨i.1, by omega⟩ - lam ⟨i.1 + 1, by omega⟩)) ≤ L := by
    have hcast : (((∑ i : Fin (k - 1), (lam ⟨i.1, by omega⟩ - lam ⟨i.1 + 1, by omega⟩) : ℕ)) : ℤ)
        = ∑ i : Fin (k - 1), ((lam ⟨i.1, by omega⟩ : ℤ) - (lam ⟨i.1 + 1, by omega⟩ : ℤ)) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hle : lam ⟨i.1 + 1, by omega⟩ ≤ lam ⟨i.1, by omega⟩ := by
        apply hanti
        simp only [Fin.le_def]
        omega
      rw [Nat.cast_sub hle]
    have hsum_int : (∑ i : Fin (k - 1), ((lam ⟨i.1, by omega⟩ : ℤ) - (lam ⟨i.1 + 1, by omega⟩ : ℤ)))
        = (lam ⟨0, by omega⟩ : ℤ) - (lam ⟨k - 1, by omega⟩ : ℤ) := by
      let F : ℕ → ℤ := fun n => if h : n < k then (lam ⟨n, h⟩ : ℤ) else 0
      have hmain : (∑ i : Fin (k - 1), ((lam ⟨i.1, by omega⟩ : ℤ) - (lam ⟨i.1 + 1, by omega⟩ : ℤ)))
          = ∑ i ∈ Finset.range (k - 1), (F i - F (i + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun n => F n - F (n + 1)) (k - 1)]
        apply Finset.sum_congr rfl
        intro i _
        simp only [F]
        have hi1 : i.1 < k := by omega
        have hi2 : i.1 + 1 < k := by omega
        simp [hi1, hi2]
      rw [hmain, Finset.sum_range_sub']
      simp only [F]
      have h0 : 0 < k := by omega
      have hk1 : k - 1 < k := by omega
      simp [h0, hk1]
    have hle_int : (((∑ i : Fin (k - 1), (lam ⟨i.1, by omega⟩ - lam ⟨i.1 + 1, by omega⟩) : ℕ)) : ℤ) ≤ (L : ℤ) := by
      rw [hcast, hsum_int]
      have h0 : lam ⟨0, by omega⟩ ≤ L := hbound ⟨0, by omega⟩
      have hk1 : lam ⟨k - 1, by omega⟩ ≤ L := hbound ⟨k - 1, by omega⟩
      omega
    exact_mod_cast hle_int
  rw [hmin_eq]
  rw [Finset.inf'_le_iff]
  by_contra h
  push Not at h
  have hsum_ge : (k - 1) * (L / (k - 1) + 1) ≤ ∑ i : Fin (k - 1), (lam ⟨i.1, by omega⟩ - lam ⟨i.1 + 1, by omega⟩) := by
    have := Finset.sum_le_sum (f := fun _ => L / (k - 1) + 1)
      (g := fun (i : Fin (k - 1)) => lam ⟨i.1, by omega⟩ - lam ⟨i.1 + 1, by omega⟩)
      (fun (i : Fin (k - 1)) (_ : i ∈ Finset.univ) => by
        have hi' := h i (Finset.mem_univ i)
        omega)
    simpa using this
  have hdiv : L < (k - 1) * (L / (k - 1) + 1) := Nat.lt_mul_div_succ L hk1pos
  omega
