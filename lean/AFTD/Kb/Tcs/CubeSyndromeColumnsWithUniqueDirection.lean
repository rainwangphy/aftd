import AFTD.Prelude
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound

/-!
# cube_syndrome_columns_with_unique_direction

Topic: combinatorics   Node: 4deb712320d6

Provenance: helper lemma. Proposed independent boundary retracts for odd-scale cube Čech complexes, OP-2862; arXiv:2212.05871 and arXiv:2309.06222 for context; experiment 48711.

If h is at least two and 2^h ≤ m+1, there is an m-column binary h-dimensional syndrome system in which every nonzero column occurs, no column is zero, and one designated nonzero column occurs exactly once.
-/

open OddCechLower

theorem cube_syndrome_columns_with_unique_direction (m h : ℕ) (hh : 2 ≤ h) (hc : 2^h ≤ m+1) :
    ∃ (cols : Fin m → (Fin h → ZMod 2)) (d : Fin m),
      (∀ i, cols i ≠ 0) ∧
      (∀ a : Fin h → ZMod 2, a ≠ 0 → ∃ i, cols i = a) ∧
      (∀ i, cols i = cols d → i = d) := by
  classical
  obtain ⟨c, hn, hs⟩ := exists_cols m h (by omega) hc
  let a : Fin h → ZMod 2 := fun j => if j.val = 0 then 1 else 0
  let b : Fin h → ZMod 2 := fun _ => 1
  have ha : a ≠ 0 := fun he => by simpa [a] using congrFun he ⟨0, by omega⟩
  have hb : b ≠ 0 := fun he => by simpa [b] using congrFun he ⟨0, by omega⟩
  have hba : b ≠ a := fun he => by simpa [a,b] using congrFun he ⟨1, by omega⟩
  obtain ⟨d, hd⟩ := hs a ha
  let cols (i : Fin m) := if i ≠ d ∧ c i = a then b else c i
  have hd' : cols d = a := by simp [cols,hd]
  refine ⟨cols, d, ?_, ?_, ?_⟩
  · intro i
    dsimp [cols]
    split_ifs
    · exact hb
    · exact hn i
  · intro z hz
    by_cases he : z = a
    · exact ⟨d, hd'.trans he.symm⟩
    · obtain ⟨i, hi⟩ := hs z hz
      exact ⟨i, by simp [cols,hi,he]⟩
  · intro i he
    by_contra hi
    rw [hd'] at he
    by_cases hc' : c i = a <;> simp_all [cols]
