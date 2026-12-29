import AFTD.Prelude

/-!
# paired_cell_length_interval

Topic: graphs   Node: 1c2acb035370

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Filling integer intervals between tours with paths of two different scales.

For m cells with m at least S, allow either of two consecutive short sizes s_i,s_i+1 below S or either of S−1,S in each cell. Every integer between the sum of the short minima and mS is attainable.
-/

theorem paired_cell_length_interval (m S k : ℕ) (s : ℕ → ℕ)
    (hm : S ≤ m) (hs : ∀ i < m, s i + 1 < S)
    (hk : ∑ i ∈ Finset.range m, s i ≤ k) (hu : k ≤ m*S) :
    ∃ x : ℕ → ℕ, (∀ i < m, x i = s i ∨ x i = s i + 1 ∨ x i = S-1 ∨ x i = S) ∧
      ∑ i ∈ Finset.range m, x i = k := by
  let base (j i : ℕ) := if i < j then S - 1 else s i
  let total (j : ℕ) := ∑ i ∈ Finset.range m, base j i
  have zero : total 0 ≤ k := by simpa [total, base] using hk
  have cap : k ≤ total m + m := by
    calc
      k ≤ m * S := hu
      _ = ∑ _i ∈ Finset.range m, S := by simp
      _ ≤ ∑ i ∈ Finset.range m, (base m i + 1) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have lt := Finset.mem_range.mp hi
        simp only [base, if_pos lt]
        omega
      _ = total m + m := by simp [Finset.sum_add_distrib, total]
  have jump (j : ℕ) (hj : j < m) : total (j+1) ≤ total j + S := by
    calc
      total (j+1) ≤ ∑ i ∈ Finset.range m, (base j i + if i = j then S else 0) := by
        refine Finset.sum_le_sum ?_
        intro i _
        simp only [base]
        split_ifs <;> omega
      _ = total j + S := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range m) j (fun _ => S),
          if_pos (Finset.mem_range.mpr hj)]
  let J := (Finset.range (m+1)).filter fun j => total j ≤ k
  have ne : J.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), zero⟩⟩
  let j := J.max' ne
  have mem : j ∈ J := J.max'_mem ne
  obtain ⟨hmem, hj⟩ := Finset.mem_filter.mp mem
  have le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
  let d := k - total j
  have small : d ≤ m := by
    unfold d
    rcases le.eq_or_lt with e | lt
    · rw [e]
      omega
    · have large : k < total (j+1) := by
        by_contra! h
        have ha : j+1 ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩
        have : j+1 ≤ j := J.le_max' _ ha
        omega
      have := jump j lt
      omega
  have hf : (Finset.range m).filter (fun i => i < d) = Finset.range d := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  refine ⟨fun i => base j i + if i < d then 1 else 0, ?_, ?_⟩
  · intro i hi
    have := hs i hi
    simp only [base]
    split_ifs <;> omega
  · simp only [Finset.sum_add_distrib, Finset.sum_boole, hf, Finset.card_range, Nat.cast_id]
    change total j + (k - total j) = k
    exact Nat.add_sub_of_le hj
