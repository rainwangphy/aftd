import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.ZeroMemPPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# op_2930_minimum_subtraction_set_converse_false

Topic: combinatorial_games   Node: 23d02f2c3c48

Provenance: formalization of a published result. Source: arXiv:2612.03786, Conjecture 4.2

It is not the case that for every positive integer n, every position set W ⊆ Fin n → ℕ containing 0, and every subtraction set S that is the minimum element (IsLeast) of subtraction_game_family W, the intersection of subtraction_diff S ((subtraction_diff W W)ᶜ) with W is equal to {0}.
-/

open scoped Pointwise

private def op_2930_minimum_subtraction_set_converse_false_vec : ℕ → (Fin 1 → ℕ) := fun k _ => k
private def op_2930_minimum_subtraction_set_converse_false_good (k : ℕ) : Prop := k % 5 = 0 ∨ k % 5 = 1
private def op_2930_minimum_subtraction_set_converse_false_W : Set (Fin 1 → ℕ) :=
  {x | op_2930_minimum_subtraction_set_converse_false_good (x 0)}
private def op_2930_minimum_subtraction_set_converse_false_S : Set (Fin 1 → ℕ) :=
  {op_2930_minimum_subtraction_set_converse_false_vec 2, op_2930_minimum_subtraction_set_converse_false_vec 3}

private lemma op_2930_minimum_subtraction_set_converse_false_vec_add (a b : ℕ) :
    op_2930_minimum_subtraction_set_converse_false_vec a + op_2930_minimum_subtraction_set_converse_false_vec b
      = op_2930_minimum_subtraction_set_converse_false_vec (a + b) := by
  funext i; rfl

private lemma op_2930_minimum_subtraction_set_converse_false_vec_apply (k : ℕ) :
    op_2930_minimum_subtraction_set_converse_false_vec k 0 = k := rfl

private lemma op_2930_minimum_subtraction_set_converse_false_eq_vec (x : Fin 1 → ℕ) :
    x = op_2930_minimum_subtraction_set_converse_false_vec (x 0) := by
  funext i; rw [Subsingleton.elim i 0]; rfl

private lemma op_2930_minimum_subtraction_set_converse_false_W_compl_eq :
    op_2930_minimum_subtraction_set_converse_false_Wᶜ
      = op_2930_minimum_subtraction_set_converse_false_W
        + op_2930_minimum_subtraction_set_converse_false_S := by
  ext x
  show x ∈ (op_2930_minimum_subtraction_set_converse_false_W)ᶜ ↔
    x ∈ op_2930_minimum_subtraction_set_converse_false_W + op_2930_minimum_subtraction_set_converse_false_S
  constructor
  · intro hx
    rw [Set.mem_compl_iff] at hx
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good] at hx
    have hmod : x 0 % 5 = 2 ∨ x 0 % 5 = 3 ∨ x 0 % 5 = 4 := by omega
    rw [Set.mem_add]
    rcases hmod with h | h | h
    · refine ⟨op_2930_minimum_subtraction_set_converse_false_vec (x 0 - 2), ?_,
        op_2930_minimum_subtraction_set_converse_false_vec 2, by simp [op_2930_minimum_subtraction_set_converse_false_S], ?_⟩
      · simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
          op_2930_minimum_subtraction_set_converse_false_good,
          op_2930_minimum_subtraction_set_converse_false_vec_apply]
        omega
      · rw [op_2930_minimum_subtraction_set_converse_false_eq_vec x,
          op_2930_minimum_subtraction_set_converse_false_vec_add]
        congr 1
        simp only [op_2930_minimum_subtraction_set_converse_false_vec_apply]
        omega
    · refine ⟨op_2930_minimum_subtraction_set_converse_false_vec (x 0 - 3), ?_,
        op_2930_minimum_subtraction_set_converse_false_vec 3, by simp [op_2930_minimum_subtraction_set_converse_false_S], ?_⟩
      · simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
          op_2930_minimum_subtraction_set_converse_false_good,
          op_2930_minimum_subtraction_set_converse_false_vec_apply]
        omega
      · rw [op_2930_minimum_subtraction_set_converse_false_eq_vec x,
          op_2930_minimum_subtraction_set_converse_false_vec_add]
        congr 1
        simp only [op_2930_minimum_subtraction_set_converse_false_vec_apply]
        omega
    · refine ⟨op_2930_minimum_subtraction_set_converse_false_vec (x 0 - 3), ?_,
        op_2930_minimum_subtraction_set_converse_false_vec 3, by simp [op_2930_minimum_subtraction_set_converse_false_S], ?_⟩
      · simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
          op_2930_minimum_subtraction_set_converse_false_good,
          op_2930_minimum_subtraction_set_converse_false_vec_apply]
        omega
      · rw [op_2930_minimum_subtraction_set_converse_false_eq_vec x,
          op_2930_minimum_subtraction_set_converse_false_vec_add]
        congr 1
        simp only [op_2930_minimum_subtraction_set_converse_false_vec_apply]
        omega
  · intro hx
    rw [Set.mem_compl_iff]
    rw [Set.mem_add] at hx
    obtain ⟨y, hy, s, hs, hsum⟩ := hx
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good] at hy
    simp only [op_2930_minimum_subtraction_set_converse_false_S, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good]
    have hsum0 : y 0 + s 0 = x 0 := by rw [← hsum]; rfl
    rcases hs with rfl | rfl
    · have hs0 : (op_2930_minimum_subtraction_set_converse_false_vec 2 : Fin 1 → ℕ) 0 = 2 := rfl
      rw [hs0] at hsum0
      rcases hy with hy | hy <;> omega
    · have hs0 : (op_2930_minimum_subtraction_set_converse_false_vec 3 : Fin 1 → ℕ) 0 = 3 := rfl
      rw [hs0] at hsum0
      rcases hy with hy | hy <;> omega

private lemma op_2930_minimum_subtraction_set_converse_false_vec_one_not_mem {T : Set (Fin 1 → ℕ)}
    (hTne : ∀ s ∈ T, s ≠ 0) (hTP : P_positions T = op_2930_minimum_subtraction_set_converse_false_W) :
    op_2930_minimum_subtraction_set_converse_false_vec 1 ∉ T := by
  intro h1T
  have h1P : op_2930_minimum_subtraction_set_converse_false_vec 1 ∈ P_positions T := by
    rw [hTP]
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good,
      op_2930_minimum_subtraction_set_converse_false_vec_apply]
    norm_num
  have h := (subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hTne
    (op_2930_minimum_subtraction_set_converse_false_vec 1)).mp h1P
  have h0 : (0 : Fin 1 → ℕ) ∉ P_positions T :=
    h 0 (op_2930_minimum_subtraction_set_converse_false_vec 1) h1T (by funext i; rfl)
  exact h0 (zero_mem_P_positions T)

private lemma op_2930_minimum_subtraction_set_converse_false_vec_four_not_mem {T : Set (Fin 1 → ℕ)}
    (hTne : ∀ s ∈ T, s ≠ 0) (hTP : P_positions T = op_2930_minimum_subtraction_set_converse_false_W) :
    op_2930_minimum_subtraction_set_converse_false_vec 4 ∉ T := by
  intro h4T
  have h5P : op_2930_minimum_subtraction_set_converse_false_vec 5 ∈ P_positions T := by
    rw [hTP]
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good,
      op_2930_minimum_subtraction_set_converse_false_vec_apply]
    norm_num
  have h := (subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hTne
    (op_2930_minimum_subtraction_set_converse_false_vec 5)).mp h5P
  have h1 : op_2930_minimum_subtraction_set_converse_false_vec 1 ∉ P_positions T :=
    h (op_2930_minimum_subtraction_set_converse_false_vec 1)
      (op_2930_minimum_subtraction_set_converse_false_vec 4) h4T
      (by rw [op_2930_minimum_subtraction_set_converse_false_vec_add])
  have h1P : op_2930_minimum_subtraction_set_converse_false_vec 1 ∈ P_positions T := by
    rw [hTP]
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good,
      op_2930_minimum_subtraction_set_converse_false_vec_apply]
    norm_num
  exact h1 h1P

private lemma op_2930_minimum_subtraction_set_converse_false_vec_two_mem_compl :
    op_2930_minimum_subtraction_set_converse_false_vec 2 ∈
      (subtraction_diff op_2930_minimum_subtraction_set_converse_false_W
        op_2930_minimum_subtraction_set_converse_false_W)ᶜ := by
  rw [Set.mem_compl_iff]
  intro hd
  obtain ⟨u, hu, v, hv, huv⟩ := hd
  simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
    op_2930_minimum_subtraction_set_converse_false_good] at hu hv
  have huv0 : u 0 = 2 + v 0 := by rw [huv]; rfl
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega

private lemma op_2930_minimum_subtraction_set_converse_false_vec_two_mem {T : Set (Fin 1 → ℕ)}
    (hTne : ∀ s ∈ T, s ≠ 0) (hTP : P_positions T = op_2930_minimum_subtraction_set_converse_false_W) :
    op_2930_minimum_subtraction_set_converse_false_vec 2 ∈ T := by
  have h2P : op_2930_minimum_subtraction_set_converse_false_vec 2 ∉ P_positions T := by
    rw [hTP]
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good,
      op_2930_minimum_subtraction_set_converse_false_vec_apply]
    norm_num
  have hnot := (subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hTne
    (op_2930_minimum_subtraction_set_converse_false_vec 2)).not.mp h2P
  push_neg at hnot
  obtain ⟨y, s, hsT, hsum, hyP⟩ := hnot
  rw [hTP] at hyP
  simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
    op_2930_minimum_subtraction_set_converse_false_good] at hyP
  have hsum0 : y 0 + s 0 = 2 := by
    have h := congrFun hsum 0
    rw [op_2930_minimum_subtraction_set_converse_false_vec_apply] at h
    exact h.symm
  rcases hyP with hyP | hyP
  · have hy0 : y 0 = 0 ∨ y 0 = 1 := by omega
    rcases hy0 with hy0 | hy0
    · have hs2 : s = op_2930_minimum_subtraction_set_converse_false_vec 2 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      rwa [hs2] at hsT
    · exfalso
      have hs1 : s = op_2930_minimum_subtraction_set_converse_false_vec 1 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      exact op_2930_minimum_subtraction_set_converse_false_vec_one_not_mem hTne hTP (hs1 ▸ hsT)
  · have hy0 : y 0 = 0 ∨ y 0 = 1 := by omega
    rcases hy0 with hy0 | hy0
    · have hs2 : s = op_2930_minimum_subtraction_set_converse_false_vec 2 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      rwa [hs2] at hsT
    · exfalso
      have hs1 : s = op_2930_minimum_subtraction_set_converse_false_vec 1 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      exact op_2930_minimum_subtraction_set_converse_false_vec_one_not_mem hTne hTP (hs1 ▸ hsT)

private lemma op_2930_minimum_subtraction_set_converse_false_vec_three_mem {T : Set (Fin 1 → ℕ)}
    (hTne : ∀ s ∈ T, s ≠ 0) (hTP : P_positions T = op_2930_minimum_subtraction_set_converse_false_W) :
    op_2930_minimum_subtraction_set_converse_false_vec 3 ∈ T := by
  have h4P : op_2930_minimum_subtraction_set_converse_false_vec 4 ∉ P_positions T := by
    rw [hTP]
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good,
      op_2930_minimum_subtraction_set_converse_false_vec_apply]
    norm_num
  have hnot := (subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hTne
    (op_2930_minimum_subtraction_set_converse_false_vec 4)).not.mp h4P
  push_neg at hnot
  obtain ⟨y, s, hsT, hsum, hyP⟩ := hnot
  rw [hTP] at hyP
  simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
    op_2930_minimum_subtraction_set_converse_false_good] at hyP
  have hsum0 : y 0 + s 0 = 4 := by
    have h := congrFun hsum 0
    rw [op_2930_minimum_subtraction_set_converse_false_vec_apply] at h
    exact h.symm
  rcases hyP with hyP | hyP
  · have hy0 : y 0 = 0 ∨ y 0 = 1 := by omega
    rcases hy0 with hy0 | hy0
    · exfalso
      have hs4 : s = op_2930_minimum_subtraction_set_converse_false_vec 4 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      exact op_2930_minimum_subtraction_set_converse_false_vec_four_not_mem hTne hTP (hs4 ▸ hsT)
    · have hs3 : s = op_2930_minimum_subtraction_set_converse_false_vec 3 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      rwa [hs3] at hsT
  · have hy0 : y 0 = 0 ∨ y 0 = 1 := by omega
    rcases hy0 with hy0 | hy0
    · exfalso
      have hs4 : s = op_2930_minimum_subtraction_set_converse_false_vec 4 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      exact op_2930_minimum_subtraction_set_converse_false_vec_four_not_mem hTne hTP (hs4 ▸ hsT)
    · have hs3 : s = op_2930_minimum_subtraction_set_converse_false_vec 3 := by
        rw [op_2930_minimum_subtraction_set_converse_false_eq_vec s]; congr 1; omega
      rwa [hs3] at hsT

private lemma op_2930_minimum_subtraction_set_converse_false_S_ne_zero :
    ∀ s ∈ op_2930_minimum_subtraction_set_converse_false_S, s ≠ 0 := by
  intro s hs
  simp only [op_2930_minimum_subtraction_set_converse_false_S, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · intro hzero
    have h := congrFun hzero 0
    simp [op_2930_minimum_subtraction_set_converse_false_vec] at h
  · intro hzero
    have h := congrFun hzero 0
    simp [op_2930_minimum_subtraction_set_converse_false_vec] at h

private lemma op_2930_minimum_subtraction_set_converse_false_S_isLeast :
    IsLeast (subtraction_game_family op_2930_minimum_subtraction_set_converse_false_W)
      op_2930_minimum_subtraction_set_converse_false_S := by
  refine ⟨⟨op_2930_minimum_subtraction_set_converse_false_S_ne_zero, ?_⟩, ?_⟩
  · exact (subtraction_P_positions_eq_iff_compl
      op_2930_minimum_subtraction_set_converse_false_S
      op_2930_minimum_subtraction_set_converse_false_S_ne_zero
      op_2930_minimum_subtraction_set_converse_false_W).mpr
      op_2930_minimum_subtraction_set_converse_false_W_compl_eq
  · intro T hT
    obtain ⟨hTne, hTP⟩ := hT
    intro s hs
    simp only [op_2930_minimum_subtraction_set_converse_false_S, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact op_2930_minimum_subtraction_set_converse_false_vec_two_mem hTne hTP
    · exact op_2930_minimum_subtraction_set_converse_false_vec_three_mem hTne hTP

/-- Conjecture 4.2 of arXiv:2612.03786 is false: a minimum subtraction set S in subtraction_game_family W need not satisfy (S - M) ∩ W = {0}. -/
theorem op_2930_minimum_subtraction_set_converse_false :
    ¬ (∀ (n : ℕ) (hn : 1 ≤ n) (W : Set (Fin n → ℕ)) (h0W : (0 : Fin n → ℕ) ∈ W)
        (S : Set (Fin n → ℕ)) (hS : IsLeast (subtraction_game_family W) S),
        subtraction_diff S ((subtraction_diff W W)ᶜ) ∩ W = {0}) := by
  intro h
  have h0W : (0 : Fin 1 → ℕ) ∈ op_2930_minimum_subtraction_set_converse_false_W := by
    simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
      op_2930_minimum_subtraction_set_converse_false_good]
    norm_num
  have hres := h 1 le_rfl op_2930_minimum_subtraction_set_converse_false_W h0W
    op_2930_minimum_subtraction_set_converse_false_S
    op_2930_minimum_subtraction_set_converse_false_S_isLeast
  have hmem : op_2930_minimum_subtraction_set_converse_false_vec 1 ∈
      subtraction_diff op_2930_minimum_subtraction_set_converse_false_S
        ((subtraction_diff op_2930_minimum_subtraction_set_converse_false_W
          op_2930_minimum_subtraction_set_converse_false_W)ᶜ)
        ∩ op_2930_minimum_subtraction_set_converse_false_W := by
    refine ⟨?_, ?_⟩
    · refine ⟨op_2930_minimum_subtraction_set_converse_false_vec 3, ?_,
        op_2930_minimum_subtraction_set_converse_false_vec 2,
        op_2930_minimum_subtraction_set_converse_false_vec_two_mem_compl, ?_⟩
      · simp [op_2930_minimum_subtraction_set_converse_false_S]
      · rw [op_2930_minimum_subtraction_set_converse_false_vec_add]
    · simp only [op_2930_minimum_subtraction_set_converse_false_W, Set.mem_ofPred_eq,
        op_2930_minimum_subtraction_set_converse_false_good,
        op_2930_minimum_subtraction_set_converse_false_vec_apply]
      norm_num
  rw [hres] at hmem
  rw [Set.mem_singleton_iff] at hmem
  have hne : op_2930_minimum_subtraction_set_converse_false_vec 1 ≠ (0 : Fin 1 → ℕ) := by
    intro hh
    have hc := congrFun hh 0
    simp [op_2930_minimum_subtraction_set_converse_false_vec] at hc
  exact hne hmem
