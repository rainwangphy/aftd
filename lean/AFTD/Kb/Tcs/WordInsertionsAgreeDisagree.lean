import AFTD.Prelude
import AFTD.Kb.Tcs.WordEquationBaseW
import AFTD.Kb.Tcs.GapIndexInI
import AFTD.Kb.Tcs.GapIndexInJ
import AFTD.Kb.Tcs.WordInsertGaps
import AFTD.Kb.Tcs.WordMorphF
import AFTD.Kb.Tcs.WordInsertGapsLoop

/-!
# word_insertions_agree_disagree

Topic: combinatorics   Node: ee474b8d1c90

Provenance: formalization of a published result. Source: arXiv:2612.14075, Lemma 3.3

For every word t over {0, 1}, the words obtained by symmetrically inserting words into the 72-letter base word W satisfy P_I(u, v) ≠ P_J(u, v) for (u, v) = (F(t), t), and P_I(u, v) = P_J(u, v) for (u, v) in {(t, t), (t, F(t)), (F(F(t)), t)}, where F(t) = txtyt.
-/

def word_insertions_agree_disagree_interleave {α : Type*} (t : List α) : List α → List α
  | [] => t
  | c :: cs => t ++ [c] ++ word_insertions_agree_disagree_interleave t cs

lemma word_insertions_agree_disagree_interleave_cons {α : Type*} (t : List α) (u : List α) (c : α) (rest : List α) :
    word_insertions_agree_disagree_interleave t (u ++ c :: rest) =
      word_insertions_agree_disagree_interleave t u ++ [c] ++ word_insertions_agree_disagree_interleave t rest := by
  induction u with
  | nil =>
    simp only [List.nil_append, word_insertions_agree_disagree_interleave, List.append_assoc]
  | cons x xs ih =>
    simp only [List.cons_append, word_insertions_agree_disagree_interleave]
    rw [ih]
    simp only [List.append_assoc]

lemma word_insertions_agree_disagree_interleave_loop {α : Type*} (t : List α) (cond : ℕ → Bool) (u v : List α) (i : ℕ) (w : List α) :
    word_insertions_agree_disagree_interleave t (word_insert_gaps_loop cond u v i w) =
      word_insert_gaps_loop cond (word_insertions_agree_disagree_interleave t u) (word_insertions_agree_disagree_interleave t v) i w := by
  induction w generalizing i with
  | nil =>
    simp only [word_insert_gaps_loop]
    split <;> rfl
  | cons c cs ih =>
    simp only [word_insert_gaps_loop]
    have h : (if cond i = true then u else v) ++ [c] ++ word_insert_gaps_loop cond u v (i + 1) cs =
             (if cond i = true then u else v) ++ c :: word_insert_gaps_loop cond u v (i + 1) cs := by
      rw [List.append_assoc]
      rfl
    rw [h, word_insertions_agree_disagree_interleave_cons, ih]
    split <;> rfl

lemma word_insertions_agree_disagree_interleave_gaps {α : Type*} (t : List α) (cond : ℕ → Bool) (u v : List α) (w : List α) :
    word_insertions_agree_disagree_interleave t (word_insert_gaps cond u v w) =
      word_insert_gaps cond (word_insertions_agree_disagree_interleave t u) (word_insertions_agree_disagree_interleave t v) w := by
  unfold word_insert_gaps
  exact word_insertions_agree_disagree_interleave_loop t cond u v 0 w

lemma word_insertions_agree_disagree_interleave_eps (t : List (Fin 2)) :
    word_insertions_agree_disagree_interleave t [] = t := rfl

lemma word_insertions_agree_disagree_interleave_A (t : List (Fin 2)) :
    word_insertions_agree_disagree_interleave t (word_morph_F []) = word_morph_F t := by
  dsimp [word_morph_F, word_insertions_agree_disagree_interleave]
  simp only [List.append_assoc]

lemma word_insertions_agree_disagree_interleave_B (t : List (Fin 2)) :
    word_insertions_agree_disagree_interleave t (word_morph_F (word_morph_F [])) =
      word_morph_F (word_morph_F t) := by
  dsimp [word_morph_F, word_insertions_agree_disagree_interleave]
  simp only [List.append_assoc]

lemma word_insertions_agree_disagree_same_loop {α : Type*} (cond1 cond2 : ℕ → Bool) (t : List α) (i : ℕ) (w : List α) :
    word_insert_gaps_loop cond1 t t i w = word_insert_gaps_loop cond2 t t i w := by
  induction w generalizing i with
  | nil =>
    simp only [word_insert_gaps_loop]
    split <;> split <;> rfl
  | cons c cs ih =>
    simp only [word_insert_gaps_loop]
    have h1 : (if cond1 i then t else t) = t := by split <;> rfl
    have h2 : (if cond2 i then t else t) = t := by split <;> rfl
    rw [h1, h2, ih (i + 1)]

lemma word_insertions_agree_disagree_same {α : Type*} (cond1 cond2 : ℕ → Bool) (t : List α) (w : List α) :
    word_insert_gaps cond1 t t w = word_insert_gaps cond2 t t w := by
  unfold word_insert_gaps
  exact word_insertions_agree_disagree_same_loop cond1 cond2 t 0 w

lemma word_insertions_agree_disagree_base_eps_A :
    word_insert_gaps gap_index_in_I [] (word_morph_F []) word_equation_base_w =
      word_insert_gaps gap_index_in_J [] (word_morph_F []) word_equation_base_w := by
  decide

lemma word_insertions_agree_disagree_base_B_eps :
    word_insert_gaps gap_index_in_I (word_morph_F (word_morph_F [])) [] word_equation_base_w =
      word_insert_gaps gap_index_in_J (word_morph_F (word_morph_F [])) [] word_equation_base_w := by
  decide

lemma word_insertions_agree_disagree_base_L1_eq :
    word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w =
      (word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).take 23 ++
        1 :: (word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).drop 24 := by
  decide

lemma word_insertions_agree_disagree_base_L2_eq :
    word_insert_gaps gap_index_in_J (word_morph_F []) [] word_equation_base_w =
      (word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).take 23 ++
        0 :: (word_insert_gaps gap_index_in_J (word_morph_F []) [] word_equation_base_w).drop 24 := by
  decide

/-- Lemma 3.3: Agreement and disagreement of symmetrically inserted base words. -/
theorem word_insertions_agree_disagree (t : List (Fin 2)) :
    word_insert_gaps gap_index_in_I (word_morph_F t) t word_equation_base_w ≠
      word_insert_gaps gap_index_in_J (word_morph_F t) t word_equation_base_w ∧
    word_insert_gaps gap_index_in_I t t word_equation_base_w =
      word_insert_gaps gap_index_in_J t t word_equation_base_w ∧
    word_insert_gaps gap_index_in_I t (word_morph_F t) word_equation_base_w =
      word_insert_gaps gap_index_in_J t (word_morph_F t) word_equation_base_w ∧
    word_insert_gaps gap_index_in_I (word_morph_F (word_morph_F t)) t word_equation_base_w =
      word_insert_gaps gap_index_in_J (word_morph_F (word_morph_F t)) t word_equation_base_w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hI : word_insert_gaps gap_index_in_I (word_morph_F t) t word_equation_base_w =
              word_insertions_agree_disagree_interleave t
                (word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w) := by
      rw [word_insertions_agree_disagree_interleave_gaps,
          word_insertions_agree_disagree_interleave_A,
          word_insertions_agree_disagree_interleave_eps]
    have hJ : word_insert_gaps gap_index_in_J (word_morph_F t) t word_equation_base_w =
              word_insertions_agree_disagree_interleave t
                (word_insert_gaps gap_index_in_J (word_morph_F []) [] word_equation_base_w) := by
      rw [word_insertions_agree_disagree_interleave_gaps,
          word_insertions_agree_disagree_interleave_A,
          word_insertions_agree_disagree_interleave_eps]
    rw [hI, hJ] at h
    rw [word_insertions_agree_disagree_base_L1_eq,
        word_insertions_agree_disagree_base_L2_eq] at h
    rw [word_insertions_agree_disagree_interleave_cons,
        word_insertions_agree_disagree_interleave_cons] at h
    have h1 : word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).take 23) ++
                [1] ++ word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).drop 24) =
              word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).take 23) ++
                1 :: word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).drop 24) := by
      rw [List.append_assoc]; rfl
    have h2 : word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).take 23) ++
                [0] ++ word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_J (word_morph_F []) [] word_equation_base_w).drop 24) =
              word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_I (word_morph_F []) [] word_equation_base_w).take 23) ++
                0 :: word_insertions_agree_disagree_interleave t ((word_insert_gaps gap_index_in_J (word_morph_F []) [] word_equation_base_w).drop 24) := by
      rw [List.append_assoc]; rfl
    rw [h1, h2] at h
    have hc := List.append_cancel_left h
    injection hc with hhead
    revert hhead
    decide
  · exact word_insertions_agree_disagree_same gap_index_in_I gap_index_in_J t word_equation_base_w
  · have hI : word_insert_gaps gap_index_in_I t (word_morph_F t) word_equation_base_w =
              word_insertions_agree_disagree_interleave t
                (word_insert_gaps gap_index_in_I [] (word_morph_F []) word_equation_base_w) := by
      rw [word_insertions_agree_disagree_interleave_gaps,
          word_insertions_agree_disagree_interleave_eps,
          word_insertions_agree_disagree_interleave_A]
    have hJ : word_insert_gaps gap_index_in_J t (word_morph_F t) word_equation_base_w =
              word_insertions_agree_disagree_interleave t
                (word_insert_gaps gap_index_in_J [] (word_morph_F []) word_equation_base_w) := by
      rw [word_insertions_agree_disagree_interleave_gaps,
          word_insertions_agree_disagree_interleave_eps,
          word_insertions_agree_disagree_interleave_A]
    rw [hI, hJ, word_insertions_agree_disagree_base_eps_A]
  · have hI : word_insert_gaps gap_index_in_I (word_morph_F (word_morph_F t)) t word_equation_base_w =
              word_insertions_agree_disagree_interleave t
                (word_insert_gaps gap_index_in_I (word_morph_F (word_morph_F [])) [] word_equation_base_w) := by
      rw [word_insertions_agree_disagree_interleave_gaps,
          word_insertions_agree_disagree_interleave_B,
          word_insertions_agree_disagree_interleave_eps]
    have hJ : word_insert_gaps gap_index_in_J (word_morph_F (word_morph_F t)) t word_equation_base_w =
              word_insertions_agree_disagree_interleave t
                (word_insert_gaps gap_index_in_J (word_morph_F (word_morph_F [])) [] word_equation_base_w) := by
      rw [word_insertions_agree_disagree_interleave_gaps,
          word_insertions_agree_disagree_interleave_B,
          word_insertions_agree_disagree_interleave_eps]
    rw [hI, hJ, word_insertions_agree_disagree_base_B_eps]
