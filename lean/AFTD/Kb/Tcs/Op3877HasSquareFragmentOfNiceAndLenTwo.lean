import AFTD.Prelude
import AFTD.Kb.Tcs.FormulaIsNice
import AFTD.Kb.Tcs.FormulaAllFragmentsLengthAtMostTwo

/-!
# op_3877_has_square_fragment_of_nice_and_len_two

Topic: combinatorics   Node: 6818e21b9afe

Provenance: helper lemma. folklore

For any type $V$ with decidable equality and any formula $F : Finset (List V)$, if $F$ is nice (formula_is_nice F) and every fragment of $F$ has length at most two (formula_all_fragments_length_at_most_two F), then for every variable $v : V$, the two-letter list $[v, v]$ is in $F$.
-/

/-- If a formula is nice and all its fragments have length at most two, then for each variable v the square [v, v] is a fragment of F. -/
theorem op_3877_has_square_fragment_of_nice_and_len_two {V : Type*} [DecidableEq V] (F : Finset (List V)) (hnice : formula_is_nice F) (hlen : formula_all_fragments_length_at_most_two F) (v : V) : [v, v] ∈ F := by
  obtain ⟨P, hP, hlen2⟩ := hnice v
  have hlenP := hlen P hP
  have heq : P.length = 2 := by
    have hfil : (P.filter (· = v)).length ≤ P.length := List.length_filter_le _ P
    omega
  match P, heq with
  | [x, y], _ =>
    dsimp [List.filter] at hlen2
    split at hlen2
    · rename_i hx
      split at hlen2
      · rename_i hy
        simp only [decide_eq_true_eq] at hx hy
        subst hx hy
        exact hP
      · simp at hlen2
    · split at hlen2 <;> simp at hlen2
