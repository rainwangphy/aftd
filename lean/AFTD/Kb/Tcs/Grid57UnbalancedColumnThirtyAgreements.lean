import AFTD.Prelude
import AFTD.Kb.Tcs.Grid57ColumnAgreements
import AFTD.Kb.Tcs.C

/-!
# grid57_unbalanced_column_thirty_agreements

Topic: combinatorics   Node: 6c4378e42a42

Provenance: helper lemma. OP-1867: row-pair incidence count, related to arXiv:2611.19635 section 6.

A five-by-seven binary layer with an unbalanced column has at least thirty row-pair agreements across all columns.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private def oneCol (g : Fin 5 → Bool) : Prop :=
  let n := (Finset.univ.filter (fun i => g i = true)).card
  let a := ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2 ∧ g p.1 = g p.2)).card
  4 ≤ a ∧ (n ≠ 2 ∧ n ≠ 3 → 6 ≤ a)

private theorem oneCol_all (g : Fin 5 → Bool) : oneCol g := by
  have hh : ∀ a b c d e : Bool, oneCol ![a,b,c,d,e] := by
    unfold oneCol
    decide
  have hg : g = ![g 0,g 1,g 2,g 3,g 4] := by
    funext i
    fin_cases i <;> rfl
  rw [hg]
  apply hh

theorem grid57_unbalanced_column_thirty_agreements (f : Fin 5 → Fin 7 → Bool) (y : Fin 7) (h : let ones := ((Finset.univ : Finset (Fin 5)).filter (fun x => f x y = true)).card; ones ≠ 2 ∧ ones ≠ 3) : 30 ≤ ∑ j : Fin 7, grid57_column_agreements f j := by
  have ha (j : Fin 7) : 4 ≤ grid57_column_agreements f j := (oneCol_all (fun x => f x j)).1
  have hb : 6 ≤ grid57_column_agreements f y := (oneCol_all (fun x => f x y)).2 h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  have hs := Finset.sum_le_sum (s := Finset.univ.erase y) (fun j _ => ha j)
  simp at hs
  omega
