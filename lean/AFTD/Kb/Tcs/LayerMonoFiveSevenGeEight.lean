import AFTD.Prelude
import AFTD.Kb.Tcs.LayerMono
import AFTD.Kb.Tcs.Grid57ColumnAgreements
import AFTD.Kb.Tcs.Grid57AgreementsLeRectanglesAddTwenty
import AFTD.Kb.Tcs.BoxPattern
import AFTD.Kb.Tcs.C

/-!
# layer_mono_five_seven_ge_eight

Topic: combinatorics   Node: b17b0dd1ad15

Provenance: helper lemma. step towards grid_box_free_max_five_seven

Every $2$-colouring of the $5\times 7$ grid contains at least $8$ monochromatic rectangles, counting both colours: $\rho(5,7) \ge 8$. Combined with the layer bound this yields $N(5,7)\le 52$.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private theorem grid57EachColumnFour (f : Fin 5 → Fin 7 → Bool) (j : Fin 7) :
    4 ≤ grid57_column_agreements f j := by
  let count (g : Fin 5 → Bool) := ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ g p.1 = g p.2)).card
  have columns : ∀ a b c d e : Bool, 4 ≤ count ![a,b,c,d,e] := by
    unfold count
    decide
  let col : Fin 5 → Bool := fun i => f i j
  have hcol : col = ![col 0,col 1,col 2,col 3,col 4] := by
    funext x
    fin_cases x <;> rfl
  change 4 ≤ count col
  rw [hcol]
  apply columns

/-- $\rho(5,7)\ge 8$: every $5\times7$ layer has at least 8 monochromatic rectangles (both colours counted). -/
theorem layer_mono_five_seven_ge_eight (h : Fin 5 → Fin 7 → Bool) : 8 ≤ (layer_mono (fun x y (_ : Fin 1) => h x y) 0).card := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => grid57EachColumnFour h j)
  have low : 28 ≤ ∑ j, grid57_column_agreements h j := by simpa using hsum
  have high := grid57_agreements_le_rectangles_add_twenty h
  omega
