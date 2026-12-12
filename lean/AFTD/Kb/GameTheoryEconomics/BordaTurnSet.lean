import AFTD.Prelude

/-!
# borda_turn_set

Topic: fair_division   Node: f8fe8a49e9c6

Provenance: helper lemma. step towards op_2785_snake_unique_maximal_draft

The set of turns at which agent a is picked by the sequence W.
-/

/-- The fibre `borda_turn_set W a` is the set of turns `t` with `W t = a`; it is the `X a` bound internally by `borda_arc_defect`. -/
def borda_turn_set {n m : ℕ} (W : Fin m → Fin n) (a : Fin n) : Finset (Fin m) := Finset.univ.filter (fun t => W t = a)
