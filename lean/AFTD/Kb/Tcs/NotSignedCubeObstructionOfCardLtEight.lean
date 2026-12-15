import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.SignedCubeObstruction

/-!
# not_signed_cube_obstruction_of_card_lt_eight

Topic: graphs   Node: dfa64047d559

Provenance: helper lemma. OP-3587

For any bidirected multigraph on a finite vertex type V with strictly fewer than 8 vertices, the signed cube obstruction cannot hold because there exists no surjective map from V to the 8 vertices of the 3-cube.
-/

/-- Graphs on fewer than 8 vertices do not admit the signed cube obstruction. -/
lemma not_signed_cube_obstruction_of_card_lt_eight
    {V E : Type*} [Fintype V]
    (G : BidirectedMultigraph V E) (h_card : Fintype.card V < 8) :
    ¬ signed_cube_obstruction G := by
  intro h
  rcases h with ⟨P, θ, -, hP_surj, -⟩
  have h_card_le : Fintype.card (Fin 3 → Bool) ≤ Fintype.card V :=
    Fintype.card_le_of_surjective P hP_surj
  have h_cube_card : Fintype.card (Fin 3 → Bool) = 8 := by decide
  omega
