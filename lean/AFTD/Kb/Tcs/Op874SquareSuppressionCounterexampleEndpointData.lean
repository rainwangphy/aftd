import AFTD.Prelude

/-!
# op874_square_suppression_counterexample_endpoint_data

Topic: graphs   Node: c7cc16734d01

Provenance: helper lemma. Finite endpoint data for the square-suppression obstructions in OP-874, experiments 43691 and 43698.

The indicated four outside neighbors in each of the eight- and ten-vertex square-suppression examples give, respectively, a loop and two distinct replacement edges already present in the reduced graph.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem op874_square_suppression_counterexample_endpoint_data :
  (let E : Finset (Sym2 (Fin 8)) :=
    {s(0,3),s(0,5),s(0,6),s(1,4),s(1,6),s(1,7),
     s(2,4),s(2,6),s(2,7),s(3,5),s(3,7),s(4,5)}
   let G : SimpleGraph (Fin 8) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 8)))
   let c : Fin 4 → Fin 8 := ![1,4,2,6]
   let t : Fin 4 → Fin 8 := ![7,5,7,0]
   (∀ i, G.Adj (c i) (t i) ∧ ∀ j, t i ≠ c j) ∧ t 0 = t 2) ∧
  (let E : Finset (Sym2 (Fin 10)) :=
    {s(0,4),s(0,7),s(0,8),s(1,5),s(1,6),s(1,7),
     s(2,5),s(2,8),s(2,9),s(3,6),s(3,8),s(3,9),s(4,7),s(4,9),s(5,6)}
   let G : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 10)))
   let R : Finset (Sym2 (Fin 10)) :=
    {s(0,4),s(0,7),s(1,5),s(1,6),s(1,7),s(4,7),s(5,6)}
   let c : Fin 4 → Fin 10 := ![2,8,3,9]
   let t : Fin 4 → Fin 10 := ![5,0,6,4]
   (∀ i, G.Adj (c i) (t i) ∧ ∀ j, t i ≠ c j) ∧
   t 0 ≠ t 2 ∧ t 1 ≠ t 3 ∧ s(t 0,t 2) ∈ R ∧ s(t 1,t 3) ∈ R ∧
   R = E.filter (fun e => ∀ i, c i ∉ e)) := by
  dsimp only
  constructor <;> decide
