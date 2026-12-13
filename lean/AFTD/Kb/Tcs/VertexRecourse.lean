import AFTD.Prelude

/-!
# vertex_recourse

Topic: approximation   Node: 306fc4fa1885

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 2.1

The recourse of a vertex v : V under active sets V_t : Fin (U + 1) → Finset V and clusterings C : Fin (U + 1) → V → L is the number of update steps t : Fin U at which v is present both before and after the update and changes its cluster label (C t v ≠ C (t + 1) v).
-/

/-- Number of label changes of a vertex v across an update sequence. -/
def vertex_recourse {V L : Type*} [DecidableEq V] [DecidableEq L] {U : ℕ}
    (V_t : Fin (U + 1) → Finset V) (C : Fin (U + 1) → V → L) (v : V) : ℕ :=
  Finset.card (Finset.filter (fun (t : Fin U) =>
    v ∈ V_t t.castSucc ∧ v ∈ V_t t.succ ∧ C t.castSucc v ≠ C t.succ v) Finset.univ)
