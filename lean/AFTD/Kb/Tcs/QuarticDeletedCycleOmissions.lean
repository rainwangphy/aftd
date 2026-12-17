import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticGraphPartitionCount

/-!
# quartic_deleted_cycle_omissions

Topic: graphs   Node: 316cf8382a50

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. The four former neighbors have degree three after the deletion and all other vertices have degree four. Sum the degrees to get the size. Each of the four odd vertices requires an omitted incident edge, while an omitted edge can serve at most two of them.

Deleting any one vertex from a simple 4-regular graph on n≥5 vertices leaves D with 2|V(D)|−2 edges. Any two disjoint even subgraphs of D together miss at least two of its edges.
-/

open Finset

theorem quartic_deleted_cycle_omissions {n : ℕ} (hn : 5 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (v : Fin n) :
    let V := {u : Fin n // u ≠ v}
    let D : SimpleGraph V := G.induce {u | u ≠ v}
    Fintype.card D.edgeSet + 2 = 2 * Fintype.card V ∧
    ∀ a b : Finset D.edgeSet,
      (∀ i : V, Even (a.filter (fun e => i ∈ e.val)).card) →
      (∀ i : V, Even (b.filter (fun e => i ∈ e.val)).card) →
      a ⊆ bᶜ → 2 ≤ ((a ∪ b)ᶜ).card := by
  exact ⟨Q3798Graph.drop_size G reg v (by simpa using hn),fun a b ha hb =>
    Q3798Graph.omissions _ (Q3798Graph.odd_drop G reg v) a b
      ((Q3798Graph.family_spec _ _).mpr ha) ((Q3798Graph.family_spec _ _).mpr hb)⟩
