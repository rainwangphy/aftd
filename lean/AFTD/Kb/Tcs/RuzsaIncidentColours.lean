import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsInducedMatching

/-!
# ruzsa_incident_colours

Topic: combinatorics   Node: c83c5095d218

Provenance: helper lemma. step towards bipartite_quarter_threshold_induced_matching_bound

For a simple graph G with an edge colouring c : G.edgeSet → Fin t and a vertex v, the set of colours incident with v: the set of i : Fin t such that some edge of colour i has v as an endpoint.
-/

/-- The set of edge colours incident with a vertex v (its "colour set" S_v in the encoding of Jin-Xiao-Li-Xiao). -/
def ruzsa_incident_colours {V : Type*} (G : SimpleGraph V) {t : ℕ} (c : G.edgeSet → Fin t)
    (v : V) : Set (Fin t) := {i | ∃ e : G.edgeSet, c e = i ∧ v ∈ (e.1 : Sym2 V)}
