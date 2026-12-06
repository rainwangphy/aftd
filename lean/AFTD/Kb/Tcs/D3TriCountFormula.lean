import AFTD.Prelude
import AFTD.Kb.Tcs.D3Vertex

/-!
# d3_tri_count_formula

Topic: graphs   Node: a68e0f14248d

Provenance: helper lemma. step towards d3_totally_colored_tournament_irregular

The closed-form number of triangles of d3_undirected_adj p through a vertex: a1 j maps to j·p + p(p-1)/2 (plus p when j=4); b1 m maps to (4-m)·p; a2 l maps to 2p+1 when l+1=(2p-6)/5 and to 5l+11 otherwise; b2 m maps to 5(p-1-m); c maps to p+1; d maps to 1.
-/

/-- Closed-form triangle count per vertex of the clone graph d3_undirected_adj p. -/
def d3_tri_count_formula (p : ℕ) : D3Vertex p → ℕ := fun v =>
  match v with
  | D3Vertex.a1 j => j.val * p + p * (p - 1) / 2 + (if j.val = 4 then p else 0)
  | D3Vertex.b1 m => (4 - m.val) * p
  | D3Vertex.a2 l => if l.val + 1 = (2 * p - 6) / 5 then 2 * p + 1 else 5 * l.val + 11
  | D3Vertex.b2 m => 5 * (p - 1 - m.val)
  | D3Vertex.c => p + 1
  | D3Vertex.d => 1
