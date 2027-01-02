import AFTD.Prelude

/-!
# planar_girth_five_graph

Topic: graphs   Node: dbc00e81fd0d

Provenance: formalization of a published result. Source: arXiv:2612.50482 Section 4

The 85-vertex simple graph obtained by taking five disjoint copies of the 17-vertex plane graph G_0 of girth 5 (an 8-cycle with chord v_1 v_5, a central vertex z, and subdivided edges z v_i) and connecting the five copies of z in a 5-cycle.
-/

/-- The 85-vertex planar graph of girth 5 from arXiv:2612.50482 Theorem 4.2. -/
def planar_girth_five_graph : SimpleGraph (Fin 85) := SimpleGraph.fromRel (fun x y =>
    let kx := x.val / 17
    let ax := x.val % 17
    let ky := y.val / 17
    let ay := y.val % 17
    (kx = ky ∧
      ((ax = 0 ∧ 1 ≤ ay ∧ ay ≤ 8) ∨
       (1 ≤ ax ∧ ax ≤ 8 ∧ ay = ax + 8) ∨
       (9 ≤ ax ∧ ax ≤ 16 ∧ 9 ≤ ay ∧ ay ≤ 16 ∧ (ax - 9 + 1) % 8 = ay - 9) ∨
       (ax = 9 ∧ ay = 13))) ∨
    (ax = 0 ∧ ay = 0 ∧ (kx + 1) % 5 = ky))
