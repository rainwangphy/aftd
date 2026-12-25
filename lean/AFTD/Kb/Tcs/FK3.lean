import AFTD.Prelude
import AFTD.Kb.Tcs.FK3Vertex

/-!
# f_k_3

Topic: graphs   Node: 7c26ba50664b

Provenance: formalization of a published result. Source: arXiv:2612.38727 Section 2

For an integer k ≥ 4, f_k_3 k hk is the 20-edge k-uniform hypergraph on FK3Vertex k whose edges are e_1 = {v_0, v_1, v_2, x} ∪ T_0, f_1 = {v_0, v_2, x} ∪ Z, e_2 = {v_3, v_4, v_5, x} ∪ T_1, f_2 = {v_3, v_5, x} ∪ Z, and for each i ∈ {0, 1, 2, 3}, P_i ∪ {v_i, v_{i+1}}, P_i ∪ {v_i, v_{i+2}}, Q_i ∪ {v_i, v_{i+2}}, and Q_i ∪ {v_{i+1}, v_{i+2}}.
-/

/-- The 20-edge core hypergraph F_{k,3} for k ≥ 4. -/
def f_k_3 (k : ℕ) (_hk : 4 ≤ k) : Finset (Finset (FK3Vertex k)) :=
  { {FK3Vertex.core 0, FK3Vertex.core 1, FK3Vertex.core 2, FK3Vertex.x} ∪ Finset.univ.image (FK3Vertex.t 0),
    {FK3Vertex.core 0, FK3Vertex.core 2, FK3Vertex.x} ∪ Finset.univ.image FK3Vertex.z,
    {FK3Vertex.core 3, FK3Vertex.core 4, FK3Vertex.core 5, FK3Vertex.x} ∪ Finset.univ.image (FK3Vertex.t 1),
    {FK3Vertex.core 3, FK3Vertex.core 5, FK3Vertex.x} ∪ Finset.univ.image FK3Vertex.z } ∪
  Finset.univ.biUnion (fun i : Fin 4 =>
    { Finset.univ.image (FK3Vertex.p i) ∪ {FK3Vertex.core ⟨i.val, by omega⟩, FK3Vertex.core ⟨i.val + 1, by omega⟩},
      Finset.univ.image (FK3Vertex.p i) ∪ {FK3Vertex.core ⟨i.val, by omega⟩, FK3Vertex.core ⟨i.val + 2, by omega⟩},
      Finset.univ.image (FK3Vertex.q i) ∪ {FK3Vertex.core ⟨i.val, by omega⟩, FK3Vertex.core ⟨i.val + 2, by omega⟩},
      Finset.univ.image (FK3Vertex.q i) ∪ {FK3Vertex.core ⟨i.val + 1, by omega⟩, FK3Vertex.core ⟨i.val + 2, by omega⟩} })
