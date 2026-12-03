import AFTD.Prelude
import AFTD.Kb.Tcs.GlueVertexCardAddOne

/-!
# bead_gluing_vertex_card

Topic: graphs   Node: 2b6be1f2ea79

Provenance: helper lemma. Vertex indexing for the one-bead gluing reduction toward arXiv:2612.00029, Conjecture 1.

The five successive endpoint, path and cycle gluing vertex types have the same cardinality n as the indexed bead graph.
-/

theorem bead_gluing_vertex_card
    (n c a b k p : ℕ) (hc : 2≤c) (ha : 2≤a) (hb : 2≤b)
    (hk : 2≤k) (hp : p+1<c) (hn : a+b+c+k=n+4) :
    let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
    let M := L ⊕ {u : Fin k // u ≠ ⟨0,by omega⟩}
    let R := M ⊕ {u : Fin (c-2-p+1) // u ≠ ⟨0,by omega⟩}
    let F := R ⊕ {u : Fin b // u ≠ ⟨0,by omega⟩}
    Fintype.card F = n := by
  dsimp only
  have h1 := glue_vertex_card_add_one (V:=Fin a) (W:=Fin (p+1)) ⟨0,by omega⟩
  let L := Fin a ⊕ {u : Fin (p+1) // u ≠ ⟨0,by omega⟩}
  have h2 := glue_vertex_card_add_one (V:=L) (W:=Fin k) ⟨0,by omega⟩
  let M := L ⊕ {u : Fin k // u ≠ ⟨0,by omega⟩}
  have h3 := glue_vertex_card_add_one (V:=M) (W:=Fin (c-2-p+1)) ⟨0,by omega⟩
  let R := M ⊕ {u : Fin (c-2-p+1) // u ≠ ⟨0,by omega⟩}
  have h4 := glue_vertex_card_add_one (V:=R) (W:=Fin b) ⟨0,by omega⟩
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  dsimp only [L,M,R] at h1 h2 h3 h4
  omega
