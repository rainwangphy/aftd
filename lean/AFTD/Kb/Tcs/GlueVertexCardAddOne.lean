import AFTD.Prelude

/-!
# glue_vertex_card_add_one

Topic: graphs   Node: fec72c0038b9

Provenance: helper lemma. Vertex indexing for the one-bead gluing reduction toward arXiv:2612.00029, Conjecture 1.

Identifying one vertex in two finite types gives a glued type of cardinality |V|+|W|−1.
-/

theorem glue_vertex_card_add_one
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (r : W) :
    Fintype.card (V ⊕ {w : W // w ≠ r}) + 1 = Fintype.card V + Fintype.card W := by
  classical
  have hone : Fintype.card {w : W // w=r} = 1 := Fintype.card_ofSubsingleton ⟨r,rfl⟩
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
  have hc := Fintype.card_subtype_compl (fun w : W => w=r)
  simp only [Fintype.card_sum]
  rw [hc,hone]
  omega
