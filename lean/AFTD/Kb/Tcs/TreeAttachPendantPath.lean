import AFTD.Prelude

/-!
# tree_attach_pendant_path

Topic: graphs   Node: 35f47ec87fb4

Provenance: helper lemma. Construction for the pendant-path merge in OP-2436.

Attach a path of q new vertices to r in G. Consecutive path vertices are adjacent, the first is joined to r, and the original vertices retain their adjacencies.
-/

def tree_attach_pendant_path {C : Type*} (q : ℕ) (G : SimpleGraph C) (r : C) :
    SimpleGraph (Fin q ⊕ C) where
  Adj
    | .inl i, .inl j => i.val+1=j.val ∨ j.val+1=i.val
    | .inl i, .inr y => i.val=0 ∧ y=r
    | .inr x, .inl j => j.val=0 ∧ x=r
    | .inr x, .inr y => G.Adj x y
  symm := ⟨by rintro (i|x) (j|y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (i|x); exacts [by dsimp; omega, G.loopless.irrefl x]⟩
