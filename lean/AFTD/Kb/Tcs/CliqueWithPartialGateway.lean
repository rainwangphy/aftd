import AFTD.Prelude

/-!
# clique_with_partial_gateway

Topic: graphs   Node: e54513b2da58

Provenance: helper lemma. The partially joined gateway in the fixed-order fixed-size distance extremizer, https://arxiv.org/html/2411.13439v1, section 4, adapted to OP-2435.

A new gateway vertex is adjacent to exactly the vertices of a specified subset of a complete graph.
-/

def clique_with_partial_gateway {p : ℕ} (S : Finset (Fin p)) : SimpleGraph (Unit ⊕ Fin p) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr y => y∈S
    | .inr x, .inl _ => x∈S
    | .inr x, .inr y => x≠y
  symm := ⟨by rintro (u|x) (v|y) h <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨by rintro (u|x) h; exact h; exact h rfl⟩
