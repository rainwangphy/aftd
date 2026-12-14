import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbelianCayleyHost

/-!
# card_le_of_is_abelian_cayley_host

Topic: graphs   Node: 685fdb13392d

Provenance: formalization of a published result. Source: arXiv:2611.38607 Lemma 2.3

If a finite abelian group A is an abelian Cayley host for a finite simple graph G on vertex set V, then the cardinality of A is at least the cardinality of V.
-/

/-- An abelian Cayley host of a finite graph G has order at least the number of vertices of G. -/
theorem card_le_of_is_abelian_cayley_host {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Type*) [AddCommGroup A] [Fintype A] (hA : is_abelian_cayley_host G A) : Fintype.card V ≤ Fintype.card A := by
  rcases hA with ⟨S, ⟨f⟩⟩
  exact Fintype.card_le_of_injective f f.injective
