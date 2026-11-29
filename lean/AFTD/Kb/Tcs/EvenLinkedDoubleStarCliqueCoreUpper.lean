import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarFlexibleCore

/-!
# even_linked_double_star_clique_core_upper

Topic: combinatorics   Node: 9608c8139daa

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; clique specialization of the flexible-core result for OP-1853.

When m<p, 1≤s≤min(n,m+1), and the finite host order is at least max(2n+2p−1,n+2m+3p−1), a clique in the first color on n+m+2p−s vertices or more forces the full even-linked double star in one of the two colors.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_clique_core_upper_into_clique {V U : Type*} [Fintype U] {G : SimpleGraph V}
    (H : SimpleGraph U) (root : U) (C : Finset V) (x : V) (hx : x∈C)
    (hcl : G.IsClique (C : Set V)) (hsize : Fintype.card U ≤ C.card) :
    ∃ f : H.Copy G, (∀ v, f v ∈ C) ∧ f root = x := by
  classical
  have he : Nonempty (U ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  obtain ⟨e⟩ := he
  let E := e.trans (Equiv.swap (e root) ⟨x,hx⟩).toEmbedding
  let f : U ↪ V := E.trans (Function.Embedding.subtype _)
  have hf (u : U) : f u ∈ C := (E u).property
  refine ⟨⟨⟨f,?_⟩,f.injective⟩,hf,?_⟩
  · intro a b hab
    exact hcl (hf a) (hf b) (fun he => hab.ne (f.injective he))
  · change ((Equiv.swap (e root) ⟨x,hx⟩) (e root)).val = x
    simp

theorem even_linked_double_star_clique_core_upper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p n m s : ℕ) (hp : m < p) (hs : 1 ≤ s) (hsn : s ≤ n) (hsm : s ≤ m+1)
    (hN : max (2*n+2*p-1) (n+2*m+3*p-1) ≤ Fintype.card V)
    (C : Finset V) (hcard : n+m+2*p-s ≤ C.card) (hcl : G.IsClique (C : Set V)) :
    (even_linked_double_star p n m).IsContained G ∨
      (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  obtain ⟨C',hsub,hsize⟩ := Finset.exists_subset_card_eq hcard
  apply even_linked_double_star_flexible_core G p n m s (by omega) hs hsn hsm hN C' C'
      hsize (Finset.Subset.refl _) (by omega)
  intro x hx
  apply ds1310_clique_core_upper_into_clique _ _ C' x hx
  · intro a ha b hb hne
    exact hcl (hsub ha) (hsub hb) hne
  · simp; omega
