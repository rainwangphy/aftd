import AFTD.Prelude
import AFTD.Kb.Tcs.FK3Vertex
import AFTD.Kb.Tcs.FK3

/-!
# f_k_3_is_k_uniform

Topic: graphs   Node: e9b3a1fbf7c8

Provenance: formalization of a published result. Source: arXiv:2612.38727 Section 2

For every integer k ≥ 4, the hypergraph f_k_3 k hk is k-uniform: every edge has cardinality k.
-/

/-- The hypergraph F_{k,3} is k-uniform. -/
theorem f_k_3_is_k_uniform (k : ℕ) (hk : 4 ≤ k) : ∀ e ∈ f_k_3 k hk, e.card = k := by
  open Finset in
  intro e he
  unfold f_k_3 at he
  simp only [mem_union, mem_insert, mem_singleton, mem_biUnion, mem_univ, true_and] at he
  rcases he with ((rfl | rfl | rfl | rfl) | ⟨i, rfl | rfl | rfl | rfl⟩)
  · have hd : Disjoint ({FK3Vertex.core 0, FK3Vertex.core 1, FK3Vertex.core 2, FK3Vertex.x} : Finset (FK3Vertex k))
        (image (FK3Vertex.t 0) univ) := by
      rw [disjoint_right]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint ({FK3Vertex.core 0, FK3Vertex.core 2, FK3Vertex.x} : Finset (FK3Vertex k))
        (image FK3Vertex.z univ) := by
      rw [disjoint_right]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint ({FK3Vertex.core 3, FK3Vertex.core 4, FK3Vertex.core 5, FK3Vertex.x} : Finset (FK3Vertex k))
        (image (FK3Vertex.t 1) univ) := by
      rw [disjoint_right]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint ({FK3Vertex.core 3, FK3Vertex.core 5, FK3Vertex.x} : Finset (FK3Vertex k))
        (image FK3Vertex.z univ) := by
      rw [disjoint_right]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint (image (FK3Vertex.p i) (univ : Finset (Fin (k - 2))))
        {FK3Vertex.core ⟨i.1, by omega⟩, FK3Vertex.core ⟨i.1 + 1, by omega⟩} := by
      rw [disjoint_left]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint (image (FK3Vertex.p i) (univ : Finset (Fin (k - 2))))
        {FK3Vertex.core ⟨i.1, by omega⟩, FK3Vertex.core ⟨i.1 + 2, by omega⟩} := by
      rw [disjoint_left]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint (image (FK3Vertex.q i) (univ : Finset (Fin (k - 2))))
        {FK3Vertex.core ⟨i.1, by omega⟩, FK3Vertex.core ⟨i.1 + 2, by omega⟩} := by
      rw [disjoint_left]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
  · have hd : Disjoint (image (FK3Vertex.q i) (univ : Finset (Fin (k - 2))))
        {FK3Vertex.core ⟨i.1 + 1, by omega⟩, FK3Vertex.core ⟨i.1 + 2, by omega⟩} := by
      rw [disjoint_left]; intro y hy; simp only [mem_image, mem_univ, true_and] at hy; rcases hy with ⟨a, rfl⟩; simp
    rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by injection h)]
    simp; omega
