import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphWeight
import AFTD.Kb.Tcs.HypergraphJoin

/-!
# hypergraph_weight_join

Topic: combinatorics   Node: 8f32e713385a

Provenance: helper lemma. arXiv:2612.05804 Lemma 7

Given types V and W with decidable equality, two hypergraphs G : Finset (Finset V) and H : Finset (Finset W), and any vertex weighting w : V ⊕ W → ℝ on the disjoint union, the hypergraph weight of their join hypergraph_join G H under w equals the product of the hypergraph weight of G under the restricted weighting w ∘ Sum.inl and the hypergraph weight of H under the restricted weighting w ∘ Sum.inr.
-/

/-- The weight of the join of two hypergraphs factors as the product of their individual weights. -/
theorem hypergraph_weight_join {V W : Type*} [DecidableEq V] [DecidableEq W] (G : Finset (Finset V)) (H : Finset (Finset W)) (w : V ⊕ W → ℝ) : hypergraph_weight (hypergraph_join G H) w = hypergraph_weight G (w ∘ Sum.inl) * hypergraph_weight H (w ∘ Sum.inr) := by
  open Finset in
  have h_eq : hypergraph_join G H =
      (G ×ˢ H).image (fun p => p.1.image Sum.inl ∪ p.2.image Sum.inr) := by
    unfold hypergraph_join
    ext k
    simp only [mem_biUnion, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨e, he, f, hf, rfl⟩
      exact ⟨e, f, ⟨he, hf⟩, rfl⟩
    · rintro ⟨e, f, ⟨he, hf⟩, rfl⟩
      exact ⟨e, he, f, hf, rfl⟩
  have h_inj : Function.Injective (fun (p : Finset V × Finset W) => p.1.image Sum.inl ∪ p.2.image Sum.inr) := by
    rintro ⟨e1, f1⟩ ⟨e2, f2⟩ (h : e1.image Sum.inl ∪ f1.image Sum.inr = e2.image Sum.inl ∪ f2.image Sum.inr)
    have h1 : (e1.image Sum.inl ∪ f1.image Sum.inr).preimage Sum.inl Sum.inl_injective.injOn =
              (e2.image Sum.inl ∪ f2.image Sum.inr).preimage Sum.inl Sum.inl_injective.injOn := by
      rw [h]
    have h2 : (e1.image Sum.inl ∪ f1.image Sum.inr).preimage Sum.inr Sum.inr_injective.injOn =
              (e2.image Sum.inl ∪ f2.image Sum.inr).preimage Sum.inr Sum.inr_injective.injOn := by
      rw [h]
    have he1 : (e1.image Sum.inl ∪ f1.image Sum.inr).preimage Sum.inl Sum.inl_injective.injOn = e1 := by
      ext x; simp
    have he2 : (e2.image Sum.inl ∪ f2.image Sum.inr).preimage Sum.inl Sum.inl_injective.injOn = e2 := by
      ext x; simp
    have hf1 : (e1.image Sum.inl ∪ f1.image Sum.inr).preimage Sum.inr Sum.inr_injective.injOn = f1 := by
      ext x; simp
    have hf2 : (e2.image Sum.inl ∪ f2.image Sum.inr).preimage Sum.inr Sum.inr_injective.injOn = f2 := by
      ext x; simp
    rw [he1, he2] at h1
    rw [hf1, hf2] at h2
    exact Prod.ext h1 h2
  unfold hypergraph_weight
  rw [h_eq]
  rw [Finset.sum_image h_inj.injOn]
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  have hdisj : Disjoint (e.image Sum.inl) (f.image Sum.inr) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨a, -, rfl⟩
    rcases hx2 with ⟨b, -, hb⟩
    cases hb
  rw [Finset.prod_union hdisj]
  rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h)]
  rw [Finset.prod_image (fun _ _ _ _ h => Sum.inr_injective h)]
  rfl
