import AFTD.Prelude

/-!
# finite_root_gluing_embeddings

Topic: algorithms   Node: becb5b5cd90d

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

For positive finite vertex counts n+1 and k+1, both finite vertex sets embed into a finite set of size n+1+k; their images cover it and intersect at exactly the two specified zero vertices.
-/

open scoped Classical

private noncomputable def glue_right_embedding_1390 (n k : ℕ) : Fin (k+1) ↪ (Fin (n+1) ⊕ Fin k) where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  inj' := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem finite_root_gluing_embeddings (n k : ℕ) :
    ∃ (f : Fin (n+1) ↪ Fin ((n+1)+k)) (g : Fin (k+1) ↪ Fin ((n+1)+k)),
      f 0 = g 0 ∧
      (∀ x, (∃ i, f i = x) ∨ (∃ j, g j = x)) ∧
      (∀ i j, f i = g j → i = 0 ∧ j = 0) := by
  let e : (Fin (n+1) ⊕ Fin k) ≃ Fin ((n+1)+k) := finSumFinEquiv
  let inl : Fin (n+1) ↪ (Fin (n+1) ⊕ Fin k) := ⟨Sum.inl, Sum.inl_injective⟩
  let f : Fin (n+1) ↪ Fin ((n+1)+k) := inl.trans e.toEmbedding
  let gr := glue_right_embedding_1390 n k
  let g : Fin (k+1) ↪ Fin ((n+1)+k) := gr.trans e.toEmbedding
  refine ⟨f,g,?_,?_,?_⟩
  · rfl
  · intro x
    cases hy : e.symm x with
    | inl i =>
      refine .inl ⟨i,?_⟩
      change e (Sum.inl i) = x
      rw [← hy, e.apply_symm_apply]
    | inr j =>
      refine .inr ⟨Fin.succ j,?_⟩
      change e (Sum.inr j) = x
      rw [← hy, e.apply_symm_apply]
  · intro i j h
    change e (Sum.inl i) = e (gr j) at h
    have h' : Sum.inl i = gr j := e.injective h
    have j0 : j = 0 := by
      by_contra hj
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      change Sum.inl i = Sum.inr j' at h'
      cases h'
    subst j
    change Sum.inl i = Sum.inl 0 at h'
    exact ⟨Sum.inl.inj h',rfl⟩
