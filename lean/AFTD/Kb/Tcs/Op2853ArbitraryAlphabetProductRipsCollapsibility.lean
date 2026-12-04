import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsLeastCollapseParameter
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.F

/-!
# op2853_arbitrary_alphabet_product_rips_collapsibility

Topic: combinatorics   Node: 39ff7d3b3aba

Provenance: formalization of a published result. Source: arXiv:2607.17261, 'Tight bound for the skew Hamming set-pair problem'; arXiv:1810.11802, 'Collapsibility of Vietoris-Rips complexes'

For every natural number n, any family α of n finite coordinate alphabet types each having cardinality at least two, and every natural number r with r < n, the least natural number d such that the Vietoris-Rips face family of the product type (i : Fin n) → α i at Hamming scale r reduces to the empty family by elementary d-collapses is 2^r.
-/

noncomputable def op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod
    (n : ℕ) (α : Fin n → Type*) [∀ i, Fintype (α i)] :
    ((i : Fin n) → α i) ≃ ((i : Fin n) → Fin (Fintype.card (α i))) :=
  Equiv.piCongrRight (fun i => Fintype.equivFin (α i))

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod_hamming
    (n : ℕ) (α : Fin n → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (x y : (i : Fin n) → α i) :
    hammingDist (op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α x)
      (op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α y) = hammingDist x y := by
  have := @hammingDist_comp (Fin n) (fun i => Fin (Fintype.card (α i))) _ _
    α _ (fun i => Fintype.equivFin (α i)) x y
  exact this (fun i => (Fintype.equivFin (α i)).injective)

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod_symm_hamming
    (n : ℕ) (α : Fin n → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (x y : (i : Fin n) → Fin (Fintype.card (α i))) :
    hammingDist ((op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α).symm x)
      ((op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α).symm y) = hammingDist x y := by
  have h := op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod_hamming n α
    ((op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α).symm x)
    ((op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α).symm y)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_filter_finsetCongr
    {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (K : Finset (Finset V)) (σ : Finset V) :
    e.finsetCongr.finsetCongr (K.filter (fun η => ¬ σ ⊆ η)) =
    (e.finsetCongr.finsetCongr K).filter (fun η => ¬ e.finsetCongr σ ⊆ η) := by
  ext s
  rw [Finset.mem_filter]
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [Finset.mem_filter] at hη
    refine ⟨⟨η, hη.1, rfl⟩, ?_⟩
    intro hsub
    rw [Finset.map_subset_map] at hsub
    exact hη.2 hsub
  · rintro ⟨⟨η, hη, rfl⟩, hsub⟩
    refine ⟨η, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨hη, ?_⟩
    intro h
    apply hsub
    rw [Finset.map_subset_map]
    exact h

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_map
    {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (d : ℕ) (K L : Finset (Finset V)) (h : finite_face_elementary_collapse d K L) :
    finite_face_elementary_collapse d (e.finsetCongr.finsetCongr K) (e.finsetCongr.finsetCongr L) := by
  rcases h with ⟨σ, hσK, hσcard, ⟨τ, hτK, hστ, hmax⟩, rfl⟩
  refine ⟨e.finsetCongr σ, ?_, ?_, ⟨e.finsetCongr τ, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨σ, hσK, rfl⟩
  · simp only [Equiv.finsetCongr_apply, Finset.card_map]
    exact hσcard
  · simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨τ, hτK, rfl⟩
  · simp only [Equiv.finsetCongr_apply, Finset.map_subset_map]
    exact hστ
  · intro η' hη' hση'
    simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply] at hη'
    rcases hη' with ⟨η, hηK, rfl⟩
    simp only [Equiv.finsetCongr_apply, Finset.map_subset_map] at hση' ⊢
    exact hmax η hηK hση'
  · exact op2853_arbitrary_alphabet_product_rips_collapsibility_filter_finsetCongr e K σ

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_symm_finsetCongr
    {V W : Type*} (e : V ≃ W) (K : Finset (Finset V)) :
    e.symm.finsetCongr.finsetCongr (e.finsetCongr.finsetCongr K) = K := by
  have h1 : e.symm.finsetCongr = e.finsetCongr.symm := (Equiv.finsetCongr_symm e).symm
  have h2 : e.symm.finsetCongr.finsetCongr = e.finsetCongr.finsetCongr.symm := by
    rw [h1]
    exact (Equiv.finsetCongr_symm (Equiv.finsetCongr e)).symm
  rw [h2]
  exact (Equiv.finsetCongr (Equiv.finsetCongr e)).symm_apply_apply K

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_reflTransGen_map
    {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (d : ℕ) (K L : Finset (Finset V))
    (h : Relation.ReflTransGen (finite_face_elementary_collapse d) K L) :
    Relation.ReflTransGen (finite_face_elementary_collapse d)
      (e.finsetCongr.finsetCongr K) (e.finsetCongr.finsetCongr L) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    exact Relation.ReflTransGen.tail ih
      (op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_map e d _ _ hbc)

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_reflTransGen_empty_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (d : ℕ) (K : Finset (Finset V)) :
    Relation.ReflTransGen (finite_face_elementary_collapse d) K ∅ ↔
    Relation.ReflTransGen (finite_face_elementary_collapse d) (e.finsetCongr.finsetCongr K) ∅ := by
  have h_empty : e.finsetCongr.finsetCongr (∅ : Finset (Finset V)) = ∅ := by
    simp [Equiv.finsetCongr_apply]
  have h_symm_empty : e.symm.finsetCongr.finsetCongr (∅ : Finset (Finset W)) = ∅ := by
    simp [Equiv.finsetCongr_apply]
  constructor
  · intro h
    have h1 := op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_reflTransGen_map e d K ∅ h
    rw [h_empty] at h1
    exact h1
  · intro h
    have h1 := op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_reflTransGen_map
      e.symm d (e.finsetCongr.finsetCongr K) ∅ h
    rw [h_symm_empty] at h1
    rw [op2853_arbitrary_alphabet_product_rips_collapsibility_symm_finsetCongr] at h1
    exact h1

lemma op2853_arbitrary_alphabet_product_rips_collapsibility_map_rips_faces
    (n r : ℕ) (α : Fin n → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    (op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α).finsetCongr.finsetCongr
      ((Finset.univ : Finset ((i : Fin n) → α i)).powerset.filter
        (fun F => ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r)) =
    hamming_product_rips_faces (fun i => Fintype.card (α i)) r := by
  ext s
  simp only [hamming_product_rips_faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨F, hF, rfl⟩ x hx y hy
    simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    rw [op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod_hamming]
    exact hF x' hx' y' hy'
  · intro hs
    refine ⟨s.map (op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α).symm.toEmbedding, ?_, ?_⟩
    · intro x hx y hy
      simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      rw [op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod_symm_hamming]
      exact hs x' hx' y' hy'
    · ext z
      simp

open scoped Classical in
/-- For every n, any n finite coordinate alphabets of size at least 2, and any r < n, the Vietoris-Rips complex of their product at Hamming scale r has collapsibility number 2^r. -/
theorem op2853_arbitrary_alphabet_product_rips_collapsibility (n r : ℕ) (α : Fin n → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (hα : ∀ i, 2 ≤ Fintype.card (α i)) (hr : r < n) :
    IsLeast {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d)
      ((Finset.univ : Finset ((i : Fin n) → α i)).powerset.filter
        (fun F => ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r)) ∅} (2 ^ r) := by
  have h_iso := hamming_product_rips_least_collapse_parameter n r (fun i => Fintype.card (α i)) hα hr
  have h_set : {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d)
      ((Finset.univ : Finset ((i : Fin n) → α i)).powerset.filter
        (fun F => ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r)) ∅} =
    {d : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse d)
      (hamming_product_rips_faces (fun i => Fintype.card (α i)) r) ∅} := by
    ext d
    dsimp
    rw [op2853_arbitrary_alphabet_product_rips_collapsibility_collapse_reflTransGen_empty_iff
      (op2853_arbitrary_alphabet_product_rips_collapsibility_e_prod n α)]
    rw [op2853_arbitrary_alphabet_product_rips_collapsibility_map_rips_faces]
  rw [h_set]
  exact h_iso
