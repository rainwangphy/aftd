import AFTD.Prelude

/-!
# balanced_chain_ghost_equiv

Topic: combinatorics   Node: 322b787cf620

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

On an alphabet with a family G of subsets, the number of words of length k+l for which some member of G picks out exactly a specified set of k positions equals the number of pairs of words of lengths k and l with some member containing all symbols of the first word and none of the second.
-/

open Finset in

theorem balanced_chain_ghost_equiv {β : Type} [Fintype β] [DecidableEq β]
    (k l : ℕ) (I : Finset (Fin (k+l))) (hi : I.card = k) (G : Finset (Finset β)) :
    (Finset.univ.filter (fun x : Fin (k+l) → β =>
      ∃ S ∈ G, Finset.univ.filter (fun i => x i ∈ S) = I)).card =
    (Finset.univ.filter (fun p : (Fin k → β) × (Fin l → β) =>
      ∃ S ∈ G, (∀ i, p.1 i ∈ S) ∧ ∀ j, p.2 j ∉ S)).card := by
  classical
  have left : Fintype.card {a : Fin (k+l) // a ∈ I} = k := by
    rw [Fintype.card_coe]
    exact hi
  have right : Fintype.card {a : Fin (k+l) // a ∉ I} = l := by
    rw [Fintype.card_subtype_compl, left, Fintype.card_fin]
    omega
  let f := (Fintype.equivFinOfCardEq left).symm
  let g := (Fintype.equivFinOfCardEq right).symm
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) :=
    (Equiv.sumCongr f g).trans (Equiv.sumCompl (fun a => a ∈ I))
  let splitWord : (Fin (k+l) → β) ≃ (Fin k → β) × (Fin l → β) :=
    (Equiv.arrowCongr e.symm (Equiv.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  refine Finset.card_equiv splitWord fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨S,hS,he⟩
    have test (a : Fin (k+l)) : x a ∈ S ↔ a ∈ I := by
      rw [← he, mem_filter, and_iff_right (mem_univ _)]
    exact ⟨S,hS,fun i => (test (f i).val).mpr (f i).property,
      fun j hj => (g j).property ((test (g j).val).mp hj)⟩
  · rintro ⟨S,hS,hf,hg⟩
    refine ⟨S,hS,?_⟩
    ext a
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨z,rfl⟩ := e.surjective a
    cases z with
    | inl i => exact ⟨fun _ => (f i).property, fun _ => hf i⟩
    | inr j => exact ⟨fun h => (hg j h).elim, fun h => ((g j).property h).elim⟩
