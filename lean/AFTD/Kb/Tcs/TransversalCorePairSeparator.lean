import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# transversal_core_pair_separator

Topic: combinatorics   Node: 99a1a7c8f9ae

Provenance: helper lemma. ArXiv:2612.00371v1, Lemma 6.1 and its row-intersection matching argument.

For every finite family of nonempty rows, deleting at most twice its deficit leaves pairwise disjoint rows.
-/

namespace TransversalCoreDecomposition
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem witness (A : Finset (Finset V)) (hne : ∀ E ∈ A,E.Nonempty) :
    ∃ T : Finset V, (∀ E ∈ A,(T ∩ E).Nonempty) ∧ T.card = finset_transversal_number A := by
  unfold finset_transversal_number
  apply Nat.sInf_mem (s := {k : ℕ | ∃ T : Finset V, (∀ E ∈ A,(T ∩ E).Nonempty) ∧ T.card=k})
  exact ⟨(univ : Finset V).card,univ,fun E hE => by simpa using hne E hE,rfl⟩

theorem card_upper (A : Finset (Finset V)) (hne : ∀ E ∈ A,E.Nonempty) :
    finset_transversal_number A ≤ A.card := by
  classical
  let f (i : {E // E∈A}) := (hne i.val i.property).choose
  let T := (univ : Finset {E // E∈A}).image f
  have hits : ∀ E ∈ A,(T ∩ E).Nonempty := by
    intro E h
    exact ⟨f ⟨E,h⟩,mem_inter.mpr ⟨mem_image_of_mem f (mem_univ _),(hne E h).choose_spec⟩⟩
  calc finset_transversal_number A ≤ T.card := Nat.sInf_le ⟨T,hits,rfl⟩
       _ ≤ A.card := by simpa [T] using (card_image_le (s := (univ : Finset {E // E∈A})) (f := f))
end TransversalCoreDecomposition

open TransversalCoreDecomposition Finset in
open scoped Classical in
theorem transversal_core_pair_separator {V : Type*} [Fintype V] [DecidableEq V] (A : Finset (Finset V)) (hne : ∀ E ∈ A,E.Nonempty) :
    ∃ C ⊆ A, C.card ≤ 2*(A.card-finset_transversal_number A) ∧
      ((A \ C : Finset _) : Set (Finset V)).PairwiseDisjoint id := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hd : (A : Set (Finset V)).PairwiseDisjoint id
    · exact ⟨∅,empty_subset _,by simp,by simpa using hd⟩
    · have pair_ : ∃ E ∈ A, ∃ B ∈ A, E ≠ B ∧ ¬ Disjoint E B := by
        by_contra! no
        exact hd (fun E hE B hB ne => no E hE B hB ne)
      obtain ⟨E,hE,B,hB,ne,nd⟩ := pair_
      obtain ⟨x,xe,xb⟩ := not_disjoint_iff.mp nd
      let R := (A.erase E).erase B
      have re : R ⊆ A.erase E := erase_subset _ _
      have ra : R ⊆ A := re.trans (erase_subset _ _)
      have be : B ∈ A.erase E := mem_erase.mpr ⟨ne.symm,hB⟩
      have size : R.card + 2 = A.card := by
        have h₁ := card_erase_add_one hE
        have h₂ := card_erase_add_one be
        dsimp [R]; omega
      have hn := fun D (d : D ∈ R) => hne D (ra d)
      obtain ⟨C,cR,cost,tail⟩ := ih R (Finset.ssubset_iff_subset_ne.mpr ⟨ra,fun eq => by rw [eq] at size; omega⟩) hn
      obtain ⟨T,hits,sz⟩ := witness R hn
      have hτ : finset_transversal_number A ≤ (insert x T).card := by
        apply Nat.sInf_le
        refine ⟨insert x T,?_,rfl⟩
        intro D hD
        by_cases de : D=E
        · subst D; exact ⟨x,mem_inter.mpr ⟨mem_insert_self ..,xe⟩⟩
        by_cases db : D=B
        · subst D; exact ⟨x,mem_inter.mpr ⟨mem_insert_self ..,xb⟩⟩
        obtain ⟨z,hz⟩ := hits D (mem_erase.mpr ⟨db,mem_erase.mpr ⟨de,hD⟩⟩)
        exact ⟨z,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩⟩
      refine ⟨insert E (insert B C),insert_subset hE (insert_subset hB (cR.trans ra)),?_,?_⟩
      · have q := card_insert_le x T
        have q₁ := card_insert_le E (insert B C)
        have q₂ := card_insert_le B C
        have tr := card_upper R hn
        omega
      · have eq : A \ insert E (insert B C) = R \ C := by
          ext D
          simp only [R,mem_sdiff,mem_insert,mem_erase]
          tauto
        rwa [eq]
