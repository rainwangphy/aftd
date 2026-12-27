import AFTD.Prelude

/-!
# ef1_monochromatic_retractions

Topic: fair_division   Node: 5ae037da50f6

Provenance: original. Related work: Local approach to OP-4560 using partial assignments as in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Experiments 82751, 82753, 82763 and 82766 on three and four marked slots. The matching criterion works with any finite number of observers or slots.

Take arbitrary finite sets I of observers and J of slots. No equality of their sizes is assumed. Items have decidable equality. Each observer has arbitrary real valuations on finite sets of items. The original family consists of one finite bundle per slot, disjoint at distinct slots. For each two-coloring of J suppose there is a choice of one color and a family formed by deleting at most one item from each slot of that color and making no other changes, together with an injection of I into J. Each observer weakly prefers its assigned shortened bundle to EVERY shortened bundle, including bundles in unassigned slots. Then there is an injection of I into J for the original family such that every observer compares favorably with EVERY slot j in J, including every unassigned slot. Each comparison either holds directly or holds after erasing a single item of the union from both compared bundles. The item may depend on the observer and the slot.
-/

open Finset in
theorem ef1_monochromatic_retractions {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq G]
    (v : I → Finset G → ℝ) (A : J → Finset G)
    (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (hyp : ∀ C : J → Bool, ∃ (B : J → Finset G) (b : Bool) (f : I → J),
      (∀ j, B j = A j ∨ (C j = b ∧ ∃ g ∈ A j, B j = (A j).erase g)) ∧
      Function.Injective f ∧ (∀ i j, v i (B j) ≤ v i (B (f i)))) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i j, v i (A j) ≤ v i (A (f i)) ∨
      ∃ g ∈ A (f i) ∪ A j, v i ((A j).erase g) ≤ v i ((A (f i)).erase g) := by
  classical
  let N (i : I) := univ.filter (fun x : J => ∀ j, v i (A j) ≤ v i (A x) ∨
    ∃ g ∈ A x ∪ A j, v i ((A j).erase g) ≤ v i ((A x).erase g))
  have hall (S : Finset I) : S.card ≤ (S.biUnion N).card := by
    let U := S.biUnion N
    let C (x : J) := decide (x ∈ U)
    obtain ⟨B,b,f,hB,inj,hf⟩ := hyp C
    have cover (i : I) (hi : i ∈ S) : f i ∈ U := by
      by_contra out
      rcases hB (f i) with z | ⟨col,g,hg,z⟩
      · -- The chosen slot keeps its value. Each rival lost at most one item.
        apply out
        refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        intro j
        by_cases e : j = f i
        · subst j
          exact .inl le_rfl
        have h := hf i j
        rw [z] at h
        rcases hB j with w | ⟨_,a,ha,w⟩
        · rw [w] at h
          exact .inl h
        rw [w] at h
        refine .inr ⟨a,mem_union_right _ ha,?_⟩
        rw [erase_eq_of_notMem (disjoint_left.mp (hd j (f i) e) ha)]
        exact h
      -- Every favorite on the final board belongs to U. Its slot was unchanged.
      obtain ⟨p,_,hp⟩ := (univ : Finset J).exists_max_image (fun t => v i (A t))
        ⟨f i,mem_univ _⟩
      have pin : p ∈ U := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
        ⟨mem_univ _,fun j => Or.inl (hp j (mem_univ _))⟩⟩
      have pc : C p ≠ C (f i) := by simp [C,pin,out]
      have eq := (hB p).resolve_right (fun h => pc (h.1.trans col.symm))
      have h := hf i p
      rw [eq,z] at h
      apply out
      refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro j
      by_cases e : f i = j
      · subst j
        exact .inl le_rfl
      refine .inr ⟨g,mem_union_left _ hg,?_⟩
      rw [erase_eq_of_notMem (disjoint_left.mp (hd (f i) j e) hg)]
      exact (hp j (mem_univ _)).trans h
    have sub : S.image f ⊆ U := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact cover i hi
    exact (card_image_of_injective S inj).symm.le.trans (card_le_card sub)
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,hf,fun i => (mem_filter.mp (hm i)).2⟩
