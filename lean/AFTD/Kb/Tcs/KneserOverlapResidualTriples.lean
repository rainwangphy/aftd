import AFTD.Prelude

/-!
# kneser_overlap_residual_triples

Topic: combinatorics   Node: 570fa38f461b

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Experiments 94627 and 94629. Obstruction to taking a highly intersecting residual in the last-visit matching.

Reject the triples of [0,7) of weight at most six for weights 4,4,2,1,1,1,0. There are 24 rejected triples, of which 14 contain point six. For every matching of rejected sources to rejected disjoint triples there are two unmatched sources containing six with intersection of size one.
-/

open Finset in
theorem kneser_overlap_residual_triples :
    let K := (range 7).powersetCard 3
    let D := K.filter fun x =>
      4*(x ∩ range 2).card + (if 2 ∈ x then 2 else 0) + (x ∩ {3,4,5}).card ≤ 6
    let X := D.filter fun x => 6 ∈ x
    D.card = 24 ∧ X.card = 14 ∧
    ∀ W ⊆ D, ∀ f : Finset ℕ → Finset ℕ, Set.InjOn f ↑W →
      (∀ x ∈ W, f x ∈ D ∧ Disjoint x (f x)) →
      ∃ x ∈ X \ W, ∃ y ∈ X \ W, (x ∩ y).card = 1 := by
  intro K D X
  let I : Finset (Finset ℕ) := {{3,4,6},{3,5,6},{4,5,6}}
  have c : D.card = 24 ∧ X.card = 14 ∧ I.card = 3 ∧ I ⊆ X ∧
      (∀ y ∈ I, ∀ z ∈ D, ¬Disjoint y z) ∧
      (∀ x ∈ X \ I, ∃ y ∈ I, (x ∩ y).card = 1) := by
    unfold X I D K
    decide +kernel
  obtain ⟨d,a,b,inc,no,small⟩ := c
  refine ⟨d,a,?_⟩
  intro W ws f inj edges
  have sub : X ⊆ D := filter_subset _ _
  have m : (X ∩ W).card ≤ (D \ X).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨xx,w⟩ := mem_inter.mp hx
      obtain ⟨fd,r⟩ := edges x w
      exact mem_sdiff.mpr ⟨fd,fun fx => disjoint_left.mp r
        (mem_filter.mp xx).2 (mem_filter.mp fx).2⟩
    · exact fun _ hx _ hy => inj (mem_inter.mp hx).2 (mem_inter.mp hy).2
  rw [card_sdiff_of_subset sub,d,a] at m
  have count := card_sdiff_add_card_inter X W
  have miss : ¬ X \ W ⊆ I := fun h => by have := card_le_card h; omega
  obtain ⟨x,hx,nx⟩ := not_subset.mp miss
  obtain ⟨y,hy,e⟩ := small x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,nx⟩)
  exact ⟨x,hx,y,mem_sdiff.mpr ⟨inc hy,fun hw => no y hy _ (edges y hw).1 (edges y hw).2⟩,e⟩
