import AFTD.Prelude

/-!
# kneser_overlap_cut_price

Topic: combinatorics   Node: 2f0c4182e87b

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Suppose H,X,Z are subfamilies of K, H disjoint from X and Z, with H intersecting on L and X,Z cross-intersecting on W. There exist increasing families F,T on L,W with F intersecting. Count a member A of K with A∩L outside F once if A∩W lies outside T and again if W∖A lies in T. This total plus twice the size of H and the sizes of X,Z is at most twice the size of K.
-/

open Finset in
theorem kneser_overlap_cut_price (K H X Z : Finset (Finset ℕ))
    (L W : Finset ℕ)
    (uh : H ⊆ K) (ux : X ⊆ K) (uz : Z ⊆ K)
    (hx : Disjoint H X) (hz : Disjoint H Z)
    (int : ∀ A ∈ H, ∀ B ∈ H, ¬Disjoint (A ∩ L) (B ∩ L))
    (cross : ∀ A ∈ X, ∀ B ∈ Z, ¬Disjoint (A ∩ W) (B ∩ W)) :
    ∃ F T : Finset (Finset ℕ),
      F ⊆ L.powerset ∧ T ⊆ W.powerset ∧
      (∀ A ∈ F, ∀ B ∈ F, ¬Disjoint A B) ∧
      (∀ A ∈ F, ∀ B ⊆ L, A ⊆ B → B ∈ F) ∧
      (∀ A ∈ T, ∀ B ⊆ W, A ⊆ B → B ∈ T) ∧
      (K.filter fun A => A ∩ L ∉ F ∧ A ∩ W ∉ T).card +
        (K.filter fun A => A ∩ L ∉ F ∧ W \ A ∈ T).card +
        2*H.card + X.card + Z.card ≤ 2*K.card := by
  classical
  let F := L.powerset.filter fun U => ∃ A ∈ H, A ∩ L ⊆ U
  let T := W.powerset.filter fun U => ∃ A ∈ X, A ∩ W ⊆ U
  have fh (A) (a : A ∈ H) : A ∩ L ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,A,a,Subset.rfl⟩
  have tx (A) (a : A ∈ X) : A ∩ W ∈ T :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,A,a,Subset.rfl⟩
  refine ⟨F,T,filter_subset _ _,filter_subset _ _,?_,?_,?_,?_⟩
  · intro A a B b d
    obtain ⟨_,P,p,hp⟩ := mem_filter.mp a
    obtain ⟨_,Q,q,hq⟩ := mem_filter.mp b
    exact int P p Q q (d.mono hp hq)
  · intro A a B b h
    obtain ⟨_,P,p,hp⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_powerset.mpr b,P,p,hp.trans h⟩
  · intro A a B b h
    obtain ⟨_,P,p,hp⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨mem_powerset.mpr b,P,p,hp.trans h⟩
  · have first : (K.filter fun A => A ∩ L ∉ F ∧ A ∩ W ∉ T) ⊆ K \ (H ∪ X) := by
      intro A a
      obtain ⟨m,h,t⟩ := mem_filter.mp a
      exact mem_sdiff.mpr ⟨m,fun g => (mem_union.mp g).elim (fun z => h (fh _ z))
        (fun z => t (tx _ z))⟩
    have second : (K.filter fun A => A ∩ L ∉ F ∧ W \ A ∈ T) ⊆ K \ (H ∪ Z) := by
      intro A a
      obtain ⟨m,h,t⟩ := mem_filter.mp a
      refine mem_sdiff.mpr ⟨m,fun g => ?_⟩
      have z := (mem_union.mp g).resolve_left fun z => h (fh _ z)
      obtain ⟨_,P,p,hp⟩ := mem_filter.mp t
      exact cross P p A z (Finset.disjoint_left.mpr fun i hi hj =>
        (mem_sdiff.mp (hp hi)).2 (mem_inter.mp hj).1)
    have g := card_le_card first
    have f := card_le_card second
    have j := card_le_card (union_subset uh ux)
    have l := card_le_card (union_subset uh uz)
    rw [card_sdiff_of_subset (union_subset uh ux)] at g
    rw [card_sdiff_of_subset (union_subset uh uz)] at f
    rw [card_union_of_disjoint hx] at j g
    rw [card_union_of_disjoint hz] at l f
    omega
