import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutShift
import AFTD.Kb.Tcs.KneserOverlapCutPrice

/-!
# kneser_overlap_cut_exact

Topic: combinatorics   Node: 2221e85db1ff

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Let k be positive, s,b natural, K the k-sets on the first 2k+s natural numbers and L,W the initial and final blocks of size 2k−1. The following assertions are equivalent. For H,X disjoint subfamilies of K with H intersecting and Y the members of K outside H disjoint from some member of X, |H|+|X|≤|Y|+b. For increasing families F,T on L,W with F intersecting, count each member A of K with A∩L outside F once if A∩W lies outside T and again if W∖A lies in T. Every such total is at least |K|−b.
-/

open Finset in
theorem kneser_overlap_cut_exact {k s b : ℕ} (hk : 0 < k) :
    let K := (range (2*k+s)).powersetCard k
    let L := range (2*k-1)
    let W := range (2*k+s) \ range (s+1)
    (∀ H X : Finset (Finset ℕ), H ⊆ K → X ⊆ K →
      (∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B) → Disjoint H X →
      H.card + X.card ≤ ((K \ H).filter fun A => ∃ B ∈ X, Disjoint B A).card + b) ↔
    (∀ F T : Finset (Finset ℕ),
      F ⊆ L.powerset → T ⊆ W.powerset →
      (∀ A ∈ F, ∀ B ∈ F, ¬Disjoint A B) →
      (∀ A ∈ F, ∀ B ⊆ L, A ⊆ B → B ∈ F) →
      (∀ A ∈ T, ∀ B ⊆ W, A ⊆ B → B ∈ T) →
      K.card ≤ b + (K.filter fun A => A ∩ L ∉ F ∧ A ∩ W ∉ T).card +
        (K.filter fun A => A ∩ L ∉ F ∧ W \ A ∈ T).card) := by
  classical
  intro K L W
  constructor
  · intro hyp F T _ _ int _ up
    let H := K.filter fun A => A ∩ L ∈ F
    let X := (K \ H).filter fun A => A ∩ W ∈ T
    let Y := (K \ H).filter fun A => ∃ B ∈ X, Disjoint B A
    have uh : H ⊆ K := filter_subset _ _
    have ux : X ⊆ K \ H := filter_subset _ _
    have ih : ∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B :=
      fun A a B b d => int _ (mem_filter.mp a).2 _ (mem_filter.mp b).2
        (d.mono inter_subset_left inter_subset_left)
    have hx : Disjoint H X := disjoint_sdiff_self_right.mono_right ux
    have bound : H.card + X.card ≤ Y.card + b := hyp H X uh (ux.trans sdiff_subset) ih hx
    have first : (K \ H) \ X ⊆ K.filter fun A => A ∩ L ∉ F ∧ A ∩ W ∉ T := by
      intro A a
      obtain ⟨m,e⟩ := mem_sdiff.mp a
      obtain ⟨u,v⟩ := mem_sdiff.mp m
      exact mem_filter.mpr ⟨u,fun g => v (mem_filter.mpr ⟨u,g⟩),
        fun g => e (mem_filter.mpr ⟨m,g⟩)⟩
    have second : Y ⊆ K.filter fun A => A ∩ L ∉ F ∧ W \ A ∈ T := by
      intro A a
      obtain ⟨m,B,g,d⟩ := mem_filter.mp a
      obtain ⟨u,v⟩ := mem_sdiff.mp m
      refine mem_filter.mpr ⟨u,fun g => v (mem_filter.mpr ⟨u,g⟩),
        up _ (mem_filter.mp g).2 _ sdiff_subset ?_⟩
      intro i hi
      obtain ⟨ib,iw⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨iw,Finset.disjoint_left.mp d ib⟩
    have f := card_le_card first
    have g := card_le_card second
    rw [card_sdiff_of_subset ux, card_sdiff_of_subset uh] at f
    omega
  · intro hyp H X uh ux int hx
    let Y := (K \ H).filter fun A => ∃ B ∈ X, Disjoint B A
    let Z := (K \ H) \ Y
    have uz : Z ⊆ K \ H := sdiff_subset
    have hz : Disjoint H Z := disjoint_sdiff_self_right.mono_right uz
    have xz : ∀ A ∈ X, ∀ B ∈ Z, ¬Disjoint A B := by
      intro A a B z d
      obtain ⟨m,f⟩ := mem_sdiff.mp z
      exact f (mem_filter.mpr ⟨m,A,a,d⟩)
    obtain ⟨R,P,Q,r,p,q,cr,cp,cq,dp,dq,ir,pq⟩ :=
      kneser_overlap_cut_shift hk H X Z uh ux (uz.trans sdiff_subset) hx hz int xz
    obtain ⟨F,T,f,t,ii,u,v,w⟩ := kneser_overlap_cut_price K R P Q L W r p q dp dq ir pq
    have low := hyp F T f t ii u v
    have cy : Y ⊆ K \ H := filter_subset _ _
    have eq : Z.card = K.card - H.card - Y.card := by
      unfold Z
      rw [card_sdiff_of_subset cy,card_sdiff_of_subset uh]
    rw [cr,cp,cq,eq] at w
    change H.card + X.card ≤ Y.card + b
    omega
