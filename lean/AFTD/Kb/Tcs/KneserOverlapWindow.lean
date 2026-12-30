import AFTD.Prelude

/-!
# kneser_overlap_window

Topic: combinatorics   Node: 6ed3883adb9c

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Counting the compact three-block obstruction in experiment 94688.

Given finite sets U,T,J of natural numbers with T contained in U and each j in J at most k, the number of k-subsets of U whose intersection size with T lies in J is the sum over j in J of binomial(|T|,j) times binomial(|U|−|T|,k−j).
-/

open Finset in
theorem kneser_overlap_window (U T J : Finset ℕ) (sub : T ⊆ U) (k : ℕ)
    (hj : ∀ i ∈ J, i ≤ k) :
    ((U.powersetCard k).filter fun P => (P ∩ T).card ∈ J).card =
    ∑ i ∈ J, T.card.choose i * (U.card - T.card).choose (k-i) := by
  let W := (U.powersetCard k).filter fun P => (P ∩ T).card ∈ J
  let f (P : Finset ℕ) := (P ∩ T).card
  have m : (W : Set (Finset ℕ)).MapsTo f J := fun _ h => (mem_filter.mp h).2
  change W.card = _
  rw [card_eq_sum_card_fiberwise m]
  refine sum_congr rfl ?_
  intro i hi
  let D := U \ T
  let parts := T.powersetCard i ×ˢ D.powersetCard (k-i)
  let split (P : Finset ℕ) := (P ∩ T, P ∩ D)
  have eq (P : Finset ℕ) (hp : P ⊆ U) : (P ∩ T) ∪ (P ∩ D) = P := by
    unfold D
    rw [← inter_union_distrib_left,union_sdiff_of_subset sub,inter_eq_left.mpr hp]
  have dj : Disjoint T D := disjoint_sdiff_self_right
  have card : parts.card = T.card.choose i * (U.card - T.card).choose (k-i) := by
    unfold parts D
    rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset sub]
  rw [←card]
  refine card_bij (fun P _ => split P) ?_ ?_ ?_
  · intro P h
    obtain ⟨w,v⟩ := mem_filter.mp h
    obtain ⟨hp,sz⟩ := mem_powersetCard.mp (mem_filter.mp w).1
    have d := card_union_of_disjoint (disjoint_of_subset_left
      (show P ∩ T ⊆ T from inter_subset_right)
      (disjoint_of_subset_right (show P ∩ D ⊆ D from inter_subset_right) dj))
    rw [eq P hp,sz] at d
    unfold f at v
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,v⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,show (P ∩ D).card = k-i by omega⟩⟩
  · intro P hp Q hq e
    have q (P) (h : P ∈ W.filter fun P => f P = i) : (split P).1 ∪ (split P).2 = P :=
      eq P (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    exact (q P hp).symm.trans (by rw [e,q Q hq])
  · rintro ⟨A,B⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨pa,ca⟩ := mem_powersetCard.mp a
    obtain ⟨pb,cb⟩ := mem_powersetCard.mp b
    change A ⊆ T at pa
    change B ⊆ D at pb
    change A.card = i at ca
    change B.card = k-i at cb
    have first : (A ∪ B) ∩ T = A := by
      ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun e => disjoint_left.mp dj h.2 (pb e)),
        fun h => ⟨Or.inl h,pa h⟩⟩
    have second : (A ∪ B) ∩ D = B := by
      ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun e => disjoint_left.mp dj (pa e) h.2),
        fun h => ⟨Or.inr h,pb h⟩⟩
    have pc : A ∪ B ∈ U.powersetCard k := by
      refine mem_powersetCard.mpr ⟨union_subset (pa.trans sub) (pb.trans sdiff_subset),?_⟩
      rw [card_union_of_disjoint (disjoint_of_subset_left pa (disjoint_of_subset_right pb dj)),
          ca,cb,Nat.add_sub_of_le (hj i hi)]
    exact ⟨A ∪ B, mem_filter.mpr
      ⟨mem_filter.mpr ⟨pc,by rw [first,ca]; exact hi⟩,by unfold f; rw [first,ca]⟩,
      Prod.ext first second⟩
