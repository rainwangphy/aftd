import AFTD.Prelude

/-!
# kneser_overlap_forced_defect

Topic: combinatorics   Node: fe1887f393fd

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Minimal deficient sets for last-visit disjointness charges. Experiment 94620.

Let D be finite with a symmetric relation, X a subset of D, and z in X. Suppose D outside X can be injected into X avoiding z along the relation. If W has at least |X|−|D outside X| more elements than its neighborhood in D, then W contains z.
-/

open Finset in
theorem kneser_overlap_forced_defect {α : Type*} [DecidableEq α]
    (D X : Finset α) (sub : X ⊆ D)
    (rel : α → α → Prop) [DecidableRel rel] (symm : ∀ x y, rel x y → rel y x)
    (z : α) (hz : z ∈ X) (f : α → α)
    (matchable : ∀ y ∈ D \ X, f y ∈ X.erase z ∧ rel y (f y))
    (inj : ∀ x ∈ D \ X, ∀ y ∈ D \ X, f x = f y → x = y)
    (W : Finset α) (ws : W ⊆ D)
    (best : (D.filter fun y => ∃ x ∈ W, rel x y).card + X.card ≤ (D \ X).card + W.card) :
    z ∈ W := by
  classical
  by_contra miss
  let Q := D \ X
  let A := D.filter fun y => ∃ x ∈ W, rel x y
  have mono (B : Finset α) (bs : B ⊆ Q) :
      (B.image f).card = B.card :=
    card_image_of_injOn (fun x hx y hy => inj x (bs hx) y (bs hy))
  have up : Q ∩ W ⊆ Q := inter_subset_left
  have low : Q \ A ⊆ Q := sdiff_subset
  have a : (Q ∩ W).image f ⊆ A \ Q := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨mem,r⟩ := matchable y (up hy)
    have x := mem_of_mem_erase mem
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub x,y,(mem_inter.mp hy).2,r⟩,
      fun q => (mem_sdiff.mp q).2 x⟩
  have b : (Q \ A).image f ⊆ (X \ W).erase z := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨mem,r⟩ := matchable y (low hy)
    obtain ⟨ne,x⟩ := mem_erase.mp mem
    obtain ⟨q,n⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨x,
      fun w => n (mem_filter.mpr ⟨(mem_sdiff.mp q).1,_,w,symm _ _ r⟩)⟩⟩
  have u := card_le_card a
  have v := card_le_card b
  rw [mono _ up] at u
  rw [mono _ low,card_erase_of_mem (mem_sdiff.mpr ⟨hz,miss⟩)] at v
  have pos : 0 < (X \ W).card := card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,miss⟩⟩
  have e : W \ X = Q ∩ W := by
    ext t
    simp only [Q,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨⟨ws h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have e1 := card_sdiff_add_card_inter W X
  rw [e,inter_comm W X] at e1
  have e2 := card_sdiff_add_card_inter X W
  have e3 := card_sdiff_add_card_inter A Q
  rw [inter_comm A Q] at e3
  have e4 := card_sdiff_add_card_inter Q A
  change A.card + X.card ≤ Q.card + W.card at best
  omega
