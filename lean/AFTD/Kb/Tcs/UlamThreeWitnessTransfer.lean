import AFTD.Prelude

/-!
# ulam_three_witness_transfer

Topic: combinatorics   Node: 8deb691df1b2

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

Let T,P,H,C,X,Y,Z be finite sets with X inside T and P intersect H equal to C. Suppose X,Y,Z have the same trace on C, the number of points of T in H outside C missing from X equals the number of points of T in P outside C missing from Y, and Z contains all of T in P outside C. Then the union of the triple intersection of X,Y,Z with T minus P has size at least that of X.
-/

set_option maxHeartbeats 1150000
open Finset

theorem ulam_three_witness_transfer {α : Type} [DecidableEq α] (T P H C X Y Z : Finset α)
    (xt : X ⊆ T) (petal : P ∩ H = C)
    (cy : C ∩ X = C ∩ Y) (cz : C ∩ X = C ∩ Z)
    (balance : ((T ∩ (H \ C)) \ X).card = ((T ∩ (P \ C)) \ Y).card)
    (safe : T ∩ (P \ C) ⊆ Z) :
    X.card ≤ ((X ∩ Y ∩ Z) ∪ (T \ P)).card := by
  let L := (X ∩ Y ∩ Z) ∪ (T \ P)
  have lose : X \ L ⊆ (T ∩ (P \ C)) \ Y := by
    intro i hi
    obtain ⟨ix,nl⟩ := mem_sdiff.mp hi
    have it := xt ix
    have ip : i ∈ P := by
      by_contra n
      exact nl (mem_union_right _ (mem_sdiff.mpr ⟨it,n⟩))
    have nc : i ∉ C := by
      intro ic
      have icx := mem_inter.mpr ⟨ic,ix⟩
      have iy := (mem_inter.mp (cy ▸ icx : i ∈ C ∩ Y)).2
      have iz := (mem_inter.mp (cz ▸ icx : i ∈ C ∩ Z)).2
      exact nl (mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨ix,iy⟩,iz⟩))
    have insp : i ∈ T ∩ (P \ C) := mem_inter.mpr ⟨it,mem_sdiff.mpr ⟨ip,nc⟩⟩
    exact mem_sdiff.mpr ⟨insp,fun iy =>
      nl (mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨ix,iy⟩,safe insp⟩))⟩
  have gain : (T ∩ (H \ C)) \ X ⊆ L \ X := by
    intro i hi
    obtain ⟨a,nx⟩ := mem_sdiff.mp hi
    obtain ⟨it,b⟩ := mem_inter.mp a
    obtain ⟨ih,nc⟩ := mem_sdiff.mp b
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨it,fun ip => nc ?_⟩),nx⟩
    rw [← petal]
    exact mem_inter.mpr ⟨ip,ih⟩
  exact card_sdiff_le_card_sdiff_iff.mp
    ((card_le_card lose).trans (balance.ge.trans (card_le_card gain)))
