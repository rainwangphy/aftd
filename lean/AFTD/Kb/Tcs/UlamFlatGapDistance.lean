import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_flat_gap_distance

Topic: combinatorics   Node: 5d3e0da79fff

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Given S, words a,b with S.card+1 ≤ ulam_lcs n a b, and natural i,j such that every x outside S has rk a S x = i and rk b S x = j, let z be any label. For every x and y outside S both different from z, assume pos a x < pos a y implies pos b y < pos b x. Then i ≤ j+1 and j ≤ i+1.
-/

open Finset UBound UPacket

theorem ulam_flat_gap_distance {n : ℕ} {S : Pool n} {a b : Word n} {i j : ℕ}
    (long : S.card+1 ≤ ulam_lcs n a b)
    (one : ∀ x ∉ S, rk a S x = i)
    (two : ∀ x ∉ S, rk b S x = j)
    (z : Fin n)
    (rev : ∀ x ∉ S, ∀ y ∉ S, x ≠ z → y ≠ z → pos a x < pos a y → pos b y < pos b x) :
    i ≤ j+1 ∧ j ≤ i+1 := by
  obtain ⟨D,sub,dc,same⟩ := deletion a b univ
  let L := (univ : Pool n) \ D
  have co : Same a b L := same
  have big : S.card + 1 ≤ L.card := by
    have lim : ulam_lcs n a b ≤ n := by
      apply Finset.sup_le
      intro T _
      simpa using card_le_univ T
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin,dc,dist_univ]
    omega
  have small : ((L \ S) \ {z}).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨h,xz⟩ := mem_sdiff.mp hx
    obtain ⟨g,yz⟩ := mem_sdiff.mp hy
    obtain ⟨xl,xs⟩ := mem_sdiff.mp h
    obtain ⟨yl,ys⟩ := mem_sdiff.mp g
    rw [mem_singleton] at xz yz
    rcases lt_trichotomy (pos a x) (pos a y) with lt|eq|gt
    · exact (((co x xl y yl).mp lt).asymm (rev x xs y ys xz yz lt)).elim
    · exact pos_inj a eq
    exact (((co y yl x xl).mp gt).asymm (rev y ys x xs yz xz gt)).elim
  have exc : ((L \ S) ∩ {z}).card ≤ 1 :=
    (card_le_card inter_subset_right).trans_eq (card_singleton z)
  have rem := card_sdiff_add_card_inter (L \ S) {z}
  have count := card_sdiff_add_card_inter L S
  have le := card_le_card (show L ∩ S ⊆ S from inter_subset_right)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L \ S).card by omega)
  obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
  have left := match_rank (S := S) co xl
  have right := match_rank (S := S) co.symm xl
  rw [one x xs,two x xs] at left right
  omega
