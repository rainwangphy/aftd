import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_two_packet_test

Topic: combinatorics   Node: 1ed8d72f5f89

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Let S be a pool of marks, a and b two words with S.card + 1 ≤ ulam_lcs n a b, and i, j, k natural numbers. Assume rk a S x = i for every x outside S, and rk b S x equals j or k for every x outside S. Assume that for every x,y outside S with rk b S x = rk b S y, pos b x < pos b y implies pos a y < pos a x. Then i = j or i = k, and in addition if j+2 ≤ k or k+2 ≤ j then UBound.Same a b S.
-/

open Finset UBound UPacket

namespace UGapAnchor
variable {n : ℕ} {S L : Pool n} {a b : Word n} {x y z : Fin n}

private lemma same_side (eq : rk a S x = rk a S y) (zs : z ∈ S)
    (zx : pos a z < pos a x) : pos a z < pos a y := by
  by_contra! yz
  have lo := rk_mono (S := S) yz
  have hi := rk_strict zs zx
  omega

-- Two matched ordinary letters in a single gap of a still have the
-- same gap in b after restricting to the matched marks.
lemma retained (co : Same a b L) (xl : x ∈ L) (yl : y ∈ L)
    (eq : rk a S x = rk a S y) : rk b (L ∩ S) x = rk b (L ∩ S) y := by
  unfold rk
  apply congrArg Finset.card
  apply filter_congr
  intro z hz
  obtain ⟨zl,zs⟩ := mem_inter.mp hz
  rw [← co z zl x xl,← co z zl y yl]
  exact ⟨same_side eq zs,same_side eq.symm zs⟩

-- A matched subsequence uses at most one ordinary letter in each gap of b.
lemma separate (co : Same a b L)
    (rev : ∀ x ∉ S, ∀ y ∉ S, rk b S x = rk b S y →
      pos b x < pos b y → pos a y < pos a x) :
    Set.InjOn (rk b S) (↑(L \ S) : Set (Fin n)) := by
  intro x hx y hy eq
  obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
  obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
  rcases lt_trichotomy (pos b x) (pos b y) with lt|e|lt
  · exact (((co x xl y yl).mpr lt).asymm (rev x xs y ys eq lt)).elim
  · exact pos_inj b e
  exact (((co y yl x xl).mpr lt).asymm (rev y ys x xs eq.symm lt)).elim

end UGapAnchor

theorem ulam_two_packet_test {n : ℕ} {S : Pool n} {a b : Word n} {i j k : ℕ}
    (long : S.card + 1 ≤ ulam_lcs n a b)
    (one : ∀ x ∉ S, rk a S x = i)
    (two : ∀ x ∉ S, rk b S x = j ∨ rk b S x = k)
    (rev : ∀ x ∉ S, ∀ y ∉ S, rk b S x = rk b S y →
      pos b x < pos b y → pos a y < pos a x) :
    (i = j ∨ i = k) ∧ ((j+2 ≤ k ∨ k+2 ≤ j) → Same a b S) := by
  classical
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
  have inj := UGapAnchor.separate co rev
  have small : (L \ S).card ≤ 2 := by
    rw [← card_image_of_injOn inj]
    have bound : (L \ S).image (rk b S) ⊆ {j,k} := by
      refine image_subset_iff.mpr fun x hx => ?_
      rw [mem_insert,mem_singleton]
      exact two x (mem_sdiff.mp hx).2
    exact (card_le_card bound).trans ((card_insert_le _ _).trans (by simp))
  have count := card_sdiff_add_card_inter L S
  have le := card_le_card (show L ∩ S ⊆ S from inter_subset_right)
  by_cases full : S.card ≤ (L ∩ S).card
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L \ S).card by omega)
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    have a1 := match_rank (S := S) co xl
    have b1 := match_rank (S := S) co.symm xl
    have ax := one x xs
    have bx := two x xs
    have eq : L ∩ S = S := eq_of_subset_of_card_le inter_subset_right full
    exact ⟨by omega,fun _ => co.mono (eq.symm.subset.trans inter_subset_left)⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (L \ S).card by omega)
  have diff : rk b S x ≠ rk b S y := fun e => ne (inj hx hy e)
  obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
  obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
  have ax := one x xs
  have ay := one y ys
  have bx := two x xs
  have by' := two y ys
  have eq := UGapAnchor.retained co xl yl (ax.trans ay.symm)
  have dx := rank_delta b (show L ∩ S ⊆ S from inter_subset_right) x
  have dy := rank_delta b (show L ∩ S ⊆ S from inter_subset_right) y
  have a1 := match_rank (S := S) co xl
  have b1 := match_rank (S := S) co.symm xl
  have a2 := match_rank (S := S) co yl
  have b2 := match_rank (S := S) co.symm yl
  exact ⟨by omega,fun far => False.elim (by omega)⟩
