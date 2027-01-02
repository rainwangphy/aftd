import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamFiveListTarget
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_five_list_links

Topic: combinatorics   Node: 17c1deec82bf

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

If a five-list row encodes a layout, any order-preserving shuffle at any one of its four merger edges gives a layout linked to the original. Every two fillings sharing t letters in order must induce the same order on the t marks.
-/

set_option maxHeartbeats 900000

namespace UGapFive
open UBound UPacket UAllMarks UGapSpin UGapNeighbors Finset
variable {n m : ℕ} {S : Pool n}

lemma force_marks {p q : Word n} (f : Outside S → Fin 5)
    (rev : ∀ x y : Outside S, f x = f y → pos p x.val < pos p y.val → pos q y.val < pos q x.val)
    (sep : ∀ x : Outside S, rk p S x.val + 6 ≤ rk q S x.val ∨
                            rk q S x.val + 6 ≤ rk p S x.val) : Linked S p q := by
  intro a b ap bq long
  obtain ⟨D,du,dc,h⟩ := deletion a b univ
  let L : Pool n := univ \ D
  have co : Same a b L := h
  have big : S.card ≤ L.card := by
    have sn : S.card ≤ n := by simpa using card_le_univ S
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin,dc,dist_univ]
    omega
  have lift (x) (hx : x ∈ L \ S) : x ∈ (univ \ S : Pool n) :=
    mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have step (x) (hx : x ∈ L \ S) (y) (hy : y ∈ L \ S)
      (eq : f ⟨x,lift x hx⟩ = f ⟨y,lift y hy⟩) (lt : pos a x < pos a y) : False := by
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
    have sb := (co x xl y yl).mp lt
    rw [← ap x xs,← ap y ys] at lt
    rw [← bq x xs,← bq y ys] at sb
    exact sb.asymm (rev _ _ eq lt)
  let g : ↥(L \ S : Pool n) → Fin 5 := fun x => f ⟨x.val,lift _ x.property⟩
  have small : (L \ S).card ≤ 5 := by
    have inj : Function.Injective g := by
      intro x y eq
      rcases lt_trichotomy (pos a x.val) (pos a y.val) with h|h|h
      · exact (step x.val x.property y.val y.property eq h).elim
      · exact Subtype.ext (pos_inj a h)
      exact (step y.val y.property x.val x.property eq.symm h).elim
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g inj
  have sub : L ⊆ S := by
    intro x hx
    by_contra xs
    have ab := match_rank (S:=S) co hx
    have ba := match_rank (S:=S) co.symm hx
    have cnt := card_sdiff_add_card_inter L S
    have far : rk p S x + 6 ≤ rk q S x ∨ rk q S x + 6 ≤ rk p S x :=
      sep ⟨x,by simp [xs]⟩
    rw [rank_layout ap x xs,rank_layout bq x xs] at far
    omega
  exact co.mono (eq_of_subset_of_card_le sub big).symm.subset

end UGapFive
open Finset UBound UPacket UGapFive UFourGaps UGapNeighbors

theorem ulam_five_list_links {n m : ℕ} {S : Pool n} {P : UGapFive.Plan S.card} (E : UGapFive.Book S P m)
    (e : Fin 4) {p q : Word n} {u : UGapFive.Outside S} {v : Row m} (enc : UGapFive.Encoded S P E p u v)
    {r : Fin m → ℕ} (ord : ∀ i j, v.1 i = v.1 j → (r i < r j ↔ pos v.2 i < pos v.2 j))
    (rep : UGapFive.Represents E e (merged e v) r q) : UGapNeighbors.Linked S p q := by
  apply UGapFive.force_marks (fun x => v.1 (E (.inl x)))
  · intro x y eq lt
    exact (rep.order y x (congrArg (merge e) eq.symm)).mpr
      ((ord _ _ eq.symm).mpr (enc.rev x y eq lt))
  intro x
  have range := P.pick_range (idx_bounds p u x).2.2
  rw [← enc.label x] at range
  have b := idx_bounds p u x
  have far := P.far e (v.1 (E (.inl x))) _ (UGapFive.key_le E e (merged e v) r x)
  rw [rep.gap]
  unfold UGapFive.slot
  change rk p S x.val + 6 ≤ P.dst e (merge e (v.1 (E (.inl x)))) _ ∨
      P.dst e (merge e (v.1 (E (.inl x)))) _ + 6 ≤ rk p S x.val
  omega
