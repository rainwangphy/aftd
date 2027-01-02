import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamFiveBlocks

/-!
# ulam_five_list_recover

Topic: combinatorics   Node: 56ead25dfb51

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

Let two layouts at S be represented by their increasing mark fillings and each have a selected ordinary pivot. If they have the same encoding in the five-list scheme and the two pivots are placed in gaps with the same index, both the representatives and the pivots agree.
-/

set_option maxHeartbeats 750000

namespace UGapFive
open UBound UPacket UFourGaps UGapSpin Finset
variable {n m : ℕ} {S : Pool n} {P : Plan S.card} {E : Book S P m}
  {p q : Word n} {u v : Outside S} {r : Row m}

lemma less (h : Encoded S P E p u r) (k : Encoded S P E q v r) (x : Outside S) :
    idx p u x ≤ idx q v x := by
  by_contra! lt
  have e := (h.label x).symm.trans (k.label x)
  let i := P.pick (idx q v x)
  have a := P.pick_range (idx_bounds p u x).2.2
  rw [e] at a
  have b := P.pick_range (idx_bounds q v x).2.2
  let y : Flag P := ⟨i,⟨idx q v x - P.base i,by unfold i; omega⟩⟩
  have eq : r.1 (E (.inl x)) = y.1 := k.label x
  have l : P.base y.1 + y.2.val = idx q v x := by
    dsimp [y,i]
    omega
  have L := (h.cut x y eq).mpr (l.trans_lt lt)
  exact (k.cut x y eq).mp L |>.ne l

lemma ord (h : Encoded S P E p u r) (k : Encoded S P E q v r) (x y : Outside S)
    (lt : pos p x.val < pos p y.val) : pos q x.val < pos q y.val := by
  by_contra! le
  have ne : pos q y.val ≠ pos q x.val :=
    fun e => lt.ne (congrArg (pos p) (pos_inj q e).symm)
  have rev := lt_of_le_of_ne le ne
  have ix := le_antisymm (less h k x) (less k h x)
  have iy := le_antisymm (less h k y) (less k h y)
  have eq : idx p u x = idx p u y := le_antisymm (idx_mono u lt) (by
    rw [ix,iy]; exact idx_mono v rev)
  have c := (h.label x).trans ((congrArg P.pick eq).trans (h.label y).symm)
  exact (h.rev x y c lt).asymm (k.rev y x c.symm rev)

lemma split_pos (p : Word n) (S : Pool n) (x : Fin n) :
    rk p S x + rk p (univ \ S) x = pos p x := by
  unfold rk
  rw [← card_union_of_disjoint,← filter_union,show S ∪ (univ \ S) = univ by ext; simp,
    count_preceding]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff

lemma recover_gap (h : Encoded S P E p u r) (k : Encoded S P E q v r)
    (z : rk p S u.val = rk q S v.val) (x : Outside S) : rk p S x.val = rk q S x.val := by
  have eq := le_antisymm (less h k x) (less k h x)
  have a := rk_mono (a:=p) (S:=S) (x:=x.val) (y:=u.val)
  have b := rk_mono (a:=p) (S:=S) (x:=u.val) (y:=x.val)
  have c := rk_mono (a:=q) (S:=S) (x:=x.val) (y:=v.val)
  have d := rk_mono (a:=q) (S:=S) (x:=v.val) (y:=x.val)
  unfold idx at eq
  split_ifs at eq <;> omega

end UGapFive
open UGapFive UGapSpin UFourGaps UBound UPacket Finset

theorem ulam_five_list_recover {n m : ℕ} {S : Pool n} (P : UGapFive.Plan S.card) (E : UGapFive.Book S P m)
    (p q : Word n) (hp : p ∈ reps S) (hq : q ∈ reps S) (u v : UGapFive.Outside S)
    (r : Row m) (h : UGapFive.Encoded S P E p u r) (k : UGapFive.Encoded S P E q v r)
    (z : rk p S u.val = rk q S v.val) : p = q ∧ u = v := by
  have co : Agree S p q := by
    intro x xs
    let i : UGapFive.Outside S := ⟨x,by simp [xs]⟩
    have gap : rk p S x = rk q S x := UGapFive.recover_gap h k z i
    have rel : rk p (univ \ S) x = rk q (univ \ S) x := by
      unfold rk
      apply congrArg Finset.card
      apply filter_congr
      intro y hy
      exact ⟨UGapFive.ord h k ⟨y,hy⟩ i,UGapFive.ord k h ⟨y,hy⟩ i⟩
    rw [← UGapFive.split_pos p S,← UGapFive.split_pos q S,gap,rel]
  have eq := co.fill ((rep_iff.mp hp).trans (rep_iff.mp hq).symm)
  subst q
  refine ⟨rfl,Subtype.ext (pos_inj p ?_)⟩
  have ix := le_antisymm (UGapFive.less h k u) (UGapFive.less k h u)
  have iy := le_antisymm (UGapFive.less h k v) (UGapFive.less k h v)
  unfold idx at ix iy
  split_ifs at ix iy <;> omega
