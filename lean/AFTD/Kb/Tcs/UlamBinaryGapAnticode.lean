import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCyclicAnticode
import AFTD.Kb.Tcs.UlamSparseGapAlignment
import AFTD.Kb.Tcs.UlamSparseGapRigidity
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamTwoPacketTest
import AFTD.Kb.Tcs.UlamComplementaryGapCollision
import AFTD.Kb.Tcs.UlamDisjointGapConflict
import AFTD.Kb.Tcs.UlamOrderedGapVote
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamPacketPair

/-!
# ulam_binary_gap_anticode

Topic: combinatorics   Node: c75fd1a6bd22

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/cyclic-3959.md

Let S be a pool of marks with 4 ≤ S.card < n. Let F be a family of words on Fin n satisfying UBound.Anti F (n − (S.card+1)) and UGapTurn.Paired S F, meaning for every word p and subset A of Fin n there is a row in F that orders ordinary labels according to p within each gap, placing the ordinary labels belonging to A at some gap r and all the other ordinary labels at gap r+2 modulo S.card+1. Then F.card ≤ n.descFactorial (n − (S.card+1)). Also, if F.card = n.descFactorial (n − (S.card+1)), there exist x outside S and a word w with F = UBound.cylinder w (Finset.univ ∖ insert x S).
-/

set_option maxHeartbeats 800000
namespace UGapTurn
open UBound Finset UPacket
variable {n : ℕ} {S : Pool n} {a b : Word n}

lemma recover_pair (co : Same a b S) (fit : Fits S a b) (r : Gap S)
    (sh : ∀ x ∉ S, slot S a x = slot S b x + r)
    (hit : ∃ x ∉ S, rk a S x = rk b S x) : a = b := by
  obtain ⟨x,xs,e⟩ := hit
  have zr : r = 0 := add_left_cancel (a:=slot S b x) (by
    rw [add_zero,← sh _ xs]
    exact Fin.ext e)
  have eq (y) (ys : y ∉ S) : rk a S y = rk b S y :=
    congrArg Fin.val (show slot S a y = slot S b y by rw [sh _ ys,zr,add_zero])
  obtain ⟨c,_,cc,rev⟩ := arrange a 1 S id (fun _ h => h)
  refine recover (f:=id) (c:=c) co ⟨cc,rev⟩ ⟨fun y ys => ?_,?_⟩ (fun _ _ _ _ e => e)
  · rw [cc _ ys,eq _ ys]
  intro y ys z zs same l
  exact rev y ys z zs (by rw [eq _ ys,eq _ zs,same]) ((fit _ ys _ zs same).mp l)

lemma apart_pair {F : Fam n} {i : Gap S} (m : Frame S F i) : Apart S F := by
  intro a af b bf r sh fit
  apply recover_pair (m.common _ af _ bf) fit r sh
  let A := (rest S).filter (fun y => rk a S y = i.val)
  let B := (rest S).filter (fun y => rk b S y = i.val)
  have wa : Win S F i a A :=
    ⟨a,af,fun _ _ _ _ _ => Iff.rfl,fun y ys => by simp [A,rest,ys]⟩
  have wb : Win S F i a B := ⟨b,bf,fit,fun y ys => by simp [B,rest,ys]⟩
  obtain ⟨x,hx⟩ := win_inter m wa wb
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  have first := mem_filter.mp xa
  exact ⟨x,(mem_sdiff.mp first.1).2,first.2.trans (mem_filter.mp xb).2.symm⟩
end UGapTurn
open UBound Finset UGapTurn

theorem ulam_binary_gap_anticode {n : ℕ} (S : Pool n) (sc : 4 ≤ S.card) (sn : S.card < n)
    (F : Fam n) (ha : Anti F (n-(S.card+1))) (cov : UGapTurn.Paired S F) :
    F.card ≤ n.descFactorial (n-(S.card+1)) ∧
    (F.card = n.descFactorial (n-(S.card+1)) →
      ∃ x ∉ S, ∃ w : Word n, F = cylinder w (univ \ insert x S)) := by
  have h : UGapTurn.Long S F := by
    intro a af b bf
    have := ha _ af _ bf
    rwa [Nat.sub_sub_self sn] at this
  obtain ⟨i,co,used,flat⟩ := ulam_sparse_gap_alignment S sc sn F h cov
  exact ulam_cyclic_anticode S sc sn F ha (apart_pair (i:=i) ⟨sc,h,cov,co,used,flat⟩)
