import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeelPlacement
import AFTD.Kb.Tcs.UlamPeelOpposite
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_peel_recover

Topic: combinatorics   Node: 63c772c8a08e

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Suppose two slot placements have the same source core order, injective common assignment of slots to target gaps, and the same resulting order on C union X. If the splitting labels are in X, the two source orders on C union X coincide and the two splitting labels are the same.
-/

set_option maxHeartbeats 1200000
open Finset UBound UPacket UPeel

theorem ulam_peel_recover {n : ℕ} {C X : Pool n} {a b a' b' w : Word n}
    {v v' : Fin n} (vx : v ∈ X) (vx' : v' ∈ X)
    (co : Same a a' C) (K : Finset ℕ)
    (seen : ∀ x ∈ X, part a C v x ∈ K)
    (seen' : ∀ x ∈ X, part a' C v' x ∈ K)
    {f : ℕ → ℕ} (inj : Set.InjOn f ↑K)
    (p : Placed C X a w b v f) (p' : Placed C X a' w b' v' f)
    (eq : Same b b' (C ∪ X)) : Same a a' (C ∪ X) ∧ v = v' := by
  have code (x) (hx : x ∈ X) : part a C v x = part a' C v' x := by
    apply inj (seen x hx) (seen' x hx)
    rw [← p.2.1 _ hx, ← p'.2.1 _ hx]
    exact rank_eq eq subset_union_left (mem_union_right _ hx)
  have rk_eq (x) (hx : x ∈ X) : rk a C x = rk a' C x := by
    rw [← half a C v x, ← half a' C v' x, code x hx]
  have test (x) (hx : x ∈ C) (y) (hy : y ∈ X) :
      pos a x < pos a y ↔ pos a' x < pos a' y := by
    rw [before hx, before hx a', rk_eq y hy, rank_eq co Subset.rfl hx]
  have mix (x) (hx : x ∈ X) (y) (hy : y ∈ X)
      (lt : pos a x < pos a y) (gt : pos a' y < pos a' x) : False := by
    have le := part_mono (v:=v) (C:=C) lt
    have ge := part_mono (v:=v') (C:=C) gt
    rw [code x hx, code y hy] at le
    have block := le.antisymm ge
    have h := p.2.2 x hx y hy (by rw [code x hx, code y hy,block]) lt
    exact (p'.2.2 y hy x hx block.symm gt).asymm
      ((eq _ (mem_union_right _ hy) _ (mem_union_right _ hx)).mp h)
  have same : Same a a' (C ∪ X) := by
    intro x hx y hy
    have one (x) (hx : x ∈ C ∪ X) (y) (hy : y ∈ C ∪ X)
        (lt : pos a x < pos a y) (gt : pos a' y < pos a' x) : False := by
      rcases mem_union.mp hx with xc|xx <;> rcases mem_union.mp hy with yc|yx
      · exact gt.asymm ((co _ xc _ yc).mp lt)
      · exact gt.asymm ((test _ xc _ yx).mp lt)
      · exact lt.asymm ((test _ yc _ xx).mpr gt)
      exact mix _ xx _ yx lt gt
    exact ⟨fun lt => lt_of_le_of_ne (le_of_not_gt (one _ hx _ hy lt))
        (fun h => lt.ne (congrArg (pos a) (pos_inj a' h))),
      fun gt => lt_of_le_of_ne (le_of_not_gt (fun lt => one _ hy _ hx lt gt))
        (fun h => gt.ne (congrArg (pos a') (pos_inj a h)))⟩
  refine ⟨same,?_⟩
  have u := code v vx
  have z := code v' vx'
  have a1 : pos a' v' ≤ pos a' v := by
    unfold part at u
    split_ifs at u <;> omega
  have a2 : pos a v ≤ pos a v' := by
    unfold part at z
    split_ifs at z <;> omega
  apply pos_inj a
  exact a2.antisymm (le_of_not_gt fun lt => a1.not_gt
    ((same v (mem_union_right _ vx) v' (mem_union_right _ vx')).mp lt))
