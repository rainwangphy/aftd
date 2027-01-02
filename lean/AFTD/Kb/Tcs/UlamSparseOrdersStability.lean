import AFTD.Prelude
import AFTD.Kb.Tcs.UlamHeavyOrderSelection
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtensionWeights
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamThreeLevelSum
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_sparse_orders_stability

Topic: combinatorics   Node: b36a4bf1766a

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let t≥3 be natural and let Q be a pool of t+1 labels in Fin n. Let F be a family of words on Fin n with UBound.Anti F (n−t). Suppose (F.image (fun a => UPoint.read a Q)).card < 2*t. Then there are x in Q and a word p on Fin n such that (F ∖ UBound.cylinder p (Finset.univ ∖ Q.erase x)).card is at most 2*t*(4*t+1)*(n.descFactorial (n−t) − F.card).
-/

open UBound UPoint Finset
set_option maxHeartbeats 640000

theorem ulam_sparse_orders_stability {n t : ℕ} (ht : 3 ≤ t) (Q : Pool n)
    (size : Q.card = t+1) (F : Fam n) (ha : Anti F (n-t))
    (few : (F.image (fun a => UPoint.read a Q)).card < 2*t) :
    ∃ x ∈ Q, ∃ p : Word n, (F \ cylinder p (univ \ Q.erase x)).card ≤
      2*t*(4*t+1)*(n.descFactorial (n-t) - F.card) := by
  classical
  obtain ⟨L,T,f,w,posL,total,short,maps,agrees,sep,sum,sw,cap,pair⟩ :=
    UOrderCount.slices ht Q size F ha
  let D := n.descFactorial (n-t) - F.card
  have bound := (ulam_twice_order_anticode ht Q size F ha few.le).1
  have mass : D + (∑ a ∈ T, w a) = (t+1)*L := by
    rw [sum,← total]
    exact Nat.sub_add_cancel bound
  obtain ⟨x,xq,p,heavy⟩ := ulam_heavy_order_selection ht Q size T sep (short.trans_lt few)
    w cap (fun a h b g d => (pair _ h _ g d).le) mass
  let E := F \ cylinder p (univ \ Q.erase x)
  have sub : E ⊆ F := sdiff_subset
  have light (a) (h : a ∈ T) :
      (E.filter fun b => f b = a).card ≤ (4*t+1)*D := by
    by_cases low : w a ≤ (4*t+1)*D
    · rw [sw a] at low
      exact (card_le_card (filter_subset_filter _ sub)).trans low
    have all := heavy a h (lt_of_not_ge low)
    have z : E.filter (fun b => f b = a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro b hb eq
      have same := ((agrees b (sub hb)).mono (erase_subset x Q)).trans (eq.symm ▸ all :
        Same (f b) p (Q.erase x))
      exact (mem_sdiff.mp hb).2 (mem_cylinder.mpr (by simpa using same))
    simp [z]
  refine ⟨x,xq,p,?_⟩
  change E.card ≤ 2*t*(4*t+1)*D
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo f ↑E ↑T from fun _ h => maps (sub h))]
  refine (sum_le_sum light).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul,mul_assoc (2*t)]
  exact Nat.mul_le_mul_right _ (short.trans few.le)
