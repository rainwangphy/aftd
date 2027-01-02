import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamLayoutNeighborExpansion
import AFTD.Kb.Tcs.UlamFewHolesLayoutRate
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLayoutRigidity

/-!
# ulam_layout_local_rate

Topic: combinatorics   Node: 80c93e435d6b

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

For each natural t at least 39 there exists a positive natural M with the following property. For every natural n, every S of type UBound.Pool n (a finset of labels in Fin n) with S.card = t and every F of type UBound.Fam n with UBound.Anti F (n−t), if M times (UGapNeighbors.holes S F).card is strictly less than n.descFactorial (n−t), then both conclusions hold. Twice F.card plus (UGapNeighbors.holes S F).card is at most twice n.descFactorial (n−t). Also, if n.descFactorial (n−t) ≤ F.card then some w of type UBound.Word n satisfies F = UBound.cylinder w (Finset.univ ∖ S).
-/

open UBound Finset UGapSpin UGapNeighbors
set_option maxHeartbeats 500000

theorem ulam_layout_local_rate (t : ℕ) (ht : 39 ≤ t) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ S : Pool n, S.card = t → ∀ F : Fam n, Anti F (n-t) →
      M * (UGapNeighbors.holes S F).card < n.descFactorial (n-t) →
      2 * F.card + (UGapNeighbors.holes S F).card ≤ 2 * n.descFactorial (n-t) ∧
      (n.descFactorial (n-t) ≤ F.card → ∃ w : Word n, F = cylinder w (univ \ S)) := by
  obtain ⟨M,hm,exp⟩ := ulam_layout_neighbor_expansion t ht (2*t.factorial)
    (Nat.mul_pos (by decide) (Nat.factorial_pos _))
  refine ⟨M,hm,?_⟩
  intro n S st F ha small
  have pay := ulam_few_holes_layout_rate S st F ha exp small
  choose g hg eq using rep_full S
  refine ⟨pay,fun big => ?_⟩
  have same : (UGapNeighbors.holes S F) = ∅ := card_eq_zero.mp (by omega)
  apply ulam_full_layout_rigidity S (by omega) F (by rwa [st])
  intro p
  have ne : (UGapSpin.line S F (g p)).Nonempty := by
    by_contra no
    have y : g p ∈ UGapNeighbors.holes S F := UGapNeighbors.missing.mpr ⟨hg p,not_nonempty_iff_eq_empty.mp no⟩
    rw [same] at y
    exact notMem_empty _ y
  obtain ⟨q,hq⟩ := ne
  obtain ⟨qf,r⟩ := mem_line.mp hq
  exact ⟨q,qf,(eq p).trans r⟩
