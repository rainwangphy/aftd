import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFiveListTransfer
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_layout_neighbor_expansion

Topic: combinatorics   Node: bbad45277267

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

For every natural t at least 39 and every positive natural k there exists a positive natural M with UGapNeighbors.Expansion t k M. In this condition Y contains all layouts linked to any member of X. It states that M times the size of Y strictly less than n!/t! implies k times the size of X is at most the size of Y, uniformly over the ambient alphabet. Two layouts are linked if fillings sharing t letters in order must induce the same order on the t marks.
-/

set_option maxHeartbeats 850000
namespace UGapFive
open Finset UBound UGapSpin UGapNeighbors
variable {n : ℕ}

lemma end_link (S : Pool n) (s : S.card = n) (p : Word n) : Linked S p p := by
  intro a b _ _ long
  obtain ⟨D,du,dc,co⟩ := deletion a b univ
  rw [dist_univ] at dc
  have e : D = ∅ := card_eq_zero.mp (by omega)
  rw [e,sdiff_empty] at co
  exact co.mono (subset_univ _)

lemma charge (d t k p x y r h : ℕ) (dp : 0 < d) (pp : 0 < p)
    (a : d*x ≤ (t+1)*r) (b : h ≤ p*y)
    (est : (t+1)*(t+1)*p*k*r ≤ (d+t-2)*h) :
    k*x ≤ y := by
  have le : d+t-2 ≤ d*(t+1) := by
    have := Nat.mul_le_mul_right t dp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d*(t+1)*p by positivity)
  calc
    d*(t+1)*p*(k*x) = (d*x)*((t+1)*p*k) := by ring
    _ ≤ ((t+1)*r)*((t+1)*p*k) := Nat.mul_le_mul_right _ a
    _ = (t+1)*(t+1)*p*k*r := by ring
    _ ≤ (d+t-2)*h := est
    _ ≤ (d*(t+1))*(p*y) := Nat.mul_le_mul le b
    _ = d*(t+1)*p*y := by ring

end UGapFive
open Finset UBound UGapSpin UGapNeighbors UGapFive

theorem ulam_layout_neighbor_expansion (t : ℕ) (ht : 39 ≤ t) (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ UGapNeighbors.Expansion t k M := by
  have pp : 0 < UGapFive.price t := by unfold UGapFive.price; positivity
  obtain ⟨M,mp,bound⟩ := ulam_five_blocks ((t+1)*(t+1)*UGapFive.price t*k) (by positivity)
  refine ⟨M*UGapFive.price t,by positivity,?_⟩
  intro n S st X xs Y _ targeted few
  have tn : t ≤ n := by simpa [st] using card_le_univ S
  by_cases eq : n = t
  · have em : X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have py := targeted p hp p (xs hp) (UGapFive.end_link S (by omega) p)
      have pos := card_pos.mpr (show Y.Nonempty from ⟨p,py⟩)
      have positiveCount : 0 < M*UGapFive.price t*Y.card := by positivity
      rw [show n-t=0 by omega,Nat.descFactorial_zero] at few
      omega
    simp [em]
  obtain ⟨P⟩ := ulam_five_list_placement S.card (by omega)
  obtain ⟨E⟩ := UGapFive.book S P (by omega)
  obtain ⟨T,H,a,b,c⟩ := ulam_five_list_transfer P E X Y xs targeted
  rw [st] at a b
  have small : M*H.card < (n-3+3).factorial := by
    rw [Nat.sub_add_cancel (by omega)]
    have fac := Nat.factorial_mul_descFactorial (show n-t ≤ n by omega)
    have p := Nat.factorial_pos (n-(n-t))
    have le : n.descFactorial (n-t) ≤ n.factorial := by
      conv_rhs => rw [← fac]
      exact Nat.le_mul_of_pos_left _ p
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M b) (by rw [← mul_assoc]; exact few.trans_le le)
  have d := bound T H small c
  rw [show n-3+1 = n-t+t-2 by omega] at d
  exact UGapFive.charge (n-t) t k (UGapFive.price t) X.card Y.card T.card H.card
    (by omega) pp a b d
