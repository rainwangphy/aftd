import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnIntersectionResidue
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticTurnBalanceIffOddSlice
import AFTD.Kb.Tcs.QuarticTwentyTwoTurnSlice

/-!
# not_quartic_turn_balanced_edge_tests

Topic: graphs   Node: 2ddc6cbc36ce

Provenance: original. Related work: refutes `quartic_turn_balanced_edge_tests`

The statement `quartic_turn_balanced_edge_tests` is false: The universal balanced intersection test with a local turn and two additional prescribed edge bits is false. On the graph of order 22, for a particular edge pair and the separating bit, no permitted choices of the three incident edges, nonzero even boundary mask away from the root, two extra edges and target bits can make the two ordered counts equal modulo four.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 4200

open Q3798Graph Q3798Fourier in
open scoped Classical in
theorem not_quartic_turn_balanced_edge_tests : ¬ (∀ {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I)
    (v : I) (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (e f : G.edgeSet) (ne : e ≠ f) (b : F), ∃ (p s t : G.edgeSet) (r : I → F) (i j : G.edgeSet) (c d : F),
      p∈star G v ∧ s∈star G v ∧ t∈star G v ∧ p≠s ∧ p≠t ∧ s≠t ∧
      r v=0 ∧ (∑ u,r u)=0 ∧ r≠0 ∧
      let D := fun x y : pinned G p =>
        (x.val s=0 ∧ x.val t=1) ∧ (y.val s=0 ∧ y.val t=1) ∧ bd G (x.val*y.val)=r
      let h := fun x : pinned G p =>
        x.val e+x.val f=b ∧ x.val i=c ∧ x.val j=d
      (∑ x,∑ y, if D x y ∧ h x ∧ h y then 1 else (0:ℕ)) % 4 =
      (∑ x,∑ y, if D x y ∧ ¬ h x ∧ ¬ h y then 1 else (0:ℕ)) % 4) := by
  classical
  let ind : Prop → ℕ := fun P => if P then 1 else 0
  have indEq (P : Prop) [Decidable P] : (if P then 1 else (0:ℕ)) = ind P := by
    by_cases h : P <;> simp [ind,h]
  intro H
  obtain ⟨G,D,hc,reg,m,_,q,e,f,ne,_,even⟩ := quartic_twenty_two_turn_slice
  let _ : DecidableRel G.Adj := D
  have n : 5 ≤ Fintype.card (Fin 22) := by decide
  obtain ⟨p,s,t,r,i,j,c,d,hp,hs,ht,ps,pt,st,rv,rs,nr,bal⟩ := H G reg hc n 0 m e f ne 1
  have crit := quartic_turn_balance_iff_odd_slice G reg hc n 0 p s t
    hp hs ht ps pt st r rv rs nr m (fun x => x.val e+x.val f=1 ∧ x.val i=c ∧ x.val j=d)
  have zero := even p s t i j c d hp hs ht ps pt st
  simp only [indEq] at crit bal zero
  have odd := crit.mp bal
  exact (show (0:ℕ) ≠ 1 by decide) (zero.symm.trans odd)
