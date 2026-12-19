import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTwoEdgeTreeMass
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticTwoEdgeDeletionSum
import AFTD.Kb.Tcs.QuarticDeletionRowEvenSet

/-!
# quartic_odd_flexible_stars

Topic: graphs   Node: d2a7004efd66

Provenance: original. Related work: OP-3798. Follows the three-edge identity https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ and tree-count congruence https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798/ . Compare https://arxiv.org/pdf/2304.05299 Theorem 5.17 and https://www.dpmms.cam.ac.uk/~agt2/HC.pdf Theorem 2.1.

Let G be a connected simple graph on a finite type I of n at least five vertices, regular of degree four. Fix any vertex v and any edge p. Write M for the number of unordered partitions of the edges of G minus v into two spanning trees on the remaining vertices. For any edge e let D(p,e) be zero if p and e have a common endpoint, including e=p, and otherwise the number of unordered partitions of all edges of G except p,e into two spanning trees on I. Let Y be the set of edges e with D(p,e) congruent to two modulo four. Let S be the set of vertices incident to exactly two edges in Y. Assume n is odd and M is congruent to two modulo four. The size of S is odd. For every i in S, p is not incident to i. For every pair e,f of edges incident to i with e in Y and f outside Y, the following three numbers are odd. They count edge subsets X of G for which the spanning subgraphs with edges X and its complement are both connected and 2-regular. In order, X must contain e,f and avoid p, contain f,p and avoid e, or contain p,e and avoid f.
-/

open Finset
set_option maxHeartbeats 5200000

open Q3798Graph in
open scoped Classical in
theorem quartic_odd_flexible_stars {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4)
    (hc : G.Connected) (n : 5 ≤ Fintype.card I) (odd : Odd (Fintype.card I))
    (v : I) (m : Nat.card (unord (drop G v) SimpleGraph.IsTree) % 4 = 2)
    (p : G.edgeSet) :
    let Y := Finset.univ.filter fun e : G.edgeSet => removedTrees G p e % 4 = 2
    let S := Finset.univ.filter fun i : I => (Y.filter fun e => i∈e.val).card = 2
    Odd S.card ∧ ∀ i ∈ S, i ∉ p.val ∧
      ∀ e ∈ star G i, ∀ f ∈ star G i, e∈Y → f∉Y →
        Odd (pinnedTours G p e f).card ∧ Odd (pinnedTours G e f p).card ∧
        Odd (pinnedTours G f p e).card := by
  intro Y S
  have H : Y ∈ family G ∧ 2*Y.card % 4 =
      (Fintype.card I * Nat.card (unord (drop G v) SimpleGraph.IsTree)) % 4 ∧
      S.card%2=Y.card%2 := quartic_deletion_row_even_set G reg hc n v p
  constructor
  · have r := H.2.1
    rw [Nat.mul_mod (Fintype.card I),m] at r
    rw [Nat.odd_iff,H.2.2]
    obtain ⟨k,hk⟩ := odd
    omega
  intro i hi
  have ni : i∉p.val := by
    intro ip
    have h := (mem_filter.mp hi).2
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (Y.filter fun e=>i∈e.val).card by omega)
    obtain ⟨hy,ie⟩ := mem_filter.mp he
    have q := (mem_filter.mp hy).2
    rw [removedTrees,if_pos (show ∃ j,j∈p.val ∧ j∈e.val from ⟨i,ip,ie⟩)] at q
    contradiction
  refine ⟨ni,?_⟩
  intro e he f hf ye yf
  have ie := (mem_star G i e).mp he
  have fi := (mem_star G i f).mp hf
  have pe : p≠e := fun a=>ni (a.symm ▸ ie)
  have pf : p≠f := fun a=>ni (a.symm ▸ fi)
  have ef : e≠f := fun a=>yf (a ▸ ye)
  have de := (mem_filter.mp ye).2
  have df := (Q3798Sum.evenEntry G reg hc p n f).resolve_right fun eq => yf (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have r : removedTrees G e f=0 := if_pos (show ∃ j,j∈e.val ∧ j∈f.val from ⟨i,ie,fi⟩)
  have a := quartic_three_edge_parity G reg hc n p e f pe pf ef
  have b := quartic_three_edge_parity G reg hc n e f p ef pe.symm pf.symm
  have t := quartic_three_edge_parity G reg hc n f p e pf.symm ef.symm pe
  rw [removed_comm G e p,removed_comm G f p] at b
  rw [removed_comm G f p,removed_comm G f e] at t
  refine ⟨?_,?_,?_⟩ <;> rw [Nat.odd_iff] <;> omega
