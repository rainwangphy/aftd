import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnOfBalancedIntersections
import AFTD.Kb.Tcs.QuarticPairFlexibilityOfThreeDeletions
import AFTD.Kb.Tcs.QuarticTriangleEdgePins
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticThreeEdgeParity
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticSixCutOddTriples
import AFTD.Kb.Tcs.QuarticSixCutResidueOfOnto
import AFTD.Kb.Tcs.QuarticThirdMomentByOmissions
import AFTD.Kb.Tcs.QuarticSingleOmissionSlope
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticOddDirectionsAfterThreeExclusions
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C

/-!
# quartic_odd_omission_criterion

Topic: graphs   Node: 6c7dd77d3aef

Provenance: original. Related work: OP-3798. Consequences of the double-deletion identity and third moment transfer in this campaign. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 for the ordinary even parity and https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ for second moments.

Let I be a finite type with decidable equality and G a simple graph on I with decidable adjacency. Suppose G is connected and regular of degree four, with at least five vertices. Let p be an edge and use the binary space pinned G p of even edge sets missing p. Take a vertex v of I. Assume Nat.card (unord (drop G v) SimpleGraph.IsTree) % 4 = 2, where unord (drop G v) SimpleGraph.IsTree is the set of unordered partitions of the edges after deleting v into two spanning trees. For a pinned word z, an omission at vertex i is a pinned x whose projection in coding G reg p hc at i is zero and for which exactly two pinned words y have every local determinant with x zero and the local determinant with z at i zero. Count an omission once for each such i. For binary linear forms s,f,g on pinned G p, second and third denote sums of products of their indicated two or three values over pinned x with dec x.val in parts G tour, meaning both colors are connected spanning 2-regular graphs. The quantity omitted G reg p hc z s f g is the sum of s(x)f(x)g(x) on the omissions for z. The quantity wt G p z is the sum of all edge bits of z. All sums take values in F, the field with two elements. Let e and f be distinct edges, and put s equal to the binary sum bitAt G p e + bitAt G p f. Use the graph definitions of Q3798Graph, the binary field F from Q3798Fourier, and bitAt, wt and omitted from Q3798Fiber. The following two conditions are equivalent. First, for any pinned word z with wt G p z = 1 (odd cardinality), there exist edges j,k, possibly equal, for which the sum omitted G reg p hc z s (bitAt G p j) (bitAt G p k) is nonzero. Second, for each binary value b there exist edges j,k, possibly equal, for which an odd number of pinned words x have both colors tours, s(x) equal to b, and both the j and the k bit set. In the second condition the tested sum is over all x in pinned G p and is required to differ from zero in F. Its term is x.val j * x.val k if dec x.val ∈ parts G tour and s x = b, and zero otherwise.
-/

set_option maxHeartbeats 5800000
set_option maxRecDepth 3900
namespace Q3798Odd
open Finset Q3798Fourier Q3798Graph Q3798Fiber
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

include reg hc in
lemma diagonal (n : 5≤Fintype.card I) (f : Test (pinned G p)) :
    second G p f f=0 := by
  have transform : second G p f f = ∑ x, Q3798Fiber.weight (meetB G p) f x := by
    unfold second
    refine sum_congr rfl fun x _=>?_
    rw [wgraph G reg p hc n]
    split
    · exact (by decide : ∀ a:F,a*a=a) _
    rfl
  rw [transform]
  unfold Q3798Fiber.weight
  rw [sum_comm]
  refine sum_eq_zero fun y _=>?_
  obtain ⟨t,nt,ht⟩ := nontriv G reg p hc y
  apply Q3798Fourier.pair_off _ nt
  intro x
  rw [meetComm G p (x+t),map_add,ht,add_zero,meetComm G p y]

def slice (s : Test (pinned G p)) (b : F) (j k : G.edgeSet) : F :=
  ∑ x : pinned G p, if dec x.val∈parts G tour ∧ s x=b then x.val j*x.val k else 0

lemma formula (s : Test (pinned G p)) (b : F) (j k : G.edgeSet) :
    slice G p s b j k =
       third G p s (bitAt G p j) (bitAt G p k)+(1+b)*second G p (bitAt G p j) (bitAt G p k) := by
  unfold slice third second
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _=>?_
  by_cases h : dec x.val∈parts G tour
  · simp only [h,true_and,if_true]
    exact (by decide : ∀ u v a b:F,(if a=b then u*v else 0)=a*u*v+(1+b)*(u*v))
      (x.val j) (x.val k) (s x) b
  simp [h]

include reg hc in
lemma detect (n : 5≤Fintype.card I) (s : Test (pinned G p)) (z : pinned G p)
    (w : wt G p z=1) (b : F) (h : s z=1+b) :
    (∃ j k : G.edgeSet, omitted G reg p hc z s (bitAt G p j) (bitAt G p k) ≠ 0) ↔
    (∃ j k : G.edgeSet, slice G p s b j k ≠ 0) := by
  have eq (j k : G.edgeSet) : omitted G reg p hc z s (bitAt G p j) (bitAt G p k) =
      slice G p s b j k + bitAt G p j z*second G p s (bitAt G p k) +
      bitAt G p k z*second G p s (bitAt G p j) := by
    have t := quartic_third_moment_by_omissions G reg p hc n s (bitAt G p j) (bitAt G p k) z
    rw [w,one_mul,h] at t
    rw [formula,t]
    exact (by decide : ∀ a b c d:F,d=a+b+c+d+a+b+c) _ _ _ _
  by_cases flat : ∀ j, second G p s (bitAt G p j)=0
  · simp_rw [eq,flat,mul_zero,add_zero]
  push Not at flat
  obtain ⟨j,nj⟩ := flat
  have d : third G p s (bitAt G p j) (bitAt G p j)=second G p s (bitAt G p j) := by
    refine sum_congr rfl fun x _=>?_
    split
    · exact (by decide : ∀ a b:F,a*b*b=a*b) _ _
    rfl
  have v : slice G p s b j j ≠ 0 := by
    rw [formula,d,diagonal G reg p hc n,mul_zero,add_zero]
    exact nj
  refine iff_of_true ⟨j,j,?_⟩ ⟨j,j,v⟩
  rw [eq,add_assoc,dbl,add_zero]
  exact v

end
end Q3798Odd

open Q3798Graph Q3798Fourier Q3798Fiber in
open scoped Classical in
theorem quartic_odd_omission_criterion {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (v : I)
    (m : Nat.card (unord (drop G v) SimpleGraph.IsTree)%4=2)
    (e f : G.edgeSet) (ne : e≠f) :
    let s := bitAt G p e + bitAt G p f
    (∀ z : pinned G p, wt G p z=1 → ∃ j k : G.edgeSet,
      omitted G reg p hc z s (bitAt G p j) (bitAt G p k) ≠ 0) ↔
    (∀ b : F, ∃ j k : G.edgeSet,
      (∑ x : pinned G p, if dec x.val∈parts G tour ∧ s x=b then x.val j*x.val k else 0) ≠ 0) := by
  intro s
  constructor
  · intro h b
    obtain ⟨z,w,t⟩ := (quartic_odd_directions_after_three_exclusions G reg p hc n v m).2 e f ne (1+b)
    exact (Q3798Odd.detect G reg p hc n s z w b t).mp (h z w)
  intro h z w
  exact (Q3798Odd.detect G reg p hc n s z w (1+s z)
    ((by decide : ∀ a:F,a=1+(1+a)) _)).mpr (h (1+s z))
