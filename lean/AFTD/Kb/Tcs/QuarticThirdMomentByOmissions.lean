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
import AFTD.Kb.Tcs.QuarticTwoPinOmissionTransfer
import AFTD.Kb.Tcs.QuarticOmissionCrossingTransfer
import AFTD.Kb.Tcs.QuarticHalfCrossingIdentity
import AFTD.Kb.Tcs.QuarticDoubleDeletionCycleParity
import AFTD.Kb.Tcs.QuarticBoundarySlopeReciprocity
import AFTD.Kb.Tcs.QuarticSingleOmissionSlope
import AFTD.Kb.Tcs.F

/-!
# quartic_third_moment_by_omissions

Topic: graphs   Node: 23285dd95ba4

Provenance: original. Related work: OP-3798. Derived here from the parity of one affine fiber with two edge tests. Compare https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=5 on even counts and https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798-2/ on the second moment.

Let I be a finite type with decidable equality and G a simple graph on I with decidable adjacency. Suppose G is connected and regular of degree four, with at least five vertices. Let p be an edge and use the binary space pinned G p of even edge sets missing p. For a pinned word z, an omission at vertex i is a pinned x whose projection in coding G reg p hc at i is zero and for which exactly two pinned words y have every local determinant with x zero and the local determinant with z at i zero. Count an omission once for each such i. For binary linear forms s,f,g on pinned G p, second and third denote sums of products of their indicated two or three values over pinned x with dec x.val in parts G tour, meaning both colors are connected spanning 2-regular graphs. The quantity omitted G reg p hc z s f g is the sum of s(x)f(x)g(x) on the omissions for z. The quantity wt G p z is the sum of all edge bits of z. All sums take values in F, the field with two elements. For every s,f,g and every pinned z, wt G p z times third G p s f g equals s(z) times second G p f g plus f(z) times second G p s g plus g(z) times second G p s f plus omitted G reg p hc z s f g.
-/

set_option maxHeartbeats 5800000
set_option maxRecDepth 3900
namespace Q3798Fiber
open Finset Q3798Fourier Q3798Plane Q3798Graph
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) (p : G.edgeSet) (hc : G.Connected)

def second (f g : Test (pinned G p)) : F :=
  ∑ x : pinned G p, if dec x.val∈parts G tour then f x*g x else 0

def third (s f g : Test (pinned G p)) : F :=
  ∑ x : pinned G p, if dec x.val∈parts G tour then s x*f x*g x else 0

def omitted (z : pinned G p) (s f g : Test (pinned G p)) : F :=
  ∑ i,∑ x : pinned G p, f x*g x*atOmission G reg p hc s z x i

end
end Q3798Fiber

open Q3798Graph Q3798Fourier Q3798Fiber in
open Finset in
open scoped Classical in
theorem quartic_third_moment_by_omissions {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 4) (p : G.edgeSet)
    (hc : G.Connected) (n : 5≤Fintype.card I) (s f g : Test (pinned G p)) (z : pinned G p) :
    wt G p z*third G p s f g =
      s z*second G p f g + f z*second G p s g + g z*second G p s f +
        omitted G reg p hc z s f g := by
  haveI : Nonempty I := hc.nonempty
  have e := quartic_boundary_slope_reciprocity (meetB G p) (edgeB G) (bitAt G p) (order G reg p hc)
    (meetEven G p) (meetComm G p) (nontriv G reg p hc) (edgeEven G) (expansion G p) f g s z
  have a : (∑ x : pinned G p, f x*g x*tangent G p s z x) =
      wt G p z*third G p s f g + s z*second G p f g + omitted G reg p hc z s f g := by
    unfold third second omitted
    conv => rhs;rhs;rw [sum_comm]
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _=>?_
    by_cases d : x=0
    · subst x;simp
    rw [quartic_single_omission_slope G reg p hc n s z x d,mul_add,mul_sum]
    split <;> ring
  have b : (∑ x,s x*(f z*weight (meetB G p) g x+g z*weight (meetB G p) f x)) =
      f z*second G p s g + g z*second G p s f := by
    unfold second
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x _=>?_
    rw [wgraph G reg p hc n,wgraph G reg p hc n]
    split <;> ring
  exact (by decide : ∀ a b c d e:F,a+b+e=c+d→a=b+c+d+e) _ _ _ _ _ (a.symm.trans (e.trans b))
