import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamAdaptiveFixedGap

/-!
# not_ulam_trace_triangle

Topic: combinatorics   Node: 348f0faf37df

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/directed-deletions.md. The auxiliary statement is not asserted by those papers.

It is false that for all n≥3 and every list F of distinct permutations of 0 through n−1 with every two sharing an ordered triple, the graph UTraceTest.edges n F contains a triangle. For each cut S count the distinct pairs of restrictions to S and its complement. An edge x<y requires twice the sum of these counts over cuts containing x and omitting y to be at least (n+1) times the length of F.
-/

open UAdaptiveTest
namespace UTraceTest

def legal (n : ℕ) (F : List Order) : Bool :=
  decide F.Nodup && F.all fun w => decide (w.Perm (List.range n))

def tally (F : List Order) (S : Order) : ℕ :=
  (F.map fun w => (w.filter fun i => S.contains i,
    w.filter fun i => !S.contains i)).eraseDups.length

def value (n : ℕ) (F : List Order) (x y : ℕ) : ℕ :=
  (((List.range n).sublists.filter fun s => s.contains x && !s.contains y).map
    (tally F)).sum

def edges (n : ℕ) (F : List Order) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun x => ((List.range n).filter fun y =>
    decide (x < y) && decide ((n+1)*F.length ≤ 2 * value n F x y)).map fun y => (x,y)

def good (E : List (ℕ × ℕ)) : Bool :=
  E.any fun a => E.any fun b => a.2 == b.1 && E.contains (a.1,b.2)

def star : List Order :=
  [[0,1,2,3,4],[0,1,3,2,4],[0,2,1,3,4],[0,2,3,1,4],[0,3,1,2,4],
   [1,0,2,3,4],[1,0,3,2,4],[1,2,0,3,4],[1,2,3,0,4],[1,3,0,2,4],
   [2,0,1,3,4],[3,0,1,2,4]]

end UTraceTest
open UTraceTest
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem not_ulam_trace_triangle :
    ¬ (∀ (n : ℕ) (F : List Order), 3 ≤ n → legal n F = true →
        full F = true → good (edges n F) = true) := by
  intro h
  have ok : legal 5 star = true := by decide
  have anti : full star = true := by decide
  have e : edges 5 star = [(0,4),(1,4),(2,4),(3,4)] := by decide
  have u := h 5 star (by decide) ok anti
  rw [e] at u
  revert u
  decide
