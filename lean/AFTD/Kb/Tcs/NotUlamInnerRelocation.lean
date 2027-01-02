import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# not_ulam_inner_relocation

Topic: combinatorics   Node: 5fdab1b90a2a

Provenance: original. Related work: OP-4544, IN-4026. Proposed induction for the common first witness route to t=3 of Conjecture 1 in arXiv:2403.02276 and the question in arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/relocation.md. This refutes an auxiliary strengthening, independent of those papers.

It is false that for all natural n at least three and all Boolean rules H on lists of natural numbers satisfying URelocate.odd n H = true, URelocate.cost n 1 H plus twice URelocate.paired n H is at most URelocate.cost n 0 H. Use all permutations of 0 through n-1. The odd condition requires H to differ on each word and its reverse. Count accepted words whose interior reversal is also accepted in paired. The cost at k counts critical letter occurrences in accepted words, leaving the first k and last k positions fixed. A letter in the remaining positions is critical if some reinsertion in the same range makes the rule reject.
-/

set_option maxRecDepth 6000
set_option maxHeartbeats 1300000

namespace URelocate
abbrev Row := List ℕ
def allRows (n : ℕ) : List Row := (List.range n).permutations'

def reflected (n : ℕ) (w : Row) : Row :=
  w.take 1 ++ ((w.drop 1).take (n-2)).reverse ++ w.drop (n-1)

def critical (n k : ℕ) (H : Row → Bool) (w : Row) : ℕ :=
  let labels := (w.drop k).take (n-2*k)
  (labels.filter fun i =>
    (List.range (n-2*k)).any fun j => !H ((w.erase i).insertIdx (k+j) i)).length

def cost (n k : ℕ) (H : Row → Bool) : ℕ :=
  (((allRows n).filter H).map (critical n k H)).sum

def paired (n : ℕ) (H : Row → Bool) : ℕ :=
  ((allRows n).filter fun w => H w && H (reflected n w)).length

def odd (n : ℕ) (H : Row → Bool) : Bool :=
  (allRows n).all fun w => H w != H w.reverse

-- a,x,b,c,d,e have labels 0,1,2,3,4,5 in the preferred orientation.
-- Inside a pair of endpoints use the order a,x,e,b,c,d.
private def trial : Row → Bool
  | [u,p,q,r,s,v] =>
    let order := [0,1,5,2,3,4].filter (fun i : ℕ => i != u && i != v)
    match order with
    | [y,b,c,_] =>
      let extreme := p == y || s == y
      let middle := if p == y || q == y then r else q
      let choice := if extreme then middle != b else
          middle == b || (((u == 0 && v == 5) || (u == 5 && v == 0)) && middle == c)
      choice == decide (u < v)
    | _ => false
  | _ => false

private lemma odd_trial : odd 6 trial = true := by decide +kernel
private lemma pairs_trial : paired 6 trial = 360 := by decide +kernel
private lemma inside_trial : cost 6 1 trial = 1432 := by decide +kernel
private lemma global_trial : cost 6 0 trial = 2148 := by decide +kernel

end URelocate

open URelocate

theorem not_ulam_inner_relocation :
    ¬ (∀ n : ℕ, 3 ≤ n → ∀ H : Row → Bool, odd n H = true →
      cost n 1 H + 2 * paired n H ≤ cost n 0 H) := by
  intro hyp
  have f := hyp 6 (by decide) trial odd_trial
  rw [inside_trial,pairs_trial,global_trial] at f
  omega
