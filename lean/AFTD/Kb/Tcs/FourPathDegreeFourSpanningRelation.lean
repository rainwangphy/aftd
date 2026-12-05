import AFTD.Prelude
import AFTD.Kb.Tcs.Vertices

/-!
# four_path_degree_four_spanning_relation

Topic: graphs   Node: 57f88ea49c3e

Provenance: helper lemma. Auxiliary observable and obstruction analysis for OP-2803. For rooted branch polynomials, arXiv:2302.08394v3, Theorem 9 and Proposition 11.

On the four-site unit path, put one mandatory token at each endpoint and add four tokens. Count distinct permutations of the six sites by their complete sequences of prefix span sizes. The columns of extra multisets 0011, 0023, 0222 sum to the columns of 0013, 0022, 0111, at every record. These six multisets are in distinct reflection orbits.
-/

/-- Enumerate distinct permutations of an attachment multiset. Keep the smallest and
largest site so far. The next hull has exactly hi-lo+1 vertices on a unit path. -/
def fourPathWordCodes (c : List ℕ) (lo hi code : ℕ) : ℕ → List ℕ
  | 0 => [code]
  | r+1 => (List.range 4).flatMap (fun i => if c.getD i 0 = 0 then [] else
      let lo' := min lo i
      let hi' := max hi i
      fourPathWordCodes (c.set i (c.getD i 0 - 1)) lo' hi' (5*code + (hi'+1-lo')) r)

def fourPathColumn (a b c d : ℕ) : List ℕ :=
  fourPathWordCodes [a+1,b,c,d+1] 4 0 0 (2+a+b+c+d)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in

open Finset SimpleGraph in
theorem four_path_degree_four_spanning_relation (w : ℕ) :
    (fourPathColumn 2 2 0 0).count w + (fourPathColumn 2 0 1 1).count w +
      (fourPathColumn 1 0 3 0).count w =
    (fourPathColumn 2 1 0 1).count w + (fourPathColumn 2 0 2 0).count w +
      (fourPathColumn 1 3 0 0).count w := by
  let A := fourPathColumn 2 2 0 0 ++ fourPathColumn 2 0 1 1 ++ fourPathColumn 1 0 3 0
  let B := fourPathColumn 2 1 0 1 ++ fourPathColumn 2 0 2 0 ++ fourPathColumn 1 3 0 0
  have he : List.insertionSort (· ≤ ·) A = List.insertionSort (· ≤ ·) B := by decide +kernel
  have hp := (List.perm_insertionSort (· ≤ ·) A).symm.trans (he ▸ List.perm_insertionSort (· ≤ ·) B)
  simpa [A,B,List.count_append,Nat.add_assoc] using hp.count_eq w
