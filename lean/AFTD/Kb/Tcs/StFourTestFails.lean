import AFTD.Prelude

/-!
# st_four_test_fails

Topic: graphs   Node: 165b47d1e3f1

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103364,103366,103367.

STFour.six lists seven rows of three disjoint blocks using six labels. Every row has distinct labels on each side and STFour.blocked holds, excluding the two-row two-donor reconnections checked by STFour.success. STFour.lines gives ten distinct triples on nine labels with at most one common label between any two.
-/

namespace STFour

abbrev Block := ℕ × ℕ × ℕ

-- Each entry gives a block index and its two flank labels.
def six : List (List Block) :=
  [[(0,0,2),(2,2,4),(20,1,0)],[(8,5,0),(10,0,5),(17,3,1)],
   [(4,2,4),(14,1,3),(18,3,2)],[(5,2,4),(7,1,0),(12,5,3)],
   [(3,2,4),(15,5,3),(19,1,0)],[(1,1,2),(6,4,0),(13,5,3)],
   [(9,4,0),(11,5,3),(16,3,1)]]

def lines : List (List ℕ) :=
  [[0,3,6],[1,4,7],[2,5,8],[0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6],[0,1,2]]

def options (j : ℕ) (B : List Block) : List Block :=
  B.flatMap fun t => [(t.1,t.2.1,j),(t.1,j,t.2.2)]

def pairs (j : ℕ) (B : List Block) : List (Block × Block) :=
  let o := options j B
  o.flatMap fun a => (o.filter fun b => a.1 < b.1).map fun b => (a,b)

def route (xs : List ℕ) : ℕ → ℕ → Bool
  | 0, i => i == 8
  | k+1, i => if i ≥ 8 then false else
    match ((List.range 8).find? fun j => i != j && xs[i]? == xs[j]?) with
    | none => false
    | some j => if j%2 == 0 then j != 0 && route xs k (j-1) else route xs k (j+1)

def place (t : Block) : List Block → List Block
  | [] => [t]
  | u :: v => if t.1 < u.1 then t :: u :: v else u :: place t v

def success (a b : Block × Block) : Bool :=
  let cuts := place a.1 (place a.2 (place b.1 [b.2]))
  let ends := cuts.flatMap fun t => [t.2.1,t.2.2]
  ends.all (fun x => (ends.filter fun y => y == x).length == 2) && route ends 4 0

def blocked : Bool :=
  six.all (fun a => six.all (fun b =>
    a == b || (pairs 6 a).all (fun s => (pairs 7 b).all fun t => !(success s t))))

end STFour

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem st_four_test_fails :
    STFour.six.length = 7 ∧
    (STFour.six.flatMap (List.map Prod.fst)).Nodup ∧
    (∀ t ∈ STFour.six, t.length = 3 ∧ (t.map fun b => b.2.1).Nodup ∧
      (t.map fun b => b.2.2).Nodup ∧ ∀ b ∈ t, b.1 < 21 ∧ b.2.1 < 6 ∧ b.2.2 < 6) ∧
    STFour.blocked = true ∧
    STFour.lines.length = 10 ∧ STFour.lines.Nodup ∧
    (∀ t ∈ STFour.lines, t.length = 3 ∧ t.Nodup ∧ (∀ i ∈ t, i < 9) ∧
      ∀ u ∈ STFour.lines, t ≠ u → (t.filter fun i => u.contains i).length ≤ 1) := by
  decide +kernel
