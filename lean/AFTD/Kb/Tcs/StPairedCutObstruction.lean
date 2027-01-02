import AFTD.Prelude

/-!
# st_paired_cut_obstruction

Topic: graphs   Node: 412b85b8b2ea

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Auxiliary test for st_crowded_triples in state/campaigns/revised_st_conjecture.md. Experiments 103648 and 103649.

The explicit STPairCuts.blocks has four middle labels, each occurring twice with distinct left labels and distinct right labels among three donors. For every choice per middle of leaving it unused or selecting one of its incident cuts at each of its two occurrences, STPairCuts.success is false. This tests for a nonempty cut list with each used label occurring twice and a traversal following all links from the first left port to the last right port.
-/

namespace STPairCuts
abbrev Block := ℕ × ℕ × ℕ
abbrev Cut := ℕ × ℕ

-- The middle labels are numbered 0 through 3. Add three at a cut
-- to distinguish them from the donors numbered 0 through 2.
def blocks : List Block :=
  [(0,0,1),(1,0,2),(1,1,2),(2,2,1),(2,3,1),(1,3,0),(1,2,0),(0,1,1)]

def inputs (w : List Block) : Prop :=
  w.length = 8 ∧ (∀ z ∈ w, z.1 < 3 ∧ z.2.1 < 4 ∧ z.2.2 < 3) ∧
    ∀ t : Fin 4, let l := w.filter fun z => z.2.1 == t.val
                 l.length = 2 ∧ (l.map Prod.fst).Nodup ∧ (l.map fun z => z.2.2).Nodup

-- For a middle choose zero for no cuts. Otherwise 1,2,3,4 encode
-- left-left, left-right, right-left, right-right respectively.
def select (code : List ℕ) (seen : List ℕ) : List Block → List Cut
  | [] => []
  | (a,i,b) :: xs =>
    let j := (code[i]?).getD 0
    let rest := select code (i :: seen) xs
    if j == 0 then rest else
    let side := if seen.contains i then (j-1)%2 else (j-1)/2
    (if side == 0 then (a,3+i) else (3+i,b)) :: rest

def trace (xs : List ℕ) : ℕ → ℕ → Bool
  | 0, u => u == xs.length
  | r+1, u =>
    if u ≥ xs.length then false else
    match (List.range xs.length).find? (fun v => u != v && xs[u]? == xs[v]?) with
    | none => false
    | some v => if v%2 == 0 then v != 0 && trace xs r (v-1) else trace xs r (v+1)

def success (w : List Block) (a b c d : Fin 5) : Bool :=
  let cuts := select [a.val,b.val,c.val,d.val] [] w
  let xs := cuts.flatMap fun e => [e.1,e.2]
  !cuts.isEmpty && xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
    trace xs cuts.length 0

end STPairCuts

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem st_paired_cut_obstruction :
    STPairCuts.inputs STPairCuts.blocks ∧
    (∀ a b c d : Fin 5, STPairCuts.success STPairCuts.blocks a b c d = false) := by
  unfold STPairCuts.inputs
  decide +kernel
