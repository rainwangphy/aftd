import AFTD.Prelude

/-!
# st_matrix_obstruction

Topic: graphs   Node: 5c2a961e27f7

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103343,103346.

The ordered list STMatrix.exampleOrder consists of distinct pairs with both coordinates in 0 through 4 and all coordinate degrees three. Its cyclic differences are below three modulo five. For every choice of five indices in Fin 4 the STMatrix.wins test returns false on the list selected by STMatrix.pick.
-/

namespace STMatrix

abbrev Edge := ℕ × ℕ

def exampleOrder : List Edge :=
  [(0,0),(1,1),(0,1),(0,2),(1,3),(4,4),(3,4),(3,3),
   (2,3),(2,4),(2,2),(3,0),(4,1),(1,2),(4,0)]

def regular (e : List Edge) : Prop :=
  e.Nodup ∧ (∀ t ∈ e, t.1 < 5 ∧ t.2 < 5) ∧
  ∀ i : Fin 5, (e.filter fun t => t.1 == i.val).length = 3 ∧
    (e.filter fun t => t.2 == i.val).length = 3

-- At each left label either take no edges (choice 3) or omit one
-- of the three possible cyclic differences 0, 1, 2.
def pick (e : List Edge) (a b c d f : Fin 4) : List Edge :=
  let omitted := [a.val,b.val,c.val,d.val,f.val]
  e.filter fun t =>
    let j := omitted[t.1]?.getD 3
    decide (j < 3) && (t.2+5-t.1)%5 != j

def side (right : Bool) (e : Edge) : ℕ := if right then e.2 else e.1

-- The path must enter the first left endpoint and use every link.
-- Arriving at the other end of a left link moves back one cut.
-- A right link moves forward one cut. Stop at the last right endpoint.
def traceFlags (e : List Edge) : ℕ → ℕ → Bool → Bool
  | 0, pos, _ => pos == e.length
  | fuel+1, pos, right =>
    if pos ≥ e.length then false
    else
      let col := side right (e[pos]?.getD (5,5))
      let q := (List.range e.length).find? fun i =>
        i != pos && side right (e[i]?.getD (5,5)) == col
      match q with
      | none => false
      | some i => if right then traceFlags e fuel (i+1) false
                  else (i != 0 && traceFlags e fuel (i-1) true)

def wins (e : List Edge) : Bool :=
  !e.isEmpty && ((List.range 5).all fun i =>
    let k := (e.filter fun t => t.2 == i).length
    k == 0 || k == 2) && traceFlags e e.length 0 false

end STMatrix

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem st_matrix_obstruction :
    STMatrix.regular STMatrix.exampleOrder ∧
    (∀ t ∈ STMatrix.exampleOrder, (t.2+5-t.1)%5 < 3) ∧
    ∀ a b c d f : Fin 4,
      STMatrix.wins (STMatrix.pick STMatrix.exampleOrder a b c d f) = false := by
  unfold STMatrix.regular
  decide +kernel
