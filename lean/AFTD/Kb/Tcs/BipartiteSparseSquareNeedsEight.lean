import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePinnedSquareRequiresSix

/-!
# bipartite_sparse_square_needs_eight

Topic: graphs   Node: 7c566dd84604

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425. Sparse-board limitation on the proposed six-link method, experiments 93154 and 93158. See the session 5 note on switches attached along triangles.

Consider the specified schedule on rows 0 through 7 with arbitrary blanks. Its first eleven columns have two disjoint directed matches each. Four further columns have one fixed match apiece. All vertices in a column are distinct and contained in one of the five specified four-element bags. At mask zero, each row occurs equally often as source and target. Mask bit i reverses the assignment of the two targets in column i. Cancel reverse matches from the flattened list using PinnedSquare.cancel. The uncanceled list initially is [(3,0),(2,3),(0,1),(1,2)]. No finite sequence of single-bit toggles starting at zero with at most six uncanceled matches after each step can reach an empty list. At budget eight such a sequence reaches mask 2047, with empty uncanceled list.
-/

namespace GapTree
abbrev Arc := ℕ × ℕ
def pairs : List (Arc × Arc) :=
  [((2,1),(3,0)),((2,3),(1,0)),((5,1),(4,0)),((5,4),(0,1)),((4,5),(0,1)),
   ((1,6),(2,4)),((6,4),(1,2)),((6,1),(2,4)),((7,0),(4,2)),((0,7),(4,2)),((7,2),(0,4))]
def fixed : List Arc := [(1,5),(4,6),(1,2),(2,7)]
def column (u : ℕ) (i : ℕ) (e : Arc × Arc) : List Arc :=
  if u.testBit i then [(e.1.1,e.2.2),(e.2.1,e.1.2)] else [e.1,e.2]
def schedule (u : ℕ) := (pairs.mapIdx (column u)).flatten ++ fixed
def excess (u : ℕ) := PinnedSquare.cancel (schedule u)
def toggle (u : ℕ) (i : Fin 11) : ℕ := u ^^^ (1 <<< i.val)
def move (k u v : ℕ) : Prop := (∃ i, v = toggle u i) ∧ (excess v).length ≤ k
def bags : List (List ℕ) := [[0,1,2,3],[0,1,2,4],[0,1,4,5],[1,2,4,6],[2,0,4,7]]
def fits (x : List Arc) := (x.map Prod.fst ++ x.map Prod.snd).Nodup ∧
  ∃ t ∈ bags, ∀ i ∈ x.map Prod.fst ++ x.map Prod.snd, i ∈ t
def good : Prop :=
  pairs.length = 11 ∧ fixed.length = 4 ∧ (∀ e ∈ pairs, fits [e.1,e.2]) ∧
  (∀ e ∈ fixed, fits [e]) ∧ ∀ i : Fin 8,
    ((schedule 0).map Prod.fst).count i.val = ((schedule 0).map Prod.snd).count i.val
def closed : List ℕ := [0,1,2,3,8,16,64,80,128]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma test : ∀ u ∈ closed, excess u ≠ [] ∧
    ∀ i, (excess (toggle u i)).length ≤ 6 → toggle u i ∈ closed := by
  decide +kernel

lemma stuck : ¬ ∃ u, Relation.ReflTransGen (move 6) 0 u ∧ excess u = [] := by
  rintro ⟨u,h,e⟩
  have hu : u ∈ closed := by
    clear e
    induction h with
    | refl => decide
    | tail h s ih =>
      obtain ⟨⟨i,rfl⟩,le⟩ := s
      exact (test _ ih).2 i le
  exact (test _ hu).1 e

def run : ℕ → List (Fin 11) → ℕ
  | u, [] => u
  | u, i::is => run (toggle u i) is
def below (k : ℕ) : ℕ → List (Fin 11) → Prop
  | _, [] => True
  | u, i::is => (excess (toggle u i)).length ≤ k ∧ below k (toggle u i) is
lemma path {k u : ℕ} {L : List (Fin 11)} (h : below k u L) :
    Relation.ReflTransGen (move k) u (run u L) := by
  induction L generalizing u with
  | nil => exact Relation.ReflTransGen.refl
  | cons i is ih =>
    rw [below] at h
    exact Relation.ReflTransGen.head ⟨⟨i,rfl⟩,h.1⟩ (ih h.2)

end GapTree

open GapTree in
theorem bipartite_sparse_square_needs_eight :
    GapTree.good ∧ GapTree.excess 0 = [(3,0),(2,3),(0,1),(1,2)] ∧
    (¬ ∃ u, Relation.ReflTransGen (GapTree.move 6) 0 u ∧ GapTree.excess u = []) ∧
    Relation.ReflTransGen (GapTree.move 8) 0 2047 ∧ GapTree.excess 2047 = [] := by
  refine ⟨?_,by decide +kernel,GapTree.stuck,?_,by decide +kernel⟩
  · unfold GapTree.good GapTree.fits
    decide +kernel
  · let L : List (Fin 11) := [0,1,3,4,2,6,5,7,8,9,10]
    have e : GapTree.run 0 L = 2047 := by decide +kernel
    rw [← e]
    apply GapTree.path (L := L)
    dsimp [L]
    simp only [GapTree.below]
    decide +kernel
