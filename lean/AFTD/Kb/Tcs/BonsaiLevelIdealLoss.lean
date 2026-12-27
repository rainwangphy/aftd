import AFTD.Prelude

/-!
# bonsai_level_ideal_loss

Topic: combinatorics   Node: 19246de4c0e2

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Experiment 81348. An obstruction to dropping separation when using only the level ideal data.

For every natural k there are two rooted trees of order 16+k, inequivalent under permutations of siblings, having identical multisets at every depth of pairs consisting of the outdegree and the rooted ideal polynomial of the descendant subtree. They therefore also have equal outdegree multisets and equal sums of these ideal polynomials by level.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiIdealTie
open Polynomial
set_option maxHeartbeats 800000

/-- A forest is an ordered list of trees. A first tree is specified by its
forest of children. The relation below forgets all sibling orders. -/
inductive Forest where
  | nil
  | node (children rest : Forest)

open Forest

def tree (p : Forest) : Forest := node p nil

inductive Iso : Forest → Forest → Prop where
  | refl (p) : Iso p p
  | symm {p q} : Iso p q → Iso q p
  | trans {p q r} : Iso p q → Iso q r → Iso p r
  | node {p q u v} : Iso p q → Iso u v → Iso (Forest.node p u) (Forest.node q v)
  | swap (p q u) : Iso (Forest.node p (Forest.node q u)) (Forest.node q (Forest.node p u))

def size : Forest → ℕ
  | nil => 0
  | node p s => 1 + size p + size s

def width : Forest → ℕ
  | nil => 0
  | node _ s => 1 + width s

/-- Evaluate the normalized forest form at q=v=2. -/
def score : Forest → ℕ
  | nil => 1
  | node p s => (2 + 2 * score p) * score s

lemma score_iso {p q : Forest} (h : Iso p q) : score p = score q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | node _ _ a b => rw [score,score,a,b]
  | swap => simp only [score]; ring

noncomputable section

def ideals : Forest → Polynomial ℤ
  | nil => 1
  | node p s => (1 + X * ideals p) * ideals s

/-- Depth zero is the level of the roots. Each vertex contributes its
outdegree and the ideal polynomial of its entire descendant tree. -/
def census : Forest → ℕ → Multiset (ℕ × Polynomial ℤ)
  | nil, _ => 0
  | node p s, 0 => {(width p, 1 + X * ideals p)} + census s 0
  | node p s, d+1 => census p d + census s (d+1)

def degrees (p : Forest) (d : ℕ) := (census p d).map Prod.fst
def levelIdeals (p : Forest) (d : ℕ) := ((census p d).map Prod.snd).sum

def aligned (p q : Forest) :=
  width p = width q ∧ ideals p = ideals q ∧ ∀ d, census p d = census q d

lemma aligned.cap {p q : Forest} (h : aligned p q) : aligned (tree p) (tree q) := by
  obtain ⟨w,e,a⟩ := h
  refine ⟨rfl,by simp [tree,ideals,e],?_⟩
  intro d
  cases d <;> simp [tree,census,w,e,a]

/-- Put an extra leaf in the first component only. -/
def pair (p q : Forest) := node (node nil p) (tree q)

lemma exchange (p q : Forest) (w : width p = width q) (e : ideals p = ideals q) :
    aligned (pair p q) (pair q p) := by
  refine ⟨rfl,by simp [pair,tree,ideals,e],?_⟩
  intro d
  cases d with
  | zero => simp [pair,tree,census,width,ideals,w,e]
  | succ d => cases d <;> simp [pair,tree,census,add_assoc,add_left_comm,add_comm]

-- The two forests on six vertices have the same ideal polynomial.
def leaf := tree nil
def p := node leaf (tree (tree (node nil leaf)))
def q := node nil (tree (node nil (tree (tree leaf))))

lemma same_ideals : ideals p = ideals q := by
  simp only [p,q,leaf,tree,ideals]
  ring

lemma witness (k : ℕ) :
    ∃ a b : Forest, size (tree a) = 16+k ∧ size (tree b) = 16+k ∧
      aligned (tree a) (tree b) ∧ score (tree a) ≠ score (tree b) := by
  induction k with
  | zero =>
    exact ⟨pair p q,pair q p,by decide,by decide,
      (exchange p q rfl same_ideals).cap,by decide⟩
  | succ k ih =>
    obtain ⟨a,b,sa,sb,e,ne⟩ := ih
    refine ⟨tree a,tree b,?_,?_,e.cap,?_⟩
    · change 1 + size (tree a) + 0 = _
      omega
    · change 1 + size (tree b) + 0 = _
      omega
    · change (2 + 2 * score (tree a)) * 1 ≠ (2 + 2 * score (tree b)) * 1
      omega

end
end BonsaiIdealTie

open BonsaiIdealTie in
theorem bonsai_level_ideal_loss (k : ℕ) :
    ∃ a b : Forest, size (tree a) = 16+k ∧ size (tree b) = 16+k ∧
      (∀ d, census (tree a) d = census (tree b) d ∧
        degrees (tree a) d = degrees (tree b) d ∧
        levelIdeals (tree a) d = levelIdeals (tree b) d) ∧
      ¬ Iso (tree a) (tree b) := by
  obtain ⟨a,b,sa,sb,⟨_,_,h⟩,ne⟩ := witness k
  refine ⟨a,b,sa,sb,fun d => ⟨h d,?_,?_⟩,fun t => ne (score_iso t)⟩
  · rw [degrees,degrees,h d]
  · rw [levelIdeals,levelIdeals,h d]
