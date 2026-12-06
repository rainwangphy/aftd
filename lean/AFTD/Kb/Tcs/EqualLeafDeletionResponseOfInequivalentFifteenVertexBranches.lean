import AFTD.Prelude

/-!
# equal_leaf_deletion_response_of_inequivalent_fifteen_vertex_branches

Topic: graphs   Node: 7695ba3ad206

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

Two rooted fifteen-vertex binary branches have identical rational leaf-deletion transfer response at every rational input, while their counts of same-degree sibling pairs one level below the root differ. This is the algebraic component of the thirty-one-site single-mark collision.
-/

namespace LeafDeletionSwitch
inductive Tree where
  | leaf
  | one (a : Tree)
  | two (a b : Tree)
  deriving DecidableEq
open Tree
def size : Tree → ℕ
  | leaf => 1
  | one a => 1+size a
  | two a b => 1+size a+size b
noncomputable def transfer (z : ℚ) (s : ℕ) : ℚ := (s : ℚ)/(z-(s : ℚ))
noncomputable def response (z : ℚ) : Tree → ℚ
  | leaf => 1
  | one a => 1+transfer z (size a)*response z a
  | two a b => 1+transfer z (size a)*response z a+transfer z (size b)*response z b

def edgeCountAtRoot : Tree → ℕ
  | leaf => 0
  | one _ => 1
  | two _ _ => 2

def twoUniform : Tree → ℕ
  | two a b => if edgeCountAtRoot a=edgeCountAtRoot b then 1 else 0
  | _ => 0

def uniformGrandchildren : Tree → ℕ
  | leaf => 0
  | one a => twoUniform a
  | two a b => twoUniform a+twoUniform b

def P := one (one leaf)
def Q := two leaf leaf
def grouped := two (two P P) (two Q Q)
def crossed := two (two P Q) (two P Q)
end LeafDeletionSwitch

open LeafDeletionSwitch in
theorem equal_leaf_deletion_response_of_inequivalent_fifteen_vertex_branches :
    size grouped=15 ∧ size crossed=15 ∧ uniformGrandchildren grouped=2 ∧
    uniformGrandchildren crossed=0 ∧ ∀ z : ℚ,response z grouped=response z crossed := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro z
  change 1+transfer z 7*(1+transfer z 3*response z P+transfer z 3*response z P)+
    transfer z 7*(1+transfer z 3*response z Q+transfer z 3*response z Q)=
    1+transfer z 7*(1+transfer z 3*response z P+transfer z 3*response z Q)+
    transfer z 7*(1+transfer z 3*response z P+transfer z 3*response z Q)
  ring
