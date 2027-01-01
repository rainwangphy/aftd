import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrderedBlocks
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_block_representation

Topic: combinatorics   Node: dab4df328e85

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Limit of the block hypothesis used for ulam_ordered_blocks. Experiment 97469.

Pairwise agreement in relative order on at least n−d letters, for n−d at least three, does not ensure that one can choose n−d successive blocks in each row with corresponding blocks always meeting.
-/

namespace UThreeRows
open UBound Finset
abbrev I := Fin 3
abbrev X := Fin 5
def mat : I → X → X :=
  ![![0,1,3,4,2],![0,1,4,2,3],![0,2,3,4,1]]
def ranks : I → X → X :=
  ![![0,1,4,2,3],![0,1,3,4,2],![0,4,1,2,3]]
def row (i : I) : Word 5 where
  toFun := mat i
  invFun := ranks i
  left_inv := (by decide +kernel : ∀ j x, ranks j (mat j x) = x) i
  right_inv := (by decide +kernel : ∀ j x, mat j (ranks j x) = x) i

lemma near (i : I) : UBound.dist (1 : Word 5) (row i) univ ≤ 1 := by
  have h : ∀ j : I, ∃ z : X, ∀ x y : X, x ≠ z → y ≠ z →
      (x < y ↔ ranks j x < ranks j y) := by decide +kernel
  obtain ⟨z,hz⟩ := h i
  rw [← card_singleton z]
  apply dist_le
  intro x hx y hy
  exact hz x y (by simpa using hx) (by simpa using hy)

def family : Fam 5 := univ.image row
lemma member (i : I) : row i ∈ family := mem_image_of_mem _ (mem_univ i)

def share (i j : I) (x y z : X) : Prop :=
  ranks i x < ranks i y ∧ ranks i y < ranks i z ∧
  ranks j x < ranks j y ∧ ranks j y < ranks j z

end UThreeRows
open UBound Finset UThreeRows

theorem not_ulam_block_representation :
    ¬ (∀ (n d : ℕ) (hd : d + 2 < n) (F : Fam n), Anti F d →
      ∃ B : Word n → Fin (n-d) → Pool n, USeg.Ordered F B ∧ USeg.Overlap F B) := by
  intro h
  have small : Anti family 2 := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have le := (dist_triangle (row i) (1 : Word 5) (row j) univ).trans
      (Nat.add_le_add ((dist_symm ..).trans_le (near i)) (near j))
    rw [dist_univ] at le
    omega
  obtain ⟨B,ordered,common⟩ := h 5 2 (by decide) family small
  have take (i j : I) : ∃ x y z, share i j x y z ∧
      y ∈ B (row i) 1 ∧ z ∈ B (row i) 2 := by
    obtain ⟨x,xi,xj⟩ := common _ (member i) _ (member j) 0
    obtain ⟨y,yi,yj⟩ := common _ (member i) _ (member j) 1
    obtain ⟨z,zi,zj⟩ := common _ (member i) _ (member j) 2
    exact ⟨x,y,z,⟨ordered _ (member i) 0 1 (by decide) _ xi _ yi,
      ordered _ (member i) 1 2 (by decide) _ yi _ zi,
      ordered _ (member j) 0 1 (by decide) _ xj _ yj,
      ordered _ (member j) 1 2 (by decide) _ yj _ zj⟩,yi,zi⟩
  obtain ⟨a,b,c,ab,hb,_⟩ := take 0 2
  obtain ⟨e,f,g,ef,hf,_⟩ := take 1 2
  obtain ⟨z,u,v⟩ := common _ (member 0) _ (member 1) 2
  have p : b = 3 := (by unfold share; decide +kernel :
    ∀ x y z, share 0 2 x y z → y = 3) a b c ab
  have q : f = 2 := (by unfold share; decide +kernel :
    ∀ x y z, share 1 2 x y z → y = 2) e f g ef
  subst b f
  have chk : ∀ w, ranks 0 3 < ranks 0 w → ranks 1 2 < ranks 1 w → False := by decide +kernel
  exact chk z (ordered _ (member 0) 1 2 (by decide) _ hb _ u)
    (ordered _ (member 1) 1 2 (by decide) _ hf _ v)
