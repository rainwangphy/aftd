import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPivotFamily
import AFTD.Kb.Tcs.UlamDesignConditioned
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_pivot_fixed

Topic: combinatorics   Node: 65797163ec94

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Connect the conditioned bound to projections for not_ulam_no_drop_projection_sum.

A subfamily of the pivot example containing row 293 and having distinct pairwise triple-sharing projections off 6 has at most 72 members.
-/

namespace UPivot
open Finset UBound

def bit (x y z : X) := x.val + 7*y.val + 49*z.val
def inc (p : P) (x y z : X) : Bool := decide (p x < p y ∧ p y < p z)

private lemma contains (i : Z) (u v w : X) (hu : u ≠ 6) (hv : v ≠ 6) (hw : w ≠ 6)
    (a : (row i).symm u < (row i).symm v) (b : (row i).symm v < (row i).symm w) :
    (tags i).testBit (bit u v w) := by
  have test : ∀ j : Z, ∀ x y z : X, x ≠ 6 → y ≠ 6 → z ≠ 6 →
      inc (position j) x y z → (tags j).testBit (bit x y z) := by decide +kernel
  exact test i u v w hu hv hw (decide_eq_true ⟨a,b⟩)

noncomputable def traces (G : Fam 7) := univ.filter fun i => row i ∈ G

lemma memTr {G : Fam 7} {i : Z} : i ∈ traces G ↔ row i ∈ G := by simp [traces]

lemma tr_card {G : Fam 7} (sub : G ⊆ F) : (traces G).card = G.card := by
  rw [← card_image_of_injective _ inj]
  apply congrArg Finset.card
  ext a
  constructor
  · rintro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact memTr.mp hi
  · intro ha
    have af := sub ha
    rw [rowsF] at af
    obtain ⟨i,_,rfl⟩ := mem_image.mp af
    exact mem_image.mpr ⟨_,memTr.mpr ha,rfl⟩

lemma hits {G : Fam 7} (good : Good G 6) (i : Z) (hi : i ∈ traces G)
    (j : Z) (hj : j ∈ traces G) : tags i &&& tags j ≠ 0 := by
  by_cases eq : i = j
  · subst j
    exact (by decide +kernel : ∀ a : Z, tags a &&& tags a ≠ 0) i
  obtain ⟨x,y,z,hx,hy,hz,xi,yi,xj,yj⟩ :=
    (good.2 _ (memTr.mp hi) _ (memTr.mp hj) (inj.ne eq)).2
  intro he
  have h := congrArg (fun n : ℕ => n.testBit (bit x y z)) he
  simp only [Nat.testBit_and,contains i x y z hx hy hz xi yi,
    contains j x y z hx hy hz xj yj] at h
  simp at h

lemma fixed {G : Fam 7} (good : Good G 6) (has : row 293 ∈ G) : G.card ≤ 72 := by
  have short : ∀ i : Z, i ≠ 293 → tags i &&& tags 293 ≠ 0 → i.val < 293 := by
    decide +kernel
  have lt := ulam_design_conditioned ((traces G).erase 293)
    (fun i hi => short i (mem_erase.mp hi).1
      (hits good i (mem_erase.mp hi).2 293 (memTr.mpr has)))
    (fun i hi j hj => hits good i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
  rw [card_erase_of_mem (memTr.mpr has),tr_card good.1] at lt
  omega

end UPivot

open UBound Finset UPivot

theorem ulam_pivot_fixed (G : Fam 7) (h : Good G 6) (h0 : row 293 ∈ G) :
    G.card ≤ 72 := by
  exact UPivot.fixed h h0
