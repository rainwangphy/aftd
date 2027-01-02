import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRelabelingAnticode

/-!
# not_ulam_major_ball_class

Topic: combinatorics   Node: e973fd575396

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/tags-4048.md

The following assertion is false. Suppose t≥5, n≥t+1 and F is a family of permutations sharing t letters in order in pairs. Suppose the restrictions to a set S of t+1 labels all have distance at most one from the same ordering of S and all have the same ordinary major index. Then |F|≤n!/(t+1)!.
-/

set_option maxHeartbeats 1200000

namespace UMajorBall
open Finset UBound

private def Q : Pool 7 := {0,1,2,3,4,5}
private def moved : Fin 10 → Fin 7 := ![1,1,2,2,3,3,4,4,5,5]

-- Positions in the words starting with x,6 or 6,x, followed by the
-- remaining labels in order, where x ranges from 1 to 5.
private def idx : Fin 10 → Fin 7 → Fin 7 :=
  ![![2,0,3,4,5,6,1], ![2,1,3,4,5,6,0],
    ![2,3,0,4,5,6,1], ![2,3,1,4,5,6,0],
    ![2,3,4,0,5,6,1], ![2,3,4,1,5,6,0],
    ![2,3,4,5,0,6,1], ![2,3,4,5,1,6,0],
    ![2,3,4,5,6,0,1], ![2,3,4,5,6,1,0]]

private lemma bij (i : Fin 10) : Function.Bijective (idx i) := by
  have h : ∀ j : Fin 10, ∀ x y, idx j x = idx j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun x y => h i x y

private noncomputable def row (i : Fin 10) : Word 7 :=
  (Equiv.ofBijective (idx i) (bij i)).symm

private lemma row_inj : Function.Injective row := by
  have test : ∀ i j : Fin 10, (∀ x, pos (row i) x = pos (row j) x) → i = j := by
    decide +kernel
  intro i j e
  exact test i j (fun x => by rw [e])

private def key (x : Fin 7) : ℕ := if x = 6 then 0 else x.val + 1

private lemma common (i j : Fin 10) : 5 ≤ ulam_lcs 7 (row i) (row j) := by
  have cert : ∀ k : Fin 10, ∀ x, x ≠ moved k → ∀ y, y ≠ moved k →
      (pos (row k) x < pos (row k) y ↔ key x < key y) := by decide +kernel
  have same : Same (row i) (row j) (univ \ {moved i, moved j}) := by
    intro x hx y hy
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx hy
    exact (cert i x hx.2.1 y hy.2.1).trans (cert j x hx.2.2 y hy.2.2).symm
  have e := UBound.dist_le same
  rw [UBound.dist_univ] at e
  have c := card_insert_le (moved i) ({moved j} : Pool 7)
  rw [card_singleton] at c
  omega

private lemma near (i : Fin 10) : UBound.dist (row i) (Equiv.refl _) Q ≤ 1 := by
  have cert : ∀ j, Same (row j) (Equiv.refl _) (Q \ {moved j}) := by
    unfold Same
    decide +kernel
  have h := UBound.dist_le (cert i)
  rwa [card_singleton] at h

private def view (i : Fin 10) : List (Fin 7) :=
  moved i :: ([0,1,2,3,4,5] : List (Fin 7)).erase (moved i)

private lemma index_one (i : Fin 10) :
    UMajor.major ((UPoint.read (row i) Q).map Fin.val) = 1 := by
  have mem : ∀ j : Fin 10, ∀ x, x ∈ view j ↔ x ∈ Q := by decide +kernel
  have pw : ∀ j : Fin 10, (view j).Pairwise (fun x y => pos (row j) x < pos (row j) y) := by
    decide +kernel
  have eq : UPoint.read (row i) Q = view i := UPoint.read_ext (mem i) (pw i)
  have check : ∀ j, UMajor.major ((view j).map Fin.val) = 1 := by decide +kernel
  rw [eq]
  exact check i

end UMajorBall

open UMajorBall Finset UBound

theorem not_ulam_major_ball_class :
    ¬ ∀ (n t : ℕ) (S : Pool n) (w : Word n) (F : Fam n) (m : ℕ),
      5 ≤ t → t + 1 ≤ n → S.card = t + 1 → Anti F (n - t) →
      (∀ a ∈ F, UBound.dist a w S ≤ 1) →
      (∀ a ∈ F, UMajor.major ((UPoint.read a S).map Fin.val) = m) →
      F.card ≤ n.descFactorial (n - (t + 1)) := by
  intro h
  have le := h 7 5 Q (Equiv.refl _) (univ.image row) 1 le_rfl (by decide)
    (by decide +kernel) (by
      intro a ha b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact common i j) (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact near i) (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact index_one i)
  rw [card_image_of_injective _ row_inj, card_univ, Fintype.card_fin] at le
  exact (by decide : ¬ (10 ≤ (7 : ℕ).descFactorial (7 - (5 + 1)))) le
