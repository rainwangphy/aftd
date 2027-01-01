import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_three_weighted_extension

Topic: combinatorics   Node: 2652a114911a

Provenance: original. Related work: IN-3904, OP-4544. Experiment 101091. Refutation of a proposed sharpening of ulam_cross_extension_deficit. The t≥4 obstruction is not_ulam_weighted_extension_bound. See state/campaigns/ulam_three_anticode/biased.md and arXiv:2403.02276 Conjecture 1.

It is false that for any two families having distinct prescribed orders on the same three labels, with each cross pair sharing an ordered triple, the total size plus the smaller size is at most n!/6.
-/

namespace UThreeWeights
open Finset UBound

private def idx : Fin 7 → Fin 5 → Fin 5 :=
  ![![0,2,4,3,1], ![0,3,4,2,1], ![2,3,4,0,1], ![1,2,3,4,0],
    ![1,2,4,3,0], ![1,3,4,2,0], ![2,3,4,1,0]]

private lemma bij (i : Fin 7) : Function.Bijective (idx i) := by
  have h : ∀ j : Fin 7, ∀ x y, idx j x = idx j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun x y => h i x y

private noncomputable def row (i : Fin 7) : Word 5 := (Equiv.ofBijective (idx i) (bij i)).symm
private def uswap : Word 5 := Equiv.swap 0 1
private noncomputable def other (i : Fin 7) : Word 5 := (row i).trans uswap
private def W : Pool 5 := {0,1,2}

private lemma urowinj : Function.Injective row := by
  have ok : ∀ i j, pos (row i) 3 = pos (row j) 3 → pos (row i) 4 = pos (row j) 4 → i = j := by
    decide +kernel
  intro i j h
  exact ok i j (by rw [h]) (by rw [h])

local instance  aftdLocal_1075282db4d5a9f4_0 (a b : Word 5) (S : Pool 5) : Decidable (Same a b S) := by
  unfold Same
  infer_instance

private lemma cross (i j : Fin 7) : 3 ≤ ulam_lcs 5 (row i) (other j) := by
  have test : ∀ u v, Same (row u) (other v) {0,2,4} ∨
      Same (row u) (other v) {1,2,4} ∨ Same (row u) (other v) {2,3,4} := by
    decide +kernel
  have ok (U : Pool 5) (h : Same (row i) (other j) U) (c : U.card = 3) :
      3 ≤ ulam_lcs 5 (row i) (other j) := by
    rw [← c]
    exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rcases test i j with h|h|h <;> exact ok _ h (by decide +kernel)

end UThreeWeights

open UThreeWeights Finset UBound

theorem not_ulam_three_weighted_extension :
    ¬ ∀ (n : ℕ) (S : Pool n) (a b : Word n) (F G : Fam n),
      S.card = 3 → ¬ Same a b S →
      (∀ f ∈ F, Same f a S) → (∀ g ∈ G, Same g b S) →
      (∀ f ∈ F, ∀ g ∈ G, 3 ≤ ulam_lcs n f g) →
      F.card + G.card + min F.card G.card ≤ n.descFactorial (n-3) := by
  intro h
  have ni : ¬ Same (Equiv.refl _) uswap W := by unfold Same; decide +kernel
  have aa : ∀ i, Same (row i) (Equiv.refl _) W := by unfold Same; decide +kernel
  have bb : ∀ i, Same (other i) uswap W := by unfold Same; decide +kernel
  have oi : Function.Injective other := by
    intro i j e
    apply urowinj
    exact Equiv.ext fun x => uswap.injective (congrArg (fun a : Word 5 => a x) e)
  have le := h 5 W (Equiv.refl _) uswap (univ.image row) (univ.image other)
    (by decide +kernel) ni (by
      intro f hf
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      exact aa i) (by
      intro g hg
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      exact bb j) (by
      intro f hf g hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      exact cross i j)
  rw [card_image_of_injective _ urowinj,card_image_of_injective _ oi,card_univ,Fintype.card_fin] at le
  exact (by decide : ¬ (7+7+min 7 7 ≤ (5:ℕ).descFactorial (5-3))) le
