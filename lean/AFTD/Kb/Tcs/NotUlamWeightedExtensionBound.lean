import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_weighted_extension_bound

Topic: combinatorics   Node: 4e2a976b988c

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6. Helper for ulam_anticode_conjecture. Experiment 100608 refutes an attempted strengthening of ulam_cross_extension_deficit that would have summed at the largest of t orders. See state/campaigns/ulam_anticode_conjecture/extension.md.

It is false for general n and t ≥ 4 that two families of permutations with distinct prescribed orders on a common t-set and with longest common subsequence at least t for every cross pair have combined size plus (t−2) times the smaller size at most n! divided by t!.
-/

set_option maxHeartbeats 1200000
namespace UWeightFail
open Finset UBound

private def idx : Fin 8 → Fin 6 → Fin 6 :=
  ![![1,2,3,4,0,5], ![0,2,3,4,1,5], ![0,1,3,4,2,5], ![0,1,2,5,3,4],
    ![0,1,2,4,3,5], ![0,1,2,4,5,3], ![0,1,2,3,5,4], ![0,1,2,3,4,5]]

private lemma bij (i : Fin 8) : Function.Bijective (idx i) := by
  have h : ∀ j : Fin 8, ∀ x y, idx j x = idx j y → x = y := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun x y => h i x y

private noncomputable def row (i : Fin 8) : Word 6 := (Equiv.ofBijective (idx i) (bij i)).symm
private def uswap : Word 6 := Equiv.swap 2 3
private noncomputable def other (i : Fin 8) : Word 6 := (row i).trans uswap
private def W : Pool 6 := {0,1,2,3}

private lemma urowinj : Function.Injective row := by
  have ok : ∀ i j, pos (row i) 4 = pos (row j) 4 → pos (row i) 5 = pos (row j) 5 → i = j := by
    decide +kernel
  intro i j h
  exact ok i j (by rw [h]) (by rw [h])

local instance  aftdLocal_bf4337a8b21fc45f_0 (a b : Word 6) (S : Pool 6) : Decidable (Same a b S) := by
  unfold Same
  infer_instance

private lemma cross (i j : Fin 8) : 4 ≤ ulam_lcs 6 (row i) (other j) := by
  have test : ∀ u v, Same (row u) (other v) {0,1,2,5} ∨
      Same (row u) (other v) {0,1,3,5} ∨ Same (row u) (other v) {0,1,4,5} ∨
      Same (row u) (other v) {0,1,2,4} ∨ Same (row u) (other v) {0,1,3,4} := by
    decide +kernel
  have ok (U : Pool 6) (h : Same (row i) (other j) U) (c : U.card = 4) :
      4 ≤ ulam_lcs 6 (row i) (other j) := by
    rw [← c]
    exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rcases test i j with h|h|h|h|h <;> exact ok _ h (by decide +kernel)

end UWeightFail

open UWeightFail Finset UBound

theorem not_ulam_weighted_extension_bound :
    ¬ ∀ (n t : ℕ) (S : Pool n) (a b : Word n) (F G : Fam n),
      4 ≤ t → S.card = t → ¬ Same a b S →
      (∀ f ∈ F, Same f a S) → (∀ g ∈ G, Same g b S) →
      (∀ f ∈ F, ∀ g ∈ G, t ≤ ulam_lcs n f g) →
      F.card + G.card + (t-2) * min F.card G.card ≤ n.descFactorial (n-t) := by
  intro h
  have ni : ¬ Same (Equiv.refl _) uswap W := by unfold Same; decide +kernel
  have aa : ∀ i, Same (row i) (Equiv.refl _) W := by unfold Same; decide +kernel
  have bb : ∀ i, Same (other i) uswap W := by unfold Same; decide +kernel
  have oi : Function.Injective other := by
    intro i j e
    apply urowinj
    exact Equiv.ext fun x => uswap.injective (congrArg (fun a : Word 6 => a x) e)
  have le := h 6 4 W (Equiv.refl _) uswap (univ.image row) (univ.image other)
    le_rfl (by decide +kernel) ni (by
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
  exact (by decide : ¬ (8+8+(4-2)*min 8 8 ≤ (6:ℕ).descFactorial (6-4))) le
