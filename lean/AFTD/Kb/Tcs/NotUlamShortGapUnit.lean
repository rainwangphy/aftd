import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_short_gap_unit

Topic: combinatorics   Node: 51139540711d

Provenance: helper lemma. IN-3974, OP-4544. Experiments 102711 and 102712. See state/campaigns/ulam_three_anticode/strip.md. A proposed numerical step toward ulam_three_stability, tested on permutations with a strict majority of the other letters between two marks.

The following universal assertion is false. For every natural number n at least three and every family F of permutations of n labels satisfying UBound.Anti F (n-3), for each integer d with 1 ≤ d < n there exist distinct labels x and y such that twice the size of F is at most the sum of n!/6, the binomial coefficient (n-d choose 3) times (n-3)!, and the number of members of F where y is strictly after x at distance at most d in positions.
-/

namespace UShortGap
open Finset UBound

private def idx : Fin 18 → Fin 5 → Fin 5 :=
  ![![0, 3, 1, 2, 4],
    ![0, 4, 1, 2, 3],
    ![0, 3, 1, 4, 2],
    ![0, 4, 1, 3, 2],
    ![0, 3, 2, 1, 4],
    ![0, 4, 2, 1, 3],
    ![0, 3, 4, 1, 2],
    ![0, 4, 3, 1, 2],
    ![0, 3, 2, 4, 1],
    ![0, 4, 2, 3, 1],
    ![0, 3, 4, 2, 1],
    ![0, 4, 3, 2, 1],
    ![1, 4, 0, 2, 3],
    ![1, 4, 0, 3, 2],
    ![1, 4, 2, 0, 3],
    ![1, 4, 3, 0, 2],
    ![1, 4, 2, 3, 0],
    ![1, 4, 3, 2, 0]]

private lemma bij (i : Fin 18) : Function.Bijective (idx i) := by
  have t : ∀ i, ∀ a b, idx i a = idx i b → a = b := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun a b => t i a b

private noncomputable def row (i : Fin 18) : Word 5 := (Equiv.ofBijective (idx i) (bij i)).symm

private lemma distinct : Function.Injective row := by
  have c : ∀ i j, (∀ a, idx i a = idx j a) → i = j := by decide +kernel
  intro i j e
  exact c i j fun a => congrArg (fun p : Word 5 => p.symm a) e

private def test (i j : Fin 18) (x y : Fin 5) : Prop :=
  ∀ a b : Fin 5, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
    (idx i a < idx i b ↔ idx j a < idx j b)

private instance (i j : Fin 18) (x y : Fin 5) : Decidable (test i j x y) := by
  unfold test
  infer_instance

private lemma from_test {i j x y} (v : test i j x y) :
    Same (row i) (row j) (univ \ {x,y}) := by
  intro a ha b hb
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha hb
  exact v a b ha.2.1 ha.2.2 hb.2.1 hb.2.2

private lemma anti : Anti (univ.image row) 2 := by
  have t : ∀ i j, ∃ x y, x ≠ y ∧ test i j x y := by decide +kernel
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨x,y,hxy,v⟩ := t i j
  have sz : 5-2 = (univ \ ({x,y} : Pool 5)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]
  rw [sz]
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,from_test v⟩)

private lemma few (x y : Fin 5) :
    ((univ : Finset (Fin 18)).filter fun i =>
      (idx i x).val < (idx i y).val ∧ (idx i y).val ≤ (idx i x).val + 1).card ≤ 6 := by
  have h : ∀ u v, ((univ : Finset (Fin 18)).filter fun i =>
      (idx i u).val < (idx i v).val ∧ (idx i v).val ≤ (idx i u).val + 1).card ≤ 6 :=
    by decide +kernel
  exact h x y

end UShortGap

open UBound Finset

theorem not_ulam_short_gap_unit :
    ¬ (∀ n : ℕ, 3 ≤ n → ∀ F : Fam n, Anti F (n-3) →
      ∀ d : ℕ, 1 ≤ d → d < n → ∃ x y : Fin n, x ≠ y ∧
        2 * F.card ≤ n.descFactorial (n-3) + (n-d).choose 3 * (n-3).factorial +
          (F.filter fun w => pos w x < pos w y ∧ pos w y ≤ pos w x + d).card) := by
  intro claim
  obtain ⟨x,y,_,h⟩ := claim 5 (by decide) _ UShortGap.anti 1 (by decide) (by decide)
  rw [filter_image, card_image_of_injective _ UShortGap.distinct, card_univ,
    Fintype.card_fin,card_image_of_injective _ UShortGap.distinct] at h
  have v := UShortGap.few x y
  change 36 ≤ 20 + 8 + ((univ : Finset (Fin 18)).filter fun i =>
      (UShortGap.idx i x).val < (UShortGap.idx i y).val ∧
      (UShortGap.idx i y).val ≤ (UShortGap.idx i x).val + 1).card at h
  omega
