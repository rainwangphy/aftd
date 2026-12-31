import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_straddling_gain

Topic: combinatorics   Node: 6f66af12fe0e

Provenance: helper lemma. IN-3717, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Failed attempt to extend the adjacent-pair contraction to arbitrary insertion gaps, experiment 97205.

It need not lower the diameter to delete symbol 4 from a family of diameter two even when each of two projected words has lifts on both sides of symbol 2. Here the four lifts are on five symbols.
-/

namespace USpan
open UBound Finset

-- Both lifts straddle 2. The projections are 0123 and 0321.
def position (s t : Bool) : Fin 5 → Fin 5 :=
  if s then
    if t then ![0,4,2,1,3] else ![0,4,3,2,1]
  else
    if t then ![0,1,2,4,3] else ![0,2,3,4,1]

lemma bij (s t : Bool) : Function.Bijective (position s t) := by
  apply Finite.injective_iff_bijective.mp
  have test : ∀ u v : Bool, ∀ a b, position u v a = position u v b → a = b := by
    decide +kernel
  exact fun _ _ => test s t _ _

noncomputable def row (s t : Bool) : Word 5 :=
  (Equiv.ofBijective (position s t) (bij s t)).symm

lemma near (s t u v : Bool) : 3 ≤ ulam_lcs 5 (row s t) (row u v) := by
  have test : ∀ a b c d : Bool, ∃ x y : Fin 5,
      Same (row a b) (row c d) (univ \ {x,y}) := by
    unfold Same
    decide +kernel
  obtain ⟨x,y,h⟩ := test s t u v
  have le := (dist_le h).trans card_le_two
  rw [dist_univ] at le
  omega
end USpan

open UBound Finset

theorem not_ulam_straddling_gain :
    ¬ ∀ f : Bool → Bool → Word 5,
      (∀ s t u v, 3 ≤ ulam_lcs 5 (f s t) (f u v)) →
      (∀ s, Same (f s false) (f s true) (univ \ {4})) →
      (∀ s, pos (f s false) 4 < pos (f s false) 2 ∧
            pos (f s true) 2 < pos (f s true) 4) →
      UBound.dist (f false false) (f true false) (univ \ {4}) ≤ 1 := by
  intro h
  have le := h USpan.row USpan.near (by unfold Same; decide +kernel) (by decide +kernel)
  obtain ⟨D,_,size,w⟩ := deletion (USpan.row false false) (USpan.row true false) (univ \ {4})
  have sub : ∃ x, D ⊆ {x} := by
    by_cases e : D = ∅
    · exact ⟨0,by simp [e]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
    exact ⟨x,fun y hy => mem_singleton.mpr (card_le_one.mp (size.le.trans le) _ hy _ hx)⟩
  obtain ⟨x,hx⟩ := sub
  have test : ∀ z : Fin 5, ¬Same (USpan.row false false) (USpan.row true false)
      ((univ \ {4}) \ {z}) := by unfold Same; decide +kernel
  exact test x (w.mono (sdiff_subset_sdiff (Subset.refl _) hx))
