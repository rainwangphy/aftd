import AFTD.Prelude
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_fixed_stable_projection

Topic: combinatorics   Node: 2b70260a2f85

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and Section 6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Failed attempt at induction on a fixed deletion for OP-4544. Experiment 97020.

It is false that every family F of permutations of five symbols of pairwise Ulam distance at most two has a subfamily G of size at least |F|/5 in which distinct members have distance exactly one after deletion of the fixed label 0.
-/

namespace UBound
open Finset

-- Move i = 2, 3, 4 to either side of the initial zero.
private def stableRow5 : Fin 6 → Word 5 :=
  let a : Word 5 := Equiv.swap 1 2
  let b := a.trans (Equiv.swap 2 3)
  let c := b.trans (Equiv.swap 3 4)
  let e : Word 5 := Equiv.swap 0 1
  ![a, e.trans a, b, e.trans b, c, e.trans c]

private lemma stableRow5_inj : Function.Injective stableRow5 := by
  have test : ∀ i j : Fin 6, stableRow5 i 0 = stableRow5 j 0 →
      stableRow5 i 1 = stableRow5 j 1 → i = j := by decide +kernel
  intro i j h
  exact test i j (congrArg (fun a : Word 5 => a 0) h) (congrArg (fun a : Word 5 => a 1) h)

private lemma stableRow5_near (i : Fin 6) :
    dist (stableRow5 i) (Equiv.refl _) univ ≤ 1 := by
  let moved : Fin 6 → Fin 5 := ![2,2,3,3,4,4]
  have test : ∀ j : Fin 6,
      Same (stableRow5 j) (Equiv.refl _) (univ \ {moved j}) := by
    unfold Same moved
    decide +kernel
  exact (dist_le (test i)).trans (card_singleton _).le

-- Equal projected orders, or opposite orders on the triple i,1,j.
private lemma stableRow5_gap (i j : Fin 6) :
    dist (stableRow5 i) (stableRow5 j) (univ \ {0}) ≠ 1 := by
  have test : ∀ a b : Fin 6, Same (stableRow5 a) (stableRow5 b) (univ \ {0}) ∨
      ∀ z : Fin 5, ¬ Same (stableRow5 a) (stableRow5 b) ((univ \ {0}) \ {z}) := by
    unfold Same
    decide +kernel
  intro h
  rcases test i j with same | far
  · have e : Same (stableRow5 i) (stableRow5 j) ((univ \ {0}) \ ∅) := by
      simpa using same
    have le := dist_le e
    rw [h,card_empty] at le
    omega
  obtain ⟨D,_,hd,eq⟩ := deletion (stableRow5 i) (stableRow5 j) (univ \ {0})
  obtain ⟨z,rfl⟩ := card_eq_one.mp (hd.trans h)
  exact far z eq

end UBound

open Finset UBound

theorem not_ulam_fixed_stable_projection :
    ¬ ∀ F : Fam 5, Anti F 2 → ∃ G ⊆ F, F.card ≤ 5*G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, a ≠ b → UBound.dist a b (univ \ {0}) = 1 := by
  classical
  intro h
  let F := univ.image stableRow5
  have size : F.card = 6 := by
    unfold F
    rw [card_image_of_injective _ stableRow5_inj, card_univ, Fintype.card_fin]
  have anti : Anti F 2 := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have d := UBound.dist_triangle (stableRow5 i) (Equiv.refl _) (stableRow5 j) univ
    rw [UBound.dist_symm (Equiv.refl _) (stableRow5 j)] at d
    have e := d.trans (Nat.add_le_add (stableRow5_near i) (stableRow5_near j))
    rw [dist_univ] at e
    omega
  obtain ⟨G,gf,large,stable⟩ := h F anti
  have small : G.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp (gf ha)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (gf hb)
    by_contra ne
    exact stableRow5_gap i j (stable _ ha _ hb ne)
  omega
