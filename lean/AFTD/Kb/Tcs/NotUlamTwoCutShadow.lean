import AFTD.Prelude

/-!
# not_ulam_two_cut_shadow

Topic: combinatorics   Node: 51de09ff1c30

Provenance: original. Related work: IN-3904, OP-4544. Experiment 101869. A failed charge for the case of two candidate middle letters, towards arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/rectangles.md. With two ordered marks on five symbols, there are 60 words and the displayed mass counts the words for which the set before the earlier mark belongs to A.

For a family A of subsets of the three labels 0,1,2, let its mass be the sum over members S of |S|! times (4 minus |S|)!. Count the orders of 0,1,2 having at least one prefix set in A, allowing both empty and full prefixes. It is false that every pairwise intersecting A, including the same member twice in the requirement, has three times its mass at most ten times this count.
-/

namespace UTwoCuts

abbrev Order3 := Fin 3 × Fin 3 × Fin 3

def perms : Finset Order3 :=
  {(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)}

def pass (A : Finset (Finset (Fin 3))) : Finset Order3 :=
  perms.filter fun v => ∅ ∈ A ∨ {v.1} ∈ A ∨ {v.1,v.2.1} ∈ A ∨ Finset.univ ∈ A

def mass (A : Finset (Finset (Fin 3))) : ℕ :=
  ∑ s ∈ A, s.card.factorial * (4 - s.card).factorial

end UTwoCuts

theorem not_ulam_two_cut_shadow :
    ¬ ∀ A : Finset (Finset (Fin 3)), (∀ s ∈ A, ∀ t ∈ A, (s ∩ t).Nonempty) →
      3 * UTwoCuts.mass A ≤ 10 * (UTwoCuts.pass A).card := by
  let A : Finset (Finset (Fin 3)) := {{2},{0,2},{1,2}}
  have hits : ∀ s ∈ A, ∀ t ∈ A, (s ∩ t).Nonempty := by
    intro s hs t ht
    have common : ∀ u ∈ A, (2 : Fin 3) ∈ u := by unfold A; decide +kernel
    exact ⟨2, Finset.mem_inter.mpr ⟨common s hs, common t ht⟩⟩
  have a : UTwoCuts.mass A = 14 := by unfold A; decide +kernel
  have b : (UTwoCuts.pass A).card = 4 := by unfold A; decide +kernel
  intro h
  have z := h A hits
  omega
