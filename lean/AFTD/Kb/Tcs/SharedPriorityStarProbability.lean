import AFTD.Prelude

/-!
# shared_priority_star_probability

Topic: combinatorics   Node: 677928bcf62c

Provenance: helper lemma. Finite obstruction to a shared-priority coupling toward arXiv:2612.00371, Conjecture 8.2.

Among the six orders of a three-vertex star, two put both leaves before the center; the probability 1/3 exceeds 1/4. For the two edge-lists this shows a single random color priority fails the proposed termwise bound for the two-leaf minimal transversal at zero excess.
-/

theorem shared_priority_star_probability :
    let Ω : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter
      (fun π => π 1 < π 0 ∧ π 2 < π 0)
    Ω.card = 2 ∧ Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧ (2 : ℚ) / 6 > 1 / 4 := by
  dsimp only
  constructor
  · decide
  constructor
  · decide
  · norm_num
