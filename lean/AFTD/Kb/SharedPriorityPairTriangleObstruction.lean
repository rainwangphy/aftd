import AFTD.Prelude

/-!
# shared_priority_pair_triangle_obstruction

Topic: probability   Node: 10ae13126277

Provenance: helper lemma. Symmetric shared-priority obstruction for the pair-supported route to arXiv:2612.00371v1, Conjecture 8.2.

For three 3-element rows with one shared color on each pair and one private color per row, a global uniform color order selects a designated private color and the opposite shared color in 128 of 720 orders. Its probability 8/45 exceeds (1-exp(-1))^(-1)/9 although the deficit is one.
-/

namespace SharedPriorityPairTriangle

def event (π : Equiv.Perm (Fin 6)) : Prop :=
  π 0 < π 1 ∧ π 0 < π 2 ∧
    ((π 3 < π 1 ∧ π 3 < π 4) ∨ (π 3 < π 2 ∧ π 3 < π 5))
instance (π : Equiv.Perm (Fin 6)) : Decidable (event π) := by
  unfold event
  infer_instance

end SharedPriorityPairTriangle

theorem shared_priority_pair_triangle_obstruction :
    let Ω : Finset (Equiv.Perm (Fin 6)) := Finset.univ.filter SharedPriorityPairTriangle.event
    Ω.card = 128 ∧ Fintype.card (Equiv.Perm (Fin 6)) = 720 ∧
      (8 : ℝ) / 45 * (1 - Real.exp (-1)) > 1 / 9 := by
  dsimp only
  constructor
  · decide
  constructor
  · decide
  · have h := Real.exp_neg_one_lt_d9
    norm_num at h ⊢
    linarith
