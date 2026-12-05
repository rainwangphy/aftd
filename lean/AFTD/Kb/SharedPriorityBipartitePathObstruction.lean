import AFTD.Prelude

/-!
# shared_priority_bipartite_path_obstruction

Topic: probability   Node: 68c29be0c80c

Provenance: helper lemma. Finite shared-priority obstruction for the pair-supported route to arXiv:2612.00371v1, Conjecture 8.2.

For the three 3-element rows {1,3,5}, {0,2,4}, {0,2,5}, which have a bipartite path intersection graph and deficit one, global random color priority selects both colors of the minimal transversal {4,5} in 136 of 720 orders. Its probability 17/90 exceeds the conjectured factor (1-exp(-1))^(-1)/9.
-/

namespace SharedPriorityBipartitePath

def event (π : Equiv.Perm (Fin 6)) : Prop :=
  π 4 < π 0 ∧ π 4 < π 2 ∧
    ((π 5 < π 1 ∧ π 5 < π 3) ∨ (π 5 < π 0 ∧ π 5 < π 2))
instance (π : Equiv.Perm (Fin 6)) : Decidable (event π) := by
  unfold event
  infer_instance

end SharedPriorityBipartitePath

theorem shared_priority_bipartite_path_obstruction :
    let Ω : Finset (Equiv.Perm (Fin 6)) := Finset.univ.filter SharedPriorityBipartitePath.event
    Ω.card = 136 ∧ Fintype.card (Equiv.Perm (Fin 6)) = 720 ∧
      (17 : ℝ) / 90 * (1 - Real.exp (-1)) > 1 / 9 := by
  dsimp only
  constructor
  · decide
  constructor
  · decide
  · have h := Real.exp_neg_one_lt_d9
    norm_num at h ⊢
    linarith
