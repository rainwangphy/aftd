import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimaxAndFirstPlateauLatticeSplitting
import AFTD.Kb.Tcs.PriorBlindPoissonLossesNonempty

/-!
# prior_blind_poisson_loss_sup_eq_one_sub_value

Topic: online_algorithms   Node: 44e60ffd65d6

Provenance: helper lemma. knowledgebase

For every natural independence order t ≥ 2 and capacity k ≥ 1, the supremum of the set of Poisson contention losses prior_blind_poisson_losses t k equals 1 minus prior_blind_uniform_contention_value t k.
-/

/-- The supremum of the prior-blind Poisson losses equals 1 minus the prior-blind uniform contention value. -/
theorem prior_blind_poisson_loss_sup_eq_one_sub_value (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    sSup (prior_blind_poisson_losses t k) = 1 - prior_blind_uniform_contention_value t k :=
  IsLUB.csSup_eq
    (prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.1 t k ht hk)
    (prior_blind_poisson_losses_nonempty t k ht hk)
