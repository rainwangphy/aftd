import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# perm_is_record

Topic: online_algorithms   Node: 728635c071a3

Provenance: helper lemma. step towards pospred_robustness_small_prediction

For a permutation σ of Fin m and a position t : Fin m, t is a record of σ when σ t is smaller than σ s for every earlier position s < t (i.e. the candidate arriving at t is the best so far).
-/

open scoped BigOperators Classical in
/-- Position t is a record (best-so-far) of the permutation σ, matching the record condition used inside pospred_step_prob. -/
abbrev perm_is_record {m : ℕ} (σ : Equiv.Perm (Fin m)) (t : Fin m) : Prop := ∀ s ∈ Finset.Iio t, σ t < σ s
