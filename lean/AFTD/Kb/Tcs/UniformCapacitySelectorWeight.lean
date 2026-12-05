import AFTD.Prelude

/-!
# uniform_capacity_selector_weight

Topic: online_algorithms   Node: f703be5dd4e5

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

At active set R draw uniformly from its subsets of size min(k,|R|). The finite probability table is zero off that layer.
-/

open Finset

noncomputable def uniform_capacity_selector_weight {V : Type*} [DecidableEq V]
    (k : ℕ) (R S : Finset V) : ℝ :=
  if S ∈ R.powersetCard (min k R.card) then 1/(R.card.choose (min k R.card):ℝ) else 0
