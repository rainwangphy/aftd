import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsKSystemOn

/-!
# is_k_system_on_of_subset

Topic: mechanism_design   Node: e54c19ebce46

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

Sanity: k-system instances are down-closed: a k-system on E is a k-system on every E' ⊆ E.
-/

theorem is_k_system_on_of_subset {U : Type*} (Indep : Finset U → Prop) (k : ℝ) (E E' : Finset U)
    (hE : E' ⊆ E) (hk : is_k_system_on Indep k E) : is_k_system_on Indep k E' := by
  intro S hS
  exact hk S (hS.trans hE)
