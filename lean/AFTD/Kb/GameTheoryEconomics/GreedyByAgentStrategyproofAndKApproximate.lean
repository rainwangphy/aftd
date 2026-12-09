import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsKSystemOn
import AFTD.Kb.GameTheoryEconomics.IsMaxCardExtensionSelector
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentStrategyproof
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentOutputIsBase

/-!
# greedy_by_agent_strategyproof_and_k_approximate

Topic: mechanism_design   Node: c03524f306f1

Provenance: formalization of a published result. Source: arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2). The mechanism is stated for every consistent tie-breaking rule (any maximum-cardinality extension selector); weights are unit, so weights are cardinalities; k is any real number; strategyproofness is proved directly for arbitrary feasible deviations rather than through Lemma 2.1.

Let U be a type with decidable equality, n : ℕ, Indep : Finset U → Prop with is_independence_system Indep, pick : Finset U → Finset U → Finset U with is_max_card_extension_selector Indep pick, owner : U → Fin n, k : ℝ, and E : Finset U with is_k_system_on Indep k E. Write Alg(F) = greedy_by_agent_prefix pick owner F n for the output of GreedyByAgent on a reported set F. Then both hold: (strategyproof, unit weights) for every agent a : Fin n and every E' : Finset U with E' ⊆ E such that every e ∈ E \ E' has owner e = a, the number of elements e of Alg(E') with owner e = a is at most the number of elements e of Alg(E) with owner e = a; and (k-approximate) for every T : Finset U with T ⊆ E and Indep T, (T.card : ℝ) ≤ k * ((Alg(E)).card : ℝ).
-/

theorem greedy_by_agent_strategyproof_and_k_approximate {U : Type*} [DecidableEq U] {n : ℕ}
    (Indep : Finset U → Prop) (hI : is_independence_system Indep)
    (pick : Finset U → Finset U → Finset U) (hp : is_max_card_extension_selector Indep pick)
    (owner : U → Fin n) (k : ℝ) (E : Finset U) (hk : is_k_system_on Indep k E) :
    (∀ (a : Fin n) (E' : Finset U), E' ⊆ E → (∀ e ∈ E \ E', owner e = a) →
      ((greedy_by_agent_prefix pick owner E' n).filter (fun e => owner e = a)).card ≤
        ((greedy_by_agent_prefix pick owner E n).filter (fun e => owner e = a)).card) ∧
    (∀ T : Finset U, T ⊆ E → Indep T →
      (T.card : ℝ) ≤ k * ((greedy_by_agent_prefix pick owner E n).card : ℝ)) := by
  refine ⟨fun a E' hE hdev => greedy_by_agent_strategyproof Indep hI pick hp owner E E' a hE hdev,
    ?_⟩
  intro T hTE hT
  obtain ⟨B, hTB, hB⟩ := Set.Finite.exists_le_maximal
    (s := {B : Finset U | B ⊆ E ∧ Indep B})
    (Set.Finite.subset (Finset.finite_toSet E.powerset)
      (fun B hB => Finset.mem_coe.2 (Finset.mem_powerset.2 hB.1))) (a := T) ⟨hTE, hT⟩
  have hB1 : B ⊆ E ∧ Indep B := hB.1
  have h := hk E subset_rfl B (greedy_by_agent_prefix pick owner E n)
    ⟨hB1.1, hB1.2, fun B' h1 h2 h3 => le_antisymm (hB.2 ⟨h1, h2⟩ h3) h3⟩
    (greedy_by_agent_output_is_base Indep hI pick hp owner E)
  exact le_trans (by exact_mod_cast Finset.card_le_card hTB) h
