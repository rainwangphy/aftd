import AFTD.Prelude
import AFTD.Kb.Physics.IsingSingleLayerGibbsWeight

/-!
# ising_critical_prob_plus_spins

Topic: statistical_mechanics   Node: 0f477a48f420

Provenance: formalization of a published result. Source: arXiv:2603.28702

For a graph G on Fin n, the probability p_G(k) of obtaining exactly k plus spins under the critical zero-field Ising Gibbs measure on G at inverse temperature atanh(1/(d-1)).
-/

/-- Probability p_G(k) of k plus spins in the critical Ising model on G. -/
noncomputable def ising_critical_prob_plus_spins {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ := open Classical in
  let total_weight := ∑ σ : Fin n → Bool, ising_single_layer_gibbs_weight d n G σ
  let k_weight := ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool =>
    (Finset.univ.filter (fun v => σ v = true)).card = k),
    ising_single_layer_gibbs_weight d n G σ
  k_weight / total_weight
