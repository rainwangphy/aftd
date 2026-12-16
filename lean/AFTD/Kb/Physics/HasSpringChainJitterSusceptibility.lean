import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# has_spring_chain_jitter_susceptibility

Topic: classical_mechanics   Node: 88609138dea8

Provenance: original. Related work: knowledgebase

A real number J is the spring jitter susceptibility of a chain of n+1 masses m : Fin (n + 1) → ℝ and n springs k : Fin n → ℝ at jitter parameter lambda if (1 - EV2(eps))/eps^2 converges to J as eps tends to 0 in nhdsWithin 0 {0}^c, where EV2(eps) is the average over all 2^(n+1) sign assignments s : Fin (n + 1) → Bool of the squared rightmost velocity V^2 at time pi + eps * sqrt(lambda) * (if s 0 then 1 else -1) under multiplicative spring perturbation k_i * (1 + eps * (if s i.succ then 1 else -1)).
-/

/-- J is the spring jitter susceptibility J_lambda of a chain (m, k) at jitter parameter lam if (1 - E[V^2])/ε^2 -> J as ε -> 0. -/
def has_spring_chain_jitter_susceptibility {n : ℕ}
    (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) (lam J : ℝ) : Prop :=
  let EV2 : ℝ → ℝ := fun ε =>
    let V : (Fin n → ℝ) → ℝ → ℝ := fun kp t =>
      let G : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ℝ :=
        Matrix.fromBlocks 0 1 (- (Matrix.diagonal m)⁻¹ * spring_chain_stiffness kp) 0
      (NormedSpace.exp (t • G)) (Sum.inr (Fin.last n)) (Sum.inr 0)
    (∑ s : Fin (n + 1) → Bool,
      (V (fun i => k i * (1 + ε * (if s i.succ then 1 else -1)))
        (Real.pi + ε * Real.sqrt lam * (if s 0 then 1 else -1))) ^ 2) / 2 ^ (n + 1)
  Filter.Tendsto (fun ε => (1 - EV2 ε) / ε ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds J)
