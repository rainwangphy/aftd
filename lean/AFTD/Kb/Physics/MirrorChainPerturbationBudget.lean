import AFTD.Prelude

/-!
# mirror_chain_perturbation_budget

Topic: classical_mechanics   Node: ed225ab7a87d

Provenance: formalization of a published result. Source: OP-3852

mirror_chain_perturbation_budget N p hp d e is the perturbation allowance B = max_a |d_a| + ∑_{b ≥ 0, 2^b < N} max_{2^b ≤ j < min(2^{b+1}, N)} |e_j - d_{j mod p}|.
-/

/-- The dyadic perturbation allowance B over all octaves 2^b < N. -/
noncomputable def mirror_chain_perturbation_budget (N p : ℕ) (hp : 0 < p)
    (d : Fin p → ℝ) (e : ℕ → ℝ) : ℝ :=
  (⨆ a : Fin p, |d a|) +
  ∑ b ∈ Finset.filter (fun b => 2^b < N) (Finset.range N),
    ⨆ j ∈ Finset.Ico (2^b) (min (2^(b+1)) N), |e j - d ⟨j % p, Nat.mod_lt j hp⟩|
