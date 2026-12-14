import AFTD.Prelude

/-!
# spring_chain_contrast

Topic: classical_mechanics   Node: 14c02d8bf32f

Provenance: original. Related work: The quantity R of open problem OP-3551 (posed here on arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle)): the larger of max m_i / min m_i and max k_i / min k_i, written as suprema of all pairwise ratios.

With n : ℕ implicit, spring_chain_contrast takes, in this order, m : Fin (n + 1) → ℝ and k : Fin n → ℝ and returns the real number max (⨆ p : Fin (n + 1) × Fin (n + 1), m p.1 / m p.2) (⨆ p : Fin n × Fin n, k p.1 / k p.2), the suprema being suprema of real-valued families (iSup in ℝ) over all ordered pairs of indices. For positive m and k and n ≥ 1 this is max(max m / min m, max k / min k).
-/

noncomputable def spring_chain_contrast {n : ℕ} (m : Fin (n + 1) → ℝ) (k : Fin n → ℝ) : ℝ :=
  max (⨆ p : Fin (n + 1) × Fin (n + 1), m p.1 / m p.2) (⨆ p : Fin n × Fin n, k p.1 / k p.2)
