import AFTD.Prelude

/-!
# cradle_disorder_delay

Topic: classical_mechanics   Node: 280da9f8313a

Provenance: formalization of a published result. Source: knowledgebase OP-4078; arXiv:2008.01685

The acoustic travel time shift D_n for parameters n, h : ℕ, a : ℝ, and boolean sign configuration σ : Fin n → Bool, defined as a * ∑ i ∈ Finset.univ.filter (fun (i : Fin n) => h ≤ i.val ∧ i.val + 1 + h ≤ n), (if σ i then (1 : ℝ) else -1) * Real.sqrt ((n : ℝ) / (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) * Real.log (n : ℝ))).
-/

open BigOperators in
/-- Acoustic travel time shift D_n induced by common disorder signs σ on the unshielded bonds. -/
noncomputable def cradle_disorder_delay (n : ℕ) (h : ℕ) (a : ℝ) (σ : Fin n → Bool) : ℝ :=
  a * ∑ i ∈ Finset.univ.filter (fun (i : Fin n) => h ≤ i.val ∧ i.val + 1 + h ≤ n),
    (if σ i then (1 : ℝ) else -1) *
      Real.sqrt ((n : ℝ) / (((i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) * Real.log (n : ℝ)))
