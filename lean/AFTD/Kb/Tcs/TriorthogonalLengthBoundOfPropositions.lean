import AFTD.Prelude

/-!
# triorthogonal_length_bound_of_propositions

Topic: information   Node: 19da978694ed

Provenance: helper lemma. arXiv:2612.41005 Section V

Let n, k, h, σ, r, d_Z be natural numbers with d_Z ≥ 2. If n ≥ 3k + 2h + 2σ, h ≥ r + 1, and 2σ ≥ r + d_Z - 2 + ((r + d_Z) mod 2), then n ≥ 3k + 3r + d_Z + ((r + d_Z) mod 2).
-/

/-- Arithmetic combination of Propositions 1, 2, and 3 yielding the triorthogonal code length lower bound. -/
lemma triorthogonal_length_bound_of_propositions
    (n k h σ r d_Z : ℕ)
    (h_prop1 : 3 * k + 2 * h + 2 * σ ≤ n)
    (h_prop2 : r + 1 ≤ h)
    (h_prop3 : r + d_Z - 2 + (r + d_Z) % 2 ≤ 2 * σ)
    (hd_Z : 2 ≤ d_Z) :
    3 * k + 3 * r + d_Z + (r + d_Z) % 2 ≤ n := by
  omega
