import AFTD.Prelude

/-!
# binary_subset_mean

Topic: information   Node: adce2efab529

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Definition used to state the lemma.

For a real p and a real function f of subsets of Fin n, the sum of p^|R| (1−p)^(n−|R|) f(R) over all subsets R. For p in [0,1] this is expectation under independent coordinate inclusion with probability p.
-/

/-- For a real p and a real function f of subsets of Fin n, the sum of p^|R| (1−p)^(n−|R|) f(R) over all subsets R. For p in [0,1] this is expectation under independent coordinate inclusion with probability p. -/
noncomputable def binary_subset_mean {n : ℕ} (p : ℝ) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ R : Finset (Fin n), p^R.card * (1-p)^(n-R.card) * f R
