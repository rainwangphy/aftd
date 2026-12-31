import AFTD.Prelude

/-!
# prefix_nonmembership_prob

Topic: combinatorics   Node: aac8eafb1dec

Provenance: formalization of a published result. Source: arXiv:2612.46904 Section 2

For a finite set U and a family of subsets A of U, the prefix non-membership probability L(A) is the probability that a uniformly chosen prefix of a uniform random ordering of U does not belong to A.
-/

/-- Prefix non-membership probability L(A) for a family of subsets of a finite set U. -/
noncomputable def prefix_nonmembership_prob {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset (Finset U)) : ℝ := ((Finset.univ.filter (fun (p : Numbering U × Fin (Fintype.card U + 1)) =>
    Finset.univ.filter (fun x => (p.1 x : ℕ) < p.2.val) ∉ A)).card : ℝ) /
      (Fintype.card (Numbering U × Fin (Fintype.card U + 1)) : ℝ)
