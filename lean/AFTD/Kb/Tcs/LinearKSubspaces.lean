import AFTD.Prelude

/-!
# linear_k_subspaces

Topic: cryptography   Node: 76a9c7b54baf

Provenance: formalization of a published result. Source: arXiv:2612.07480, Section 2

The Finset of all submodules U of the vector space (Fin n → ZMod 2) over ZMod 2 such that Module.finrank (ZMod 2) U = k.
-/

/-- The Finset of all k-dimensional submodules of (Fin n → ZMod 2). -/
noncomputable def linear_k_subspaces (n k : ℕ) : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  classical
  exact Finset.filter (fun U => Module.finrank (ZMod 2) U = k) Finset.univ
