import AFTD.Prelude

/-!
# admits_lattice_tiling

Topic: combinatorics   Node: 8440168b36e2

Provenance: formalization of a published result. Source: arXiv:2612.20231 Lemma 2.2

A subset T of Z^n admits a lattice tiling of Z^n if there exists a subgroup L of Z^n such that every point x in Z^n has a unique representation as t + l with t in T and l in L (equivalently, for every x in Z^n there exists a unique t in T such that x - t is in L).
-/

/-- A subset T of ℤ^n admits a lattice tiling of ℤ^n if some subgroup L has T as a complete system of coset representatives. -/
def admits_lattice_tiling {n : ℕ} (T : Set (Fin n → ℤ)) : Prop :=
  ∃ L : AddSubgroup (Fin n → ℤ), ∀ x : Fin n → ℤ, ∃! t, t ∈ T ∧ x - t ∈ L
