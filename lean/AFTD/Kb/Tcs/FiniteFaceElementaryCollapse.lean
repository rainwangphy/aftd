import AFTD.Prelude

/-!
# finite_face_elementary_collapse

Topic: combinatorics   Node: 138c89f0058d

Provenance: formalization of a published result. Source: Samir Shukla, On Vietoris–Rips complexes (with scale 3) of hypercube graphs, SIAM J. Discrete Math., https://doi.org/10.1137/22M1481440. S. Selvaraja, arXiv:2611.20820v1, Conjecture 1.1 and §2.2(b).

Given a vertex type V with decidable equality, a natural number d and finite families K and L of finite vertex sets, K undergoes one elementary d-collapse to L precisely when there is a member σ of K of cardinality at most d such that the members of K containing σ have a greatest member under inclusion, and L consists exactly of the members of K that do not contain σ. The empty σ is allowed.
-/

def finite_face_elementary_collapse {V : Type*} [DecidableEq V] (d : ℕ)
    (K L : Finset (Finset V)) : Prop := ∃ σ ∈ K, σ.card ≤ d ∧
    (∃ τ ∈ K, σ ⊆ τ ∧ ∀ η ∈ K, σ ⊆ η → η ⊆ τ) ∧
    L = K.filter (fun η => ¬ σ ⊆ η)
