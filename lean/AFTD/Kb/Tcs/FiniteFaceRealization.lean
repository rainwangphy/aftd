import AFTD.Prelude

/-!
# finite_face_realization

Topic: combinatorics   Node: 67358671ea90

Provenance: helper lemma. Barycentric realization of a finite face family for Adams, Shukla and Singh, Čech complexes of hypercube graphs, Question 7.5.

For any finite vertex type V and finite family K of finite subsets of V, its barycentric realization is the set of real vectors indexed by V whose coordinates are nonnegative, sum to one, and are zero outside some member of K.
-/

def finite_face_realization {V : Type*} [Fintype V] (K : Finset (Finset V)) : Set (V → ℝ) := {p | p ∈ stdSimplex ℝ V ∧ ∃ σ ∈ K, ∀ v, v ∉ σ → p v = 0}
