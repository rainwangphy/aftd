import AFTD.Prelude

/-!
# finite_face_independent_boundary_retracts

Topic: combinatorics   Node: aeae20c5971a

Provenance: original. Related work: AFTD definition for OP-2862, inspired by concentration maps in Adams and Virk (https://arxiv.org/pdf/2309.06222, §5).

For a vertex type V with decidable equality, a finite family K of finite subsets of V, and natural numbers t and s, finite_face_independent_boundary_retracts K t s means the following. There are supports M_i and vertex maps p_i from V to V indexed by Fin t. For every i the support has exactly s vertices and every proper subset of M_i belongs to K. Every value of p_i lies in M_i, and p_i fixes M_i pointwise. The image under p_i of each member of K is a proper subset of M_i. For every j different from i, the image under p_i of the entire support M_j is a proper subset of M_i.
-/

def finite_face_independent_boundary_retracts {V : Type*} [DecidableEq V] (K : Finset (Finset V)) (t s : ℕ) : Prop := ∃ (M : Fin t → Finset V) (p : Fin t → V → V), ∀ i, (M i).card = s ∧ (∀ F : Finset V, F ⊂ M i → F ∈ K) ∧ (∀ x : V, p i x ∈ M i) ∧ (∀ x ∈ M i, p i x = x) ∧ (∀ F ∈ K, F.image (p i) ⊂ M i) ∧ (∀ j, j ≠ i → (M j).image (p i) ⊂ M i)
