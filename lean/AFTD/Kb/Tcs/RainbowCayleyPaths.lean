import AFTD.Prelude

/-!
# rainbow_cayley_paths

Topic: combinatorics   Node: 6e9b95f74470

Provenance: formalization of a published result. Source: arXiv:2204.09666

For a finite group G with decidable equality, elements x, y in G, finite subsets V, C of G, and a natural number m, rainbow_cayley_paths x y V C m is the Finset of functions p : Fin (m + 1) → G such that p 0 = x, p (Fin.last m) = y, the image of Fin (m - 1) under i ↦ p ⟨i.val + 1, _⟩ equals V (or V = ∅ if m = 0), and the image of Fin m under i ↦ (p i.castSucc)⁻¹ * p i.succ equals C.
-/

/-- The set of orderings (x, v₁, ..., v_{m-1}, y) with interior V whose consecutive differences use C exactly once. -/
def rainbow_cayley_paths {G : Type*} [Group G] [DecidableEq G] [Fintype G] (x y : G) (V C : Finset G) (m : ℕ) : Finset (Fin (m + 1) → G) :=
  Finset.filter (fun p =>
    p 0 = x ∧
    p (Fin.last m) = y ∧
    (if h : m ≥ 1 then Finset.image (fun i : Fin (m - 1) => p ⟨i.val + 1, by omega⟩) Finset.univ = V else V = ∅) ∧
    Finset.image (fun i : Fin m => (p i.castSucc)⁻¹ * p i.succ) Finset.univ = C
  ) Finset.univ
