import AFTD.Prelude
import AFTD.Kb.Tcs.LatticeInvolutionSupport

/-!
# is_unconditional_lattice

Topic: combinatorics   Node: e8b4def5aeae

Provenance: formalization of a published result. Source: arXiv:2612.45590, Definition 1.3. Use J complementary to the fixed indices. Order automorphisms preserve lattice operations, so common fixed points form a sublattice. A strictly increasing natural rank with an intermediate point for each gap greater than one increments by one on covers. The full section gives the ambient grading.

Let d be natural, L a finite bounded lattice with Fintype instance and s : Fin d → L ≃o L a family of order automorphisms. The predicate is_unconditional_lattice s requires that every s i is involutive, that s i and s j commute for every i,j, and that for every duplicate-free list l of indices and x : L, folding l from the right by (i,y) ↦ s i y starting with x returns x if and only if every index of l fixes x. Finally, for each J : Finset (Fin d) there exists a function r : L → ℕ with r ⊥ = 0 and r ⊤ = J.card + 1 such that for all x < y with both lattice_involution_support s x and lattice_involution_support s y contained in J, r x < r y, and if r x + 1 < r y there exists z strictly between x and y with lattice_involution_support s z contained in J.
-/

/-- Commuting coordinate involutions with the prescribed stabilizers and graded fixed lattices. The section indexed by J fixes all coordinates outside J. -/
def is_unconditional_lattice {d : ℕ} {L : Type*} [Fintype L] [Lattice L] [BoundedOrder L]
    (s : Fin d → L ≃o L) : Prop :=
  (∀ i, Function.Involutive (s i)) ∧
  (∀ i j, Function.Commute (s i) (s j)) ∧
  (∀ l : List (Fin d), l.Nodup → ∀ x : L,
    (l.foldr (fun i y => s i y) x = x ↔ ∀ i ∈ l, s i x = x)) ∧
  ∀ J : Finset (Fin d), ∃ r : L → ℕ, r ⊥ = 0 ∧ r ⊤ = J.card + 1 ∧
    ∀ x y : L, lattice_involution_support s x ⊆ J → lattice_involution_support s y ⊆ J →
      x < y → r x < r y ∧
        (r x + 1 < r y → ∃ z : L, lattice_involution_support s z ⊆ J ∧ x < z ∧ z < y)
