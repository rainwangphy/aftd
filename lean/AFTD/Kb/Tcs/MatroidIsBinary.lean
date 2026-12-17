import AFTD.Prelude

/-!
# matroid_is_binary

Topic: combinatorics   Node: 908e571792d9

Provenance: formalization of a published result. Source: James Oxley, Matroid Theory, Oxford University Press, 2011, Section 1.3

A matroid $M$ on ground set $E$ is binary if it is linearly representable over $\mathbb{F}_2$, that is, there exists a map from the ground set to $\mathbb{F}_2^r$ for some $r$ such that a subset of $E$ is independent if and only if its image vectors are linearly independent over $\mathbb{F}_2$.
-/

/-- A matroid is binary if it is linearly representable over the two-element field ZMod 2. -/
def matroid_is_binary {α : Type*} (M : Matroid α) : Prop := ∃ (r : ℕ) (f : α → (Fin r → ZMod 2)),
    ∀ I ⊆ M.E, M.Indep I ↔ LinearIndependent (ZMod 2) (fun (i : I) => f i.1)
