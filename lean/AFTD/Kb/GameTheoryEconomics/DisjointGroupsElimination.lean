import AFTD.Prelude

/-!
# disjoint_groups_elimination

Topic: mechanism_design   Node: 733326bdd90c

Provenance: helper lemma. arXiv:2612.15114 Lemma 6.2

For any type α with decidable equality and any finite subsets G₁, G₂, W : Finset α, if G₁ and G₂ are disjoint and W belongs to the union of the powersets of G₁ and G₂ (that is, W ∈ G₁.powerset ∪ G₂.powerset), then W is disjoint from G₁ or W is disjoint from G₂.
-/

/-- A feasible subset under two disjoint groups cannot contain members from both groups. -/
theorem disjoint_groups_elimination {α : Type*} [DecidableEq α] {G₁ G₂ W : Finset α} (hdisj : Disjoint G₁ G₂) (hW : W ∈ G₁.powerset ∪ G₂.powerset) : Disjoint W G₁ ∨ Disjoint W G₂ := by
  simp only [Finset.mem_union, Finset.mem_powerset] at hW
  cases hW with
  | inl h1 =>
    right
    exact Disjoint.mono_left h1 hdisj
  | inr h2 =>
    left
    exact Disjoint.mono_left h2 hdisj.symm
