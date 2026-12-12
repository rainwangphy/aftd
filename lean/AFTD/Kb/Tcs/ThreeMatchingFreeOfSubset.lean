import AFTD.Prelude

/-!
# three_matching_free_of_subset

Topic: combinatorics   Node: 6ca622e70dcc

Provenance: helper lemma. folklore

Let F and F' be finite families of finite sets such that F' ⊆ F. If F contains no three pairwise disjoint members (that is, ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c), then F' contains no three pairwise disjoint members.
-/

/-- Any subfamily of a hypergraph family with no three pairwise disjoint edges also contains no three pairwise disjoint edges. -/
theorem three_matching_free_of_subset {α : Type*} [DecidableEq α] {F F' : Finset (Finset α)}
    (hsub : F' ⊆ F)
    (hF : ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) :
    ¬ ∃ a ∈ F', ∃ b ∈ F', ∃ c ∈ F', Disjoint a b ∧ Disjoint a c ∧ Disjoint b c := by
  intro ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  exact hF ⟨a, hsub ha, b, hsub hb, c, hsub hc, hab, hac, hbc⟩
