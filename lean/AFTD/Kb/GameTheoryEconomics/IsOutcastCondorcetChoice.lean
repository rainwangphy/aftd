import AFTD.Prelude

/-!
# is_outcast_condorcet_choice

Topic: social_choice   Node: eb9eaf1c8907

Provenance: original. Related work: arXiv:2611.28757

For an election profile of n voters on m candidates represented by permutations P : Fin n → Equiv.Perm (Fin m) where voter v ranks candidate a above b when P v a < P v b, a choice function W on candidate menus (Finset (Fin m) → Finset (Fin m)) is an outcast Condorcet choice function if: (1) for every nonempty menu A, W(A) is a subset of A of cardinality min(3, |A|), and for every candidate a in A \ W(A), twice the number of voters who rank a above every member of W(A) is strictly less than n (2 * |{v : Fin n | ∀ b ∈ W(A), P v a < P v b}| < n); and (2) for all menus A and B, W satisfies the outcast axiom W(B) = W(A) whenever W(A) ⊆ B ⊆ A.
-/

/-- A choice function W on menus selects a Condorcet winning triple on every nonempty menu and satisfies the outcast axiom. -/
def is_outcast_condorcet_choice {n m : ℕ} (P : Fin n → Equiv.Perm (Fin m))
    (W : Finset (Fin m) → Finset (Fin m)) : Prop :=
  (∀ A : Finset (Fin m), A.Nonempty →
    W A ⊆ A ∧ (W A).card = min 3 A.card ∧
      (∀ a ∈ A \ W A, 2 * (Finset.univ.filter fun v => ∀ b ∈ W A, P v a < P v b).card < n)) ∧
  (∀ A B : Finset (Fin m), W A ⊆ B → B ⊆ A → W B = W A)
