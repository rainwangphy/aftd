import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWinningTripleInMenu

/-!
# is_outcast_condorcet_choice_on

Topic: social_choice   Node: ee852da2308f

Provenance: helper lemma. step towards condorcet_winning_triples_outcast_on_every_agenda

For a profile P and a candidate sub-universe U0 (a finite set of candidates), a function W on menus is an outcast Condorcet choice function on U0 if every nonempty menu A contained in U0 has W(A) a winning subset of A in the menu A, and the outcast axiom W(B) = W(A) holds for all A, B contained in U0 with W(A) ⊆ B ⊆ A. This is the same condition as is_outcast_condorcet_choice, restricted to menus inside U0.
-/

/-- Restriction of is_outcast_condorcet_choice to menus contained in a sub-universe U0; U0 = univ recovers the original definition. -/
def is_outcast_condorcet_choice_on {n m : ℕ} (P : Fin n → Equiv.Perm (Fin m))
    (U0 : Finset (Fin m)) (W : Finset (Fin m) → Finset (Fin m)) : Prop := (∀ A : Finset (Fin m), A ⊆ U0 → A.Nonempty → is_winning_triple_in_menu P A (W A)) ∧
  (∀ A B : Finset (Fin m), A ⊆ U0 → B ⊆ U0 → W A ⊆ B → B ⊆ A → W B = W A)
