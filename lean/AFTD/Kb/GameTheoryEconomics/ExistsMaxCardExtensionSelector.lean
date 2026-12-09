import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMaxCardExtensionSelector

/-!
# exists_max_card_extension_selector

Topic: mechanism_design   Node: 18da58be2da4

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

Sanity: a maximum-cardinality extension selector exists for every predicate Indep, so theorems about such selectors are not vacuous.
-/

theorem exists_max_card_extension_selector {U : Type*} [DecidableEq U] (Indep : Finset U → Prop) :
    ∃ pick : Finset U → Finset U → Finset U, is_max_card_extension_selector Indep pick := by
  classical
  have h : ∀ S X : Finset U, ∃ P : Finset U, Indep S →
      (P ⊆ X ∧ Indep (S ∪ P) ∧ ∀ T : Finset U, T ⊆ X → Indep (S ∪ T) → T.card ≤ P.card) := by
    intro S X
    by_cases hS : Indep S
    · have hne : (X.powerset.filter (fun T => Indep (S ∪ T))).Nonempty :=
        ⟨∅, by simp [hS]⟩
      obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card hne
      rw [Finset.mem_filter, Finset.mem_powerset] at hP
      exact ⟨P, fun _ => ⟨hP.1, hP.2, fun T h1 h2 => hmax T (by
        rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨h1, h2⟩)⟩⟩
    · exact ⟨∅, fun h => absurd h hS⟩
  choose pick hpick using h
  exact ⟨pick, fun S X hS => hpick S X hS⟩
