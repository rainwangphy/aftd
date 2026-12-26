import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubelectoratePerfectRepresentation
import AFTD.Kb.GameTheoryEconomics.SubelectorateRuleSatisfiesPr
import AFTD.Kb.GameTheoryEconomics.IsConsistentRule
import AFTD.Kb.GameTheoryEconomics.IsValidAbcRule

/-!
# perfect_representation_union_singleton

Topic: social_choice   Node: 9600ff8ba4dd

Provenance: helper lemma. arXiv:2612.37812, Proof 5.18 of Theorem 5.17, perfect representation part.

For a valid consistent rule satisfying perfect representation on a profile, if W is the unique perfectly representing three-member committee on each of two disjoint nonempty subelectorates S and T, the winners on their union at size three form the singleton {W}.
-/

theorem perfect_representation_union_singleton
    (P : Fin 12 → Finset (Fin 4)) (R : Finset (Fin 12) → ℕ → Finset (Finset (Fin 4)))
    (valid : is_valid_abc_rule R) (cons : is_consistent_rule R)
    (pr : subelectorate_rule_satisfies_pr R P)
    (S T : Finset (Fin 12)) (W : Finset (Fin 4))
    (part : Disjoint S T ∧ S.Nonempty ∧ T.Nonempty)
    (hs : ∀ U, subelectorate_perfect_representation P S 3 U ↔ U = W)
    (ht : ∀ U, subelectorate_perfect_representation P T 3 U ↔ U = W) :
    R (S ∪ T) 3 = {W} := by
  have force (Q : Finset (Fin 12)) (hne : Q.Nonempty)
      (hq : ∀ U, subelectorate_perfect_representation P Q 3 U ↔ U = W) :
      R Q 3 = {W} := by
    have only (U) (hu : U ∈ R Q 3) : U = W :=
      (hq U).mp (pr Q 3 ⟨W, (hq W).mpr rfl⟩ U hu)
    obtain ⟨U, hu⟩ := (valid Q hne 3 (by decide) (by decide)).1
    have hw : W ∈ R Q 3 := only U hu ▸ hu
    ext V
    rw [Finset.mem_singleton]
    exact ⟨only V, fun e => e.symm ▸ hw⟩
  obtain ⟨hd, hS, hT⟩ := part
  have h1 := force S hS hs
  have h2 := force T hT ht
  rw [cons S T hd hS hT 3 (by simp [h1, h2]), h1, h2, Finset.inter_self]
