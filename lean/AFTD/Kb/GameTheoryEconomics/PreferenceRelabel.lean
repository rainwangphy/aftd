import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# preference_relabel

Topic: social_choice   Node: 983c4377fe30

Provenance: formalization of a published result. Source: arXiv:2612.47219 Section 2

The relabeling of a preference relation p by a permutation σ of alternatives ranks σ(x) weakly above σ(y) if and only if x is ranked weakly above y under p.
-/

/-- Relabeling of a preference relation by a permutation of alternatives. -/
def preference_relabel {A : Type*} (σ : Equiv.Perm A) (p : PreferenceRelation A) : PreferenceRelation A := {
  rel := fun x y => p.rel (σ.symm x) (σ.symm y)
  total := fun x y => p.total (σ.symm x) (σ.symm y)
  trans := fun x y z => p.trans (σ.symm x) (σ.symm y) (σ.symm z)
}
