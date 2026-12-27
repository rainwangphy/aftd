import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeakLaminarProp

/-!
# unanimous_profile_weak_laminar_prop

Topic: social_choice   Node: ef6f0705221e

Provenance: helper lemma. arXiv:2612.37812 Definition 7 (i)

For any type C with decidable equality, finite nonempty type V, profile A : V → Finset C, candidate set D : Finset C, natural number k : ℕ with 1 ≤ k and k ≤ D.card, if A v = D for all v : V, then for every subset W : Finset C with W ⊆ D and W.card = k, IsWeakLaminarProp A k W holds.
-/

/-- Every size-k subset of the unanimously approved candidate set D (with k <= |D|) is weak laminar proportional. -/
theorem unanimous_profile_weak_laminar_prop {C : Type*} [DecidableEq C]
    {V : Type} [Fintype V] [Nonempty V] (A : V → Finset C) (D : Finset C) (k : ℕ)
    (hk : 1 ≤ k) (hD : k ≤ D.card) (hunif : ∀ v, A v = D)
    (W : Finset C) (hW_sub : W ⊆ D) (hW_card : W.card = k) :
    IsWeakLaminarProp A k W := by
  exact IsWeakLaminarProp.unanimous A D k hk hD hunif W hW_sub hW_card
