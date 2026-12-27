import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeakLaminarProp

/-!
# weak_laminar_one_seat_unanimous

Topic: social_choice   Node: 609ebe7a2c0b

Provenance: original. Related work: arXiv:2612.37812 Definition 7

For any type C with decidable equality, finite nonempty type V, profile A : V → Finset C, committee size k : ℕ, and committee W : Finset C, if IsWeakLaminarProp A k W holds and k = 1, then there exists a subset D : Finset C such that A v = D for all v : V.
-/

/-- Every weak laminar instance with committee size k = 1 is unanimous. -/
theorem weak_laminar_one_seat_unanimous {C : Type*} [DecidableEq C]
    {V : Type} [Fintype V] [Nonempty V] (A : V → Finset C) (k : ℕ) (W : Finset C)
    (h : IsWeakLaminarProp A k W) (hk : k = 1) :
    ∃ D : Finset C, ∀ v, A v = D := by
  induction h with
  | unanimous A D k h1 h2 hconst W hW =>
      exact ⟨D, hconst⟩
  | universal A c k h2 hmem hnc W' hW' ih =>
      omega
  | disjoint_sum A1 A2 k1 k2 h1 h2 hdisj hcard W1 W2 hW1 hW2 ih1 ih2 =>
      omega
  | equiv e A k W hA ih =>
      obtain ⟨D, hD⟩ := ih hk
      exact ⟨D, fun v => hD (e v)⟩
