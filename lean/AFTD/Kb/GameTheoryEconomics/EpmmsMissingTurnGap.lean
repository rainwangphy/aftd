import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsReverseLowItem
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_missing_turn_gap

Topic: fair_division   Node: 35d834717b47

Provenance: helper lemma. OP-3130, IN-2742. Turn the pair of split pieces in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Helper for arXiv:2612.06515 Section 6.

Suppose A reaches the price of X to a voter but A together with X cannot give two approvals, and no three bundles covering the complement of X all reach its price. Every cut of B together with Y has one side strictly below X and one side strictly above it.
-/

theorem epmms_missing_turn_gap {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : E3130.Spare.indexed a b c i)
    (A B X Y : E3130.Goods m) (p : E3130.Spare.four A B X Y)
    (xa : E3130.worth (u b) X ≤ E3130.worth (u b) A)
    (no : ¬ E3130.Spare.double u b (A ∪ X))
    (miss : ¬ ∃ L M N, E3130.Spare.four L M N X ∧
      E3130.worth (u b) X ≤ E3130.worth (u b) L ∧
      E3130.worth (u b) X ≤ E3130.worth (u b) M ∧
      E3130.worth (u b) X ≤ E3130.worth (u b) N)
    (S : E3130.Goods m) (s : S ⊆ B ∪ Y) :
    (E3130.worth (u b) S < E3130.worth (u b) X ∧
     E3130.worth (u b) X < E3130.worth (u b) ((B ∪ Y) \ S)) ∨
    (E3130.worth (u b) X < E3130.worth (u b) S ∧
     E3130.worth (u b) ((B ∪ Y) \ S) < E3130.worth (u b) X) := by
  by_cases hS : E3130.worth (u b) S < E3130.worth (u b) X
  · left
    exact ⟨hS, E3130.Reverse.noSmallRest hu e p xa no s hS.le⟩
  by_cases hT : E3130.worth (u b) ((B ∪ Y) \ S) < E3130.worth (u b) X
  · right
    have hT_sub : (B ∪ Y) \ S ⊆ B ∪ Y := Finset.sdiff_subset
    have hT_rest := E3130.Reverse.noSmallRest hu e p xa no hT_sub hT.le
    rw [Finset.sdiff_sdiff_eq_self s] at hT_rest
    exact ⟨hT_rest, hT⟩
  exfalso
  have leS : E3130.worth (u b) X ≤ E3130.worth (u b) S := not_lt.mp hS
  have leT : E3130.worth (u b) X ≤ E3130.worth (u b) ((B ∪ Y) \ S) := not_lt.mp hT
  have q : E3130.Spare.four A S ((B ∪ Y) \ S) X := by
    have q0 : E3130.Spare.four B Y A X := p.cd.ab.bc
    have h_dj : Disjoint S ((B ∪ Y) \ S) := disjoint_sdiff_self_right
    have h_un : S ∪ ((B ∪ Y) \ S) = B ∪ Y := Finset.union_sdiff_of_subset s
    have r := q0.replace h_dj h_un
    exact r.bc.ab
  exact miss ⟨A, S, (B ∪ Y) \ S, q, xa, leS, leT⟩
