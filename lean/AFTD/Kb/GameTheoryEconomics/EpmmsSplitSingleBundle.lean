import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider

/-!
# epmms_split_single_bundle

Topic: fair_division   Node: 504086cde6af

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Let a, b, c and i be distinct agents in a nonnegative additive instance. Let A,B,C,Y partition the goods. Suppose a and c reject Y, agent a accepts A, and a values B and C together at least twice as much as Y. If b can divide B and C together into two accepted bundles, then the complement of Y can be divided into bundles accepted by a, b and c respectively.
-/

set_option maxHeartbeats 1600000
open E3130 E3130.Spare E3130.Obstacle Finset

theorem epmms_split_single_bundle {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin n) (e : indexed a b c i)
    (A B C Y : Goods m) (h : four A B C Y)
    (ay : ¬takes u a Y) (cy : ¬takes u c Y) (aa : takes u a A)
    (rest : 2 * worth (u a) Y ≤ worth (u a) B + worth (u a) C)
    (db : double u b (B ∪ C)) : win u a b c Y := by
  by_contra no
  by_cases ca : takes u c A
  · obtain ⟨P,Q,dj,eq,bp,bq⟩ := db
    have r := h.ab.bc.replace dj eq
    have f := block hu (swapIndex e) (Spare.flip no) r bp bq ay cy aa ca
    have w := congrArg (worth (u a)) eq
    rw [worth_add _ dj,worth_add _ h.ab.bc.dj] at w
    have p := f.low hu (swapIndex e)
    have q := f.flip.low hu (swapIndex e)
    linarith
  exact forbid hu e no h aa ca cy db
