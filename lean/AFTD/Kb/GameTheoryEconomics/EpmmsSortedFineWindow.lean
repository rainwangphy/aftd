import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedPackingWindow
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction

/-!
# epmms_sorted_fine_window

Topic: fair_division   Node: 22e24743fa26

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

For each voter let G be total value less four copies of X. Suppose the sorted pair satisfies both traps, prices from the first voter to the second, and the paired demand condition outside X in that direction. If prices of items of Y are bounded by positive δ and ε for the two voters and G for the first is at least 14δ, G for the second lies strictly between minus two ε and ε.
-/

set_option maxHeartbeats 2200000
open E3130 E3130.Obstacle E3130.Spare E3130.Ordering

theorem epmms_sorted_fine_window {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (price : E3130.Obstacle.prices u a b X Y) (ins : insists u a b X)
    (δ ε : ℝ) (d : 0 < δ) (r : 0 < ε) (small : ∀ j ∈ Y, u a j ≤ δ)
    (room : 14*δ ≤ E3130.Sieve.excess (u a) X) (fine : ∀ j ∈ Y, u b j ≤ ε) :
    -2*ε < E3130.Sieve.excess (u b) X ∧ E3130.Sieve.excess (u b) X < ε := by
  obtain ⟨D,E,F,p,⟨da,ea,fa⟩,⟨db,eb,fb⟩,dj,yx,zy,nx⟩ :=
    E3130.SortedBins.together hu e o ta tb price
  apply epmms_paired_packing_window u hu a b c i e D E F X Y p dj nx ins δ ε d r small room fine
  · unfold E3130.Sieve.excess at room
    exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨db.le.trans zy,eb.le.trans zy,fb.le.trans zy⟩
