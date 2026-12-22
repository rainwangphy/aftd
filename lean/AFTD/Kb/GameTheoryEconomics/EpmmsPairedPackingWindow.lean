import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedCommonPacking
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_paired_packing_window

Topic: fair_division   Node: fd60215ee64b

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Under the paired demand condition outside the rejected X, suppose all goods outside X and Y fit in three bins of value at most X to the chooser and at most a quarter of total plus δ/2 to the divider. Here δ and ε are positive bounds on individual Y prices for divider and chooser. If the divider’s total minus four times X covers fourteen δ, the chooser’s total minus four times X lies strictly between minus two ε and ε.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Obstacle E3130.Ordering E3130.Spare Finset
namespace E3130.Sieve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {v : Fin m → ℝ}
    {A B D E F P Q R X Y W U V : Goods m} {l h δ : ℝ}
open E3130.Fill
lemma fourOut (p : four D E F (X ∪ Y)) : four (X ∪ Y) D E F :=
  p.cd.bc.ab

lemma coverX (hu : ∀ k j, 0 ≤ u k j) (p : four D E F (X ∪ Y)) (dj : Disjoint X Y)
    (d : 0 < δ) (small : ∀ j ∈ Y, u b j ≤ δ)
    (h : E3130.Sieve.fits (u b) D E F (worth (u b) X))
    (r : E3130.Sieve.excess (u b) X + 2*δ ≤ 0) : takes u b X := by
  have total := fourSum p (u b)
  rw [worth_add _ dj] at total
  unfold E3130.Sieve.excess at r
  have q : E3130.Fill.quote (u b) X Y δ 0 := by
    refine ⟨le_rfl,dj,D,E,F,worth (u b) X - worth (u b) D,worth (u b) X - worth (u b) E,
      worth (u b) X - worth (u b) F,fourOut p,⟨sub_nonneg.mpr h.1,.inl (by linarith)⟩,
      ⟨sub_nonneg.mpr h.2.1,.inl (by linarith)⟩,⟨sub_nonneg.mpr h.2.2,.inl (by linarith)⟩,
      by linarith⟩
  simpa using useQuote (u:=u) (k:=b) (S:=∅) (hu b) q d small (empty_subset _)
    (by simp [worth,additive_valuation])

end E3130.Sieve
open E3130.Sieve

theorem epmms_paired_packing_window {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (D E F X Y : Goods m) (p : four D E F (X ∪ Y)) (dxy : Disjoint X Y)
    (bx : ¬takes u b X) (ins : insists u a b X)
    (δ ε : ℝ) (d : 0 < δ) (r : 0 < ε) (small : ∀ j ∈ Y, u a j ≤ δ)
    (room : 14*δ ≤ E3130.Sieve.excess (u a) X) (fine : ∀ j ∈ Y, u b j ≤ ε)
    (fa : E3130.Sieve.fits (u a) D E F ((worth (u a) univ + 2*δ)/4))
    (fb : E3130.Sieve.fits (u b) D E F (worth (u b) X)) :
    -2*ε < E3130.Sieve.excess (u b) X ∧ E3130.Sieve.excess (u b) X < ε := by
  constructor
  · by_contra! bad
    exact bx (coverX hu p dxy r fine fb (by linarith))
  by_contra! bad
  have z := r.le.trans bad
  exact epmms_paired_common_packing u hu a b c i e D E F X Y p dxy bx ins δ d small room
    (fun j hj => (fine j hj).trans bad)
    fa ⟨fb.1.trans (by linarith),fb.2.1.trans (by linarith),fb.2.2.trans (by linarith)⟩
