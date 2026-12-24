import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedFineWindow
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedPackingWindow
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_low_residual_gap

Topic: fair_division   Node: dc178eed3a97

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

With four distinct voter indices a,b,c,i and nonnegative additive prices, suppose b has a hard partition P,Q,R,X with favorite R and excluded piece X. Whenever W is a subset of R leaving R minus W priced at most X by b, some item of W costs strictly more than one third of the gap between X and P for b.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

theorem epmms_low_residual_gap {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (P Q R X W : Goods m) (h : hardAt u b P Q R X) (small : W ⊆ R)
    (cost : worth (u b) (R \ W) ≤ worth (u b) X) :
    ∃ j ∈ W, worth (u b) X < worth (u b) P + 3 * u b j := by
  by_contra! no
  let v := u b
  let x := worth v X
  let d := (x - worth v P) / 3
  have lo := h.low hu e
  have lq := h.flip.low hu e
  have pd : 0 < d := div_pos (sub_pos.mpr lo) (by norm_num)
  have cheap : ∀ j ∈ W, u b j ≤ d := by
    intro j hj
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (by
      dsimp [x,v]
      linarith only [no j hj])
  have xw := h.1.bc.ab.cd.bc.dj.symm.mono_right small
  have part : four P Q (R \ W) (X ∪ W) := by
    intro j
    have hj := h.1 j
    have k : j ∈ W → j ∈ R := @small j
    simp only [mem_union,mem_sdiff]
    grind
  have total : 0 < excess (u b) X + 2*d := by
    by_contra! z
    exact h.2.2.2.1 (coverX hu part xw pd cheap ⟨lo.le,lq.le,cost⟩ z)
  have large : 2*worth (u b) X + d < worth (u b) Q + worth (u b) (R \ W) + worth (u b) W := by
    unfold excess at total
    dsimp [d,x,v] at total ⊢
    linarith only [total, fourSum h.1 (u b),worth_diff (u b) small]
  have qr := h.1.ab.bc.dj
  obtain ⟨L,M,dis,eq,l,r⟩ := E3130.Turn.refill (x:=worth (u b) X) (hu b)
    (qr.mono_right (show R \ W ⊆ R from sdiff_subset))
    (qr.mono_right small) sdiff_disjoint
    (by linarith only [large,cost,pd]) (by linarith only [large,lq,pd])
    (by linarith only [large,pd]) (fun j hj => by linarith only [large,cheap j hj])
  rw [union_assoc,sdiff_union_of_subset small] at eq
  have dub := upperPair hu e b (h.1.ab.bc.replace dis eq)
    (lo.le.trans l) (lo.le.trans r) l r
  exact h.2.2.2.2.2 (by rwa [union_comm,← eq])
