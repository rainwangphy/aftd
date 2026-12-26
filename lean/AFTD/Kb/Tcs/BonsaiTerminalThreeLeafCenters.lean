import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalDirectionCenters
import AFTD.Kb.Tcs.BonsaiTerminalCenterWidth
import AFTD.Kb.Tcs.BonsaiTerminalThinRank
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiTerminalLeafWidth
import AFTD.Kb.Tcs.BonsaiTerminalRankOneBand
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_terminal_three_leaf_centers

Topic: combinatorics   Node: 0bc5725d9e5c

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2536. Terminal quotients and pole means, experiments 70064, 79915, 79933 and 80108.

For two induced forests of the same order, each with at most three leaves, suppose their sample forms differ by (Y−X)W for a nonzero W. Then two integer combinations of the Y rows of W have different mean X exponents in their supports.
-/

open Polynomial BonsaiCentroid in
theorem bonsai_terminal_three_leaf_centers
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (W : Polynomial (Polynomial ℤ)) (nz : W ≠ 0)
    (hl : (BonsaiLeaf.tips A U).card ≤ 3) (hr : (BonsaiLeaf.tips B V).card ≤ 3)
    (fac : (X - C X)*W = BonsaiLeaf.form A U - BonsaiLeaf.form B V) :
    let S := fun c : ℕ → ℤ => (∑ i ∈ W.support, C (c i) * W.coeff i).support
    ∃ c d, (S c).card * (∑ j ∈ S d, j) ≠ (S d).card * (∑ j ∈ S c, j) := by
  dsimp only
  by_contra! bad
  have t : tie W := bad
  obtain ⟨eq,hz⟩ := axes size fac
  have band : Band W U.card 3 := fun {_ _} h => BonsaiIdeals.band ha hb size hl hr fac h
  have rank := bonsai_terminal_thin_rank W U.card band eq hz t
  have band' : Band W (U.card-1) 1 := by
    intro i j h
    have := bonsai_terminal_rank_one_band ha hb size hl hr fac rank h
    omega
  have narrow := bonsai_terminal_center_width W (U.card-1) 1 0 0 band' eq
    (by decide) (by decide) t
  obtain ⟨i,hi⟩ := Polynomial.support_nonempty.mpr nz
  obtain ⟨j,hj⟩ := Polynomial.support_nonempty.mpr (mem_support_iff.mp hi)
  have small : (W.coeff i).support.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have x := active (i:=i) (W:=W) (j:=a) (mem_support_iff.mp ha)
    have y := active (i:=i) (W:=W) (j:=b) (mem_support_iff.mp hb)
    have := narrow _ x _ y
    have := narrow _ y _ x
    omega
  have := many _ (hz i) hj
  omega
