import AFTD.Prelude
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# interval_order_cm_nonempty

Topic: combinatorics   Node: c0ff501df9a4

Provenance: helper lemma. Helper for OP-4707, arXiv:2612.45590, Section 2 and Question 7.2.

With the interval homology condition, each open interval across a grade gap of at least two is nonempty. This checks the augmentation at reduced degree minus one.
-/

theorem interval_order_cm_nonempty {L : Type*} [Fintype L] [PartialOrder L]
    [GradeOrder ℕ L] (K : Type*) [Field K] (o : L ↪ ℕ)
    (h : interval_order_cohen_macaulay K o) {x y : L}
    (xy : x < y) (gap : grade ℕ x + 1 < grade ℕ y) : ∃ z : L, x < z ∧ z < y := by
  classical
  let c : Finset L → K := fun S => if S = ∅ then 1 else 0
  have hc : ∀ S, c S ≠ 0 → S.card = 0 ∧
      (∀ z ∈ S, x < z ∧ z < y) ∧ IsChain (· ≤ ·) (S : Set L) := by
    intro S ne
    have he : S = ∅ := by by_contra hn; exact ne (if_neg hn)
    subst S
    simp
  have hz : @simplicial_boundary L _ (Classical.typeDecidableEq L) (LinearOrder.lift' o o.injective) K _ c = 0 := by
    funext S
    simp [simplicial_boundary, c]
  obtain ⟨b, hb, eq⟩ := h x y xy 0 (by simpa using gap) c hc hz
  by_contra none
  have z : b = 0 := by
    funext S
    change b S = 0
    by_contra ne
    obtain ⟨card, inside, _⟩ := hb S ne
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact none ⟨v,inside v hv⟩
  have e := congrFun eq ∅
  simp [z, simplicial_boundary, c] at e
