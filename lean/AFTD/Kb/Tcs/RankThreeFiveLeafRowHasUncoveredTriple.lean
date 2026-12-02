import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneFiveCubicNeighborsForceLargePartnerOrCompleteBlock

/-!
# rank_three_five_leaf_row_has_uncovered_triple

Topic: graphs   Node: b38c714a11ee

Provenance: helper lemma.

If each leaf meets at most three rows, a five-leaf row without a partner containing all five has a triple of leaves contained in no other row.
-/

open Finset
open scoped Classical
set_option maxHeartbeats 1000000

theorem rank_three_five_leaf_row_has_uncovered_triple
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) (v : H) (vc : v ∈ C)
    (degree : (N v).card = 5)
    (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3)
    (no_partner : ∀ w ∈ C, w ≠ v → ¬ N v ⊆ N w) :
    ∃ T ⊆ N v, T.card = 3 ∧ ∀ w ∈ C, w ≠ v → ¬ T ⊆ N w := by
  classical
  let F (l : L) := (C.filter (fun i => l ∈ N i)).erase v
  have small (l : L) (ln : l ∈ N v) : (F l).card ≤ 2 := by
    have contains : v ∈ C.filter (fun i => l ∈ N i) := Finset.mem_filter.mpr ⟨vc, ln⟩
    have er := Finset.card_erase_add_one contains
    have bound := rank l
    change (F l).card + 1 = (C.filter (fun i => l ∈ N i)).card at er
    omega
  by_contra! fail
  have triples (T : Finset L) (tn : T ⊆ N v) (tc : T.card = 3) :
      ∃ w, ∀ l ∈ T, w ∈ F l := by
    obtain ⟨w, wc, wv, sub⟩ := fail T tn tc
    refine ⟨w, ?_⟩
    intro l lt
    exact Finset.mem_erase.mpr ⟨wv, Finset.mem_filter.mpr ⟨wc, sub lt⟩⟩
  obtain ⟨w, hw⟩ := ImmunePartner2092.meet (N v) F (by omega) small triples
  obtain ⟨l, lv⟩ := Finset.card_pos.mp (by omega : 0 < (N v).card)
  have w_in := Finset.mem_erase.mp (hw l lv)
  have wc : w ∈ C := (Finset.mem_filter.mp w_in.2).1
  have wv : w ≠ v := w_in.1
  apply no_partner w wc wv
  intro l ln
  exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hw l ln)).2).2
