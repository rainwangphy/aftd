import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneFaceMerge

/-!
# plane_face_merge_statistics

Topic: graphs   Node: ad821c1e1637

Provenance: helper lemma. OP-4809, check of the vertex formula of arXiv:2612.48978 §1 under §6.1 covers.

Along a nonempty chain of face merges from d to e, the edge count decreases strictly and the sum of the entries minus the face count is preserved, expressed by d.sum + e.card = e.sum + d.card.
-/

theorem plane_face_merge_statistics {d e : Multiset ℕ} (h : Relation.TransGen plane_face_merge d e) :
    e.sum < d.sum ∧ d.sum + e.card = e.sum + d.card := by
  have step : ∀ {x y}, plane_face_merge x y → x.sum = y.sum + 1 ∧ x.card = y.card + 1 := by
    rintro x y ⟨l,a,b,c,_,_,_,_,he,rfl,rfl⟩
    simp only [Multiset.sum_cons, Multiset.card_cons]
    exact ⟨by rw [← Nat.add_assoc, he]; omega, trivial⟩
  induction h with
  | single h => have := step h; omega
  | tail _ h ih => have := step h; omega
