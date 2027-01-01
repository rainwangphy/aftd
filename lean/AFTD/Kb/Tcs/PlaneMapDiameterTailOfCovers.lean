import AFTD.Prelude
import AFTD.Kb.Tcs.PlaneFaceMerge
import AFTD.Kb.Tcs.PlaneMapDiameterTail
import AFTD.Kb.Tcs.IsRootedPlanePair
import AFTD.Kb.Tcs.PlaneMapIncidence

/-!
# plane_map_diameter_tail_of_covers

Topic: graphs   Node: 0da99a455bc0

Provenance: helper lemma. OP-4809, reduction of the stochastic order in arXiv:2612.48978 §6.1.

If for every single face merge the diameter tail is nondecreasing at every natural threshold, then it is nondecreasing along every nonempty chain of face merges at every real threshold.
-/

theorem plane_map_diameter_tail_of_covers
    (step : ∀ d e : Multiset ℕ, plane_face_merge d e → ∀ k : ℕ,
      plane_map_diameter_tail d k ≤ plane_map_diameter_tail e k)
    {d e : Multiset ℕ} (h : Relation.TransGen plane_face_merge d e) (t : ℝ) :
    plane_map_diameter_tail d t ≤ plane_map_diameter_tail e t := by
  have discretize (x : Multiset ℕ) : plane_map_diameter_tail x t =
      plane_map_diameter_tail x ⌈t⌉₊ := by
    have hh (m : ℕ) : t ≤ (m : ℝ) ↔ (⌈t⌉₊ : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_le, Nat.ceil_le]
    unfold plane_map_diameter_tail
    simp only [hh]
  rw [discretize d, discretize e]
  induction h with
  | single h => exact step _ _ h _
  | tail _ h ih => exact ih.trans (step _ _ h _)
