import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileHittingToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_two_list_suffices

Topic: information   Node: aa963b0c096a

Provenance: helper lemma. OP-4256, IN-2886. For coloring_profile_one_extra_row on the route to coloring_profile_nested_shared_optimum. Uses the whole-row deletion method of OP-3937 and the signed independence polynomial of arXiv:2612.27023 Theorem IV.13. The implication needed after the two-list comparison.

For t rows assume the numerical comparison ColoringDouble.comparison t for all feasible counts. Then any distinct rows of size at least two covering the alphabet with largest row h and another row l such that all intersections of distinct rows after omitting l lie in h have valid loads of nonpositive anchor cost at their independence radius.
-/

namespace ColoringDouble
open Finset
noncomputable section

def comparison (t : ℕ) : Prop :=
  ∀ (h l : Fin t) (s : Fin t → ℕ) (m : ℕ) (r u v : Fin t → ℕ) (z : ℝ),
    h ≠ l → (∀ i, s i ≤ s h) → (∀ i, 2 ≤ s i) → 0 < z → (s h:ℝ)*z < 1 →
    feasible h l s m r u v → test h l s m r u v z →
      ∃ k, ColoringAnchor.valid s k h ∧ ColoringAnchor.cost s k h z ≤ 0

lemma boundary {t : ℕ} (h : Fin t) (s : Fin t → ℕ) (z : ℝ) (eq : (s h:ℝ)*z = 1) :
    ∃ k, ColoringAnchor.valid s k h ∧ ColoringAnchor.cost s k h z ≤ 0 := by
  let k (i) := if i = h then s h else 0
  refine ⟨k,⟨by simp [k],fun i => ?_,fun i => ?_⟩,?_⟩
  · unfold k
    split <;> simp
  · by_cases a : i = h <;> simp [a,k]
  let d (i) := 1 - ((s i - k i : ℕ):ℝ) * z
  have per (j : Fin (s h)) (_ : j ∈ univ) :
      (∏ i, if j.val < k i then (1:ℝ) else d i) = ∏ i, d i := by
    refine prod_congr rfl fun i _ => ?_
    by_cases e : i = h
    · subst i
      simp [d,k]
    simp [k,e]
  change (∏ i, d i) - z * (∑ j : Fin (s h), ∏ i, if j.val < k i then (1:ℝ) else d i) ≤ 0
  rw [sum_congr rfl per,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,mul_comm z,eq,one_mul,sub_self]

end
end ColoringDouble

open Finset ColoringDouble in
theorem coloring_profile_two_list_suffices {t n : ℕ} (cmp : comparison t)
    (A : Fin t → Finset (Fin n))
    (h l : Fin t) (distinct : h ≠ l) (top : ∀ i, (A i).card ≤ (A h).card)
    (size : ∀ i, 2 ≤ (A i).card) (inj : Function.Injective A) (cover : univ.biUnion A = univ)
    (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z) :
    ∃ k, ColoringAnchor.valid (fun i => (A i).card) k h ∧
      ColoringAnchor.cost (fun i => (A i).card) k h z ≤ 0 := by
  rcases (ColoringAnchor.rowLimit hz h).eq_or_lt with e|lt
  · exact boundary h (fun i => (A i).card) z e
  have lim (i) : ((A i).card:ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (top i)) hz.1.le).trans_lt lt
  obtain ⟨fe,te⟩ := coloring_profile_two_list_reduction A h l inj cover hit hz lim
  exact cmp h l (fun i => (A i).card) _ _ _ _ z distinct top size hz.1 lt fe te
