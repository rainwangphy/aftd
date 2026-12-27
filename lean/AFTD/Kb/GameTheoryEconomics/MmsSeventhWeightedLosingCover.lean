import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_seventh_weighted_losing_cover

Topic: fair_division   Node: 748157d01828

Provenance: helper lemma. OP-4106, IN-2833. Weighted extension of MmsDenials.tri in mms_seventh_three_picking_boards using MmsPicking.allocate from mms_single_deletion_orientation. Gives the three-loss price estimate in state/campaigns/subadditive_one_seventh_mms/averaging.md for the proposed subadditive_one_seventh_mms route. See arXiv:2506.21493, Theorem 13 for the underlying alternating picks method.

Let a finite family of boards for a monotone winning predicate have at most two boards per good. Suppose on each board the player moving first cannot force a win. On any collection U of goods each in exactly one board, put nonnegative weights. There is one losing subset of each board, together covering every shared good and at least half the total weight on U.
-/

set_option maxHeartbeats 1200000
open MmsPicking MmsDenials Finset

theorem mms_seventh_weighted_losing_cover {α ι : Type} [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (W : Finset α → Prop) (m : Monotone W)
    (A : ι → Finset α) (sp : MmsPicking.sparse A)
    (fail : ∀ i, ¬ MmsPicking.play (A i) W true)
    (U : Finset α) (one : ∀ x ∈ U, ∃! i, x ∈ A i)
    (w : α → ℝ) (nn : ∀ x, 0 ≤ w x) :
    ∃ (Z : ι → Finset α) (T : Finset α), (∀ i, Z i ⊆ A i ∧ ¬ W (Z i)) ∧
      (∀ x i j, i ≠ j → x ∈ A i → x ∈ A j → x ∈ Z i ∨ x ∈ Z j) ∧
      T ⊆ U ∧ (∑ x ∈ U, w x) ≤ 2 * ∑ x ∈ T, w x ∧
      ∀ x ∈ T, ∃ i, x ∈ Z i := by
  let F (S : Finset α) := (∑ x ∈ U, w x) ≤ 2 * ∑ x ∈ S, w x
  have fm : Monotone F := by
    intro S V sub h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn x)) (by norm_num))
  have firstU : play U F true := by
    apply MmsPicking.start fm
    intro S sub
    unfold F
    have t := sum_sdiff sub (f := w)
    by_cases ok : (∑ x ∈ U, w x) ≤ 2 * ∑ x ∈ S, w x
    · exact .inl ok
    right
    linarith
  let B : Option ι → Finset α
    | none => U
    | some i => A i
  let G : Option ι → Finset α → Prop
    | none => F
    | some i => dual W (A i)
  have mg : ∀ i, Monotone (G i) := by
    rintro (_|i)
    · exact fm
    exact dm m _
  have r : ready B G := by
    rintro (_|i) h
    · refine ⟨firstU,?_⟩
      rintro (_|j) ne
      · exact (ne rfl).elim
      exact dualplay (fail j)
    exact (h (dualplay (fail i))).elim
  have bs : sparse B := by
    intro x a b c ha hb hc ab ac
    have unique (t : x ∈ U) {i j} (hi : x ∈ A i) (hj : x ∈ A j) : i = j :=
      (one x t).unique hi hj
    rcases a with _|i <;> rcases b with _|j <;> rcases c with _|k
    · rfl
    · exact (ab rfl).elim
    · exact (ac rfl).elim
    · exact congrArg some (unique ha hb hc)
    · rfl
    · exact (ac (congrArg some (unique hb ha hc))).elim
    · exact (ab (congrArg some (unique hc ha hb))).elim
    exact congrArg some (sp x i j k ha hb hc
      (fun h => ab (congrArg some h)) (fun h => ac (congrArg some h)))
  obtain ⟨X,hX,pw⟩ := allocate (univ.biUnion B) B G
    (fun i => subset_biUnion_of_mem B (mem_univ i)) mg bs r
  refine ⟨fun i => A i \ X (some i),X none,fun i => ⟨sdiff_subset,(hX (some i)).2⟩,
    ?_,(hX none).1,(hX none).2,?_⟩
  · intro x i j ne hi hj
    by_cases left : x ∈ X (some i)
    · exact .inr (mem_sdiff.mpr ⟨hj, disjoint_left.mp
        (pw (show some i ≠ some j by simpa using ne)) left⟩)
    exact .inl (mem_sdiff.mpr ⟨hi,left⟩)
  intro x hx
  obtain ⟨i,hi,_⟩ := one x ((hX none).1 hx)
  exact ⟨i,mem_sdiff.mpr ⟨hi,disjoint_left.mp (pw (show none ≠ some i by simp)) hx⟩⟩
