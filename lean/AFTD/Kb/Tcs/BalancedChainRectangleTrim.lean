import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainDegreeLibrary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_rectangle_trim

Topic: combinatorics   Node: 49202862b993

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For a relation E of size at most 2Ch and three observations of a list of rectangles, a library of size at most h/(32L) for L positive meets every edge of any observed rectangle contained in E which either has a side larger than 256LC+1 or belongs to a specified exceptional list U under the displayed size bound.
-/

open Finset in
set_option maxHeartbeats 1700000 in
theorem balanced_chain_rectangle_trim {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {C L h : ℕ} (E : Finset (α × α)) (size : E.card ≤ 2*C*h)
    (A B : ι → ℕ → Finset α) (U : Finset ι)
    (few : (1536*L*(256*L*C+1)*C+1)*U.card ≤ 8*(C*h)) :
    ∃ W : Finset α, 32*L*W.card ≤ h ∧
      ∀ r : ι, ∀ i ≤ 2, A r i ×ˢ B r i ⊆ E →
        ((A r i).card ≤ 256*L*C+1 → (B r i).card ≤ 256*L*C+1 → r ∈ U) →
        ∀ a ∈ A r i, ∀ b ∈ B r i, a ∈ W ∨ b ∈ W := by
  let D := 256*L*C+1
  obtain ⟨Z,z,high⟩ := balanced_chain_degree_library E D
  let T := U ×ˢ range 3
  let J := T.filter (fun u => (A u.1 u.2).card ≤ D)
  let W := J.biUnion (fun u => A u.1 u.2)
  have w : W.card ≤ U.card*3*D := by
    have c : J.card ≤ U.card*3 := by
      apply (card_filter_le _ _).trans
      simp [T]
    exact (card_biUnion_le_card_mul J (fun u => A u.1 u.2) D
      (fun _ h => (mem_filter.mp h).2)).trans (Nat.mul_le_mul_right _ c)
  have z1 : 64*L*Z.card ≤ h := by
    by_cases hc : C = 0
    · rw [hc] at size
      have a := Nat.mul_le_mul_left Z.card (show 1 ≤ D+1 by omega)
      have zz : Z.card = 0 := by omega
      simp [zz]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*C by omega)
    calc
      _ = Z.card*(256*L*C) := by ring
      _ ≤ Z.card*(D+1) := Nat.mul_le_mul_left _ (by unfold D; omega)
      _ ≤ 2*E.card := z
      _ ≤ 2*(2*C*h) := Nat.mul_le_mul_left _ size
      _ = 4*C*h := by ring
  have w1 : 64*L*W.card ≤ h := by
    by_cases hc : C = 0
    · rw [hc] at few
      have cu : U.card = 0 := by simpa using few
      have cw : W.card = 0 := by simpa [cu] using w
      simp [cw]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*C by omega)
    calc
      _ ≤ 8*C*(64*L*(U.card*3*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w)
      _ = (1536*L*D*C)*U.card := by ring
      _ ≤ (1536*L*D*C+1)*U.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ 8*(C*h) := few
      _ = 8*C*h := by ring
  refine ⟨Z ∪ W,?_,?_⟩
  · have le := Nat.mul_le_mul_left (32*L) (card_union_le Z W)
    nlinarith only [z1,w1,le]
  intro r i hi sub use a ha b hb
  rcases high _ _ sub a ha b hb with h|h|⟨ac,bc⟩
  · exact .inl (mem_union_left _ h)
  · exact .inr (mem_union_left _ h)
  · have hj : (r,i) ∈ J := mem_filter.mpr
      ⟨mem_product.mpr ⟨use ac bc,mem_range.mpr (by omega)⟩,ac⟩
    exact .inl (mem_union_right _ (mem_biUnion.mpr ⟨(r,i),hj,ha⟩))
