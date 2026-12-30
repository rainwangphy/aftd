import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionIntersectingGap
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# kneser_tail_shadow_ratio

Topic: combinatorics   Node: 7a4ea5156c97

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For i ≤ r < m, let F be any family of r-subsets of Fin m. The minimum of its size and binomial(m−1,r), times binomial(m−1,r−i), is at most the size of its i-fold lower shadow times binomial(m−1,r).
-/

open Finset in
open scoped FinsetFamily in
theorem kneser_tail_shadow_ratio {m r i : ℕ} (hr : r < m) (hi : i ≤ r)
    (F : Finset (Finset (Fin m))) (hf : (F : Set (Finset (Fin m))).Sized r) :
    min F.card ((m-1).choose r) * (m-1).choose (r-i) ≤
      (∂^[i] F).card * (m-1).choose r := by
  induction i generalizing r F with
  | zero =>
    simpa using Nat.mul_le_mul_right ((m-1).choose r) (min_le_left F.card ((m-1).choose r))
  | succ i ih =>
    obtain ⟨G, sub, sz⟩ := exists_subset_card_eq (s := F)
      (min_le_left F.card ((m-1).choose r))
    have hg : (G : Set (Finset (Fin m))).Sized r := fun _ h => hf (sub h)
    have step := ARShadow.normalized (by omega) (by omega) (by omega) G hg
      (sz.trans_le (min_le_right _ _))
    rw [sz] at step
    have step' := step.trans (Nat.mul_le_mul_right _ (card_le_card (shadow_mono sub)))
    have ratio : min F.card ((m-1).choose r) * (m-1).choose (r-1) ≤
        min (∂ F).card ((m-1).choose (r-1)) * (m-1).choose r := by
      rw [min_mul (∂ F).card ((m-1).choose (r-1)) ((m-1).choose r)]
      refine _root_.le_min ?_ ?_
      · have he := Nat.choose_succ_right_eq (m-1) (r-1)
        rw [show r - 1 + 1 = r by omega, show m-1-(r-1)=m-r by omega] at he
        apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
        rw [mul_assoc _ ((m-1).choose r), he]
        nlinarith only [Nat.mul_le_mul_right ((m-1).choose (r-1)) step']
      · rw [mul_comm _ ((m-1).choose r)]
        exact Nat.mul_le_mul_right _ (min_le_right _ _)
    have low := ih (r := r-1) (by omega) (by omega) _ hf.shadow
    rw [Function.iterate_succ_apply, show r-(i+1)=r-1-i by omega]
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show r-1 ≤ m-1 by omega))
    calc
      _ = min F.card ((m-1).choose r) * (m-1).choose (r-1) *
          (m-1).choose (r-1-i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ratio
      _ = min (∂ F).card ((m-1).choose (r-1)) * (m-1).choose (r-1-i) *
          (m-1).choose r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ low
      _ = _ := by ring
