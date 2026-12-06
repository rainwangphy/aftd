import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CycleGraphRootedConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CycleGraphAntipodalConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutVertexSymmetricTerminalStrongSignature
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cycle_graph_antipodal_strong_target_signature

Topic: graphs   Node: a00eae19fd09

Provenance: helper lemma. Terminal-block target signatures toward arXiv:2612.00029, Conjecture 1.

In every cycle of order n≥4, an antipodal target satisfies both the half bound and the stronger target-only bound.
-/

theorem cycle_graph_antipodal_strong_target_signature (n : ℕ) (hn : 4 ≤ n) :
    let G := SimpleGraph.cycleGraph n
    let r : Fin n := ⟨0,by omega⟩
    let z : Fin n := ⟨n/2,by omega⟩
    let h := connected_vertex_subset_count_through G r
    let q := connected_vertex_subset_count_through_two G r z
    2*q ≤ h ∧ connected_vertex_subset_count_through G z ≤ q*(h-2*q)+q+1 := by
  dsimp only
  rw [cycle_graph_rooted_connected_vertex_subset_count n (by omega) ⟨0, by omega⟩]
  rw [cycle_graph_rooted_connected_vertex_subset_count n (by omega) ⟨n/2, by omega⟩]
  rw [cycle_graph_antipodal_connected_vertex_subset_count n (by omega)]
  have harith :
      2 * (1 + (n - 1) * (n - 1) / 4) ≤ 1 + n * (n - 1) / 2 ∧
      1 + n * (n - 1) / 2 ≤
        (1 + (n - 1) * (n - 1) / 4) *
          (1 + n * (n - 1) / 2 - 2 * (1 + (n - 1) * (n - 1) / 4)) +
        (1 + (n - 1) * (n - 1) / 4) + 1 := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
      subst n
      have hsub1 : 2 + k + (2 + k) - 1 = 2*k + 3 := by omega
      have hsub2 : 2 + k + (2 + k) = 2*k + 4 := by omega
      have h4 : (2 + k + (2 + k) - 1) * (2 + k + (2 + k) - 1) / 4 =
          k*k + 3*k + 2 := by
        rw [hsub1]
        have hsq : (2*k+3)*(2*k+3) = 4*(k*k+3*k+2)+1 := by ring
        rw [hsq]
        rw [show 4*(k*k+3*k+2)+1 = 1 + 4*(k*k+3*k+2) by omega]
        rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
        norm_num
      have h2 : (2 + k + (2 + k)) * (2 + k + (2 + k) - 1) / 2 =
          2*k*k + 7*k + 6 := by
        rw [hsub1, hsub2]
        have hmul : (2*k+4)*(2*k+3) = 2*(2*k*k+7*k+6) := by ring
        rw [hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      rw [h4, h2]
      have hsub : 1 + (2*k*k+7*k+6) - 2*(1+(k*k+3*k+2)) = k+1 := by
        have h : 1 + (2*k*k+7*k+6) = 2*(1+(k*k+3*k+2)) + (k+1) := by ring
        rw [h, Nat.add_sub_cancel_left]
      rw [hsub]
      constructor <;> nlinarith
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
      subst n
      have hsub1 : 2 * (2 + k) + 1 - 1 = 2*k + 4 := by omega
      have hsub2 : 2 * (2 + k) + 1 = 2*k + 5 := by omega
      have h4 : (2 * (2 + k) + 1 - 1) * (2 * (2 + k) + 1 - 1) / 4 =
          k*k + 4*k + 4 := by
        rw [hsub1]
        have hsq : (2*k+4)*(2*k+4) = 4*(k*k+4*k+4) := by ring
        rw [hsq, Nat.mul_div_right _ (by norm_num : 0 < 4)]
      have h2 : (2 * (2 + k) + 1) * (2 * (2 + k) + 1 - 1) / 2 =
          2*k*k + 9*k + 10 := by
        rw [hsub1, hsub2]
        have hmul : (2*k+5)*(2*k+4) = 2*(2*k*k+9*k+10) := by ring
        rw [hmul, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      rw [h4, h2]
      have hsub : 1 + (2*k*k+9*k+10) - 2*(1+(k*k+4*k+4)) = k+1 := by
        have h : 1 + (2*k*k+9*k+10) = 2*(1+(k*k+4*k+4)) + (k+1) := by ring
        rw [h, Nat.add_sub_cancel_left]
      rw [hsub]
      constructor <;> nlinarith
  exact harith
