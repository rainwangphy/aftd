import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeLiftMatchingBounds
import AFTD.Kb.Tcs.LuEdgeLiftSpaceBounds
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.V

/-!
# lu_edge_cycle_uniform_asymptotic_wide

Topic: graphs   Node: b270911ea4cd

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

An absolute positive natural b bounds the distance of the 4m-cycle count at a fixed edge from q^(m+2) by b(2m)q^(m+1) for k+5=4m, k at least two, any odd finite field and 2m at most q.
-/

set_option maxHeartbeats 2800000

namespace LUWide
open Polynomial Finset LUWalk LUEdge LURed Classical
variable {F : Type} [Field F] {k n m : ℕ} {u v : List F}
noncomputable section

variable [Fintype F]

theorem wide_bound {a : ℕ} (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) (hq : 2*m ≤ Nat.card F)
    (h : ∀ j, 0 < j → j ≤ 2*m →
      Nat.dist (LUPoly.population F (2*m) 0 j) (Nat.card F^(j+1)) ≤ a*(2*m)*Nat.card F^j)
    (hk : 2 ≤ k) (hkn : k+5=2*(2*m))
    {x y : V F k} (adj : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    Nat.dist (simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y (2*(2*m)))
      (Nat.card F^(m+2)) ≤ (20*(a+1))*(2*m)*Nat.card F^(m+1) := by
  rw [cycle_side hk hkn (by simp) adj,split_word]
  obtain ⟨hl,hu⟩ := twin_bound h2 hm
  have h1 := hu.trans (space_all F m hm)
  have h2' := (space_good h2 hm).trans (Nat.add_le_add_right hl _)
  have e : LURed.pop F m (m-1)=LURed.pop F m (m-2)+LUPoly.population F (2*m) 0 (m-1) := by
    simpa only [show m-2+1=m-1 by omega] using pop_succ F m (m-2)
  rw [e] at h1 h2'
  have h3 := h (m-1) (by omega) (by omega)
  have h4 := pop_bound hm hq (by omega : m-2 < m) h
  rw [Nat.sub_add_cancel (by omega)] at h3
  rw [show m-2+1=m-1 by omega] at h4
  exact LURed.numeric hm hq h3 h4 h1 h2'


end
end LUWide

theorem lu_edge_cycle_uniform_asymptotic_wide :
    ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [Finite F], (2 : F) ≠ 0 →
      ∀ k m : ℕ, 2 ≤ k → k+5 = 4*m → 2*m ≤ Nat.card F →
      ∀ x y : LUWalk.V F k, (lazebnik_ustimenko_lambda_graph F k).Adj x y →
        Nat.dist (simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k)
          x y (4*m)) (Nat.card F ^ (m+2)) ≤ b*(2*m)*Nat.card F ^ (m+1) := by
  obtain ⟨a,ha,h⟩ := lu_edge_divisor_mean
  refine ⟨20*(a+1),by omega,?_⟩
  intro F _ _ h2 k m hk hkn hq x y adj
  letI := Fintype.ofFinite F
  rw [show 4*m=2*(2*m) by omega]
  exact LUWide.wide_bound (a:=a) h2 (by omega) hq
    (fun r hr hrn => h F h2 _ (by omega) hq r 0 hr hrn (Nat.zero_le _)) hk (by omega) adj
