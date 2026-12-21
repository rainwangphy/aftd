import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeMiddleHoleNearTripleCapture
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresNearTriple
import AFTD.Kb.Tcs.PkFreeCopBoundIffMiddleHoleStates
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.P6FreeThreeCopBound
import AFTD.Kb.Tcs.P7FreeFourCopBound
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_k_minus_three_cop_bound_from_six

Topic: graphs   Node: 91cdd004c2e2

Provenance: original. Related work: OP-606, arXiv:2610.36290, Conjecture 1.1. The range remaining after arXiv:2301.13175. Experiments 70590, 70592, 70593.

For every integer k at least six, on any finite connected graph with no induced path on k vertices, k minus three cops can catch the robber.
-/

theorem pk_free_k_minus_three_cop_bound_from_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (k : ℕ) (hk : 6≤k) (hp : IsPkFree G k) : HasCopWinStrategy G (k-3) := by
  by_cases h6 : k=6
  · subst k; exact p6_free_three_cop_bound G hc hp
  by_cases h7 : k=7
  · subst k; exact p7_free_four_cop_bound G hc hp
  have h8 : 8≤k:=by omega
  refine (pk_free_cop_bound_iff_middle_hole_states k (by omega)).mpr ?_ V G hc hp
  intro W _ H con hf f s hs C hC
  have es : s = (⟨1,lt_of_lt_of_le (by decide : 1<6) hk⟩:Fin k) := Fin.ext hs
  rw [es]
  have inj : Function.Injective (Op606Rotation.block f) := by
    intro i j e
    unfold Op606Rotation.block at e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (f.injective e)))
  apply Op606Guard.rearrange inj (fun i => hC ⟨i.val+3,by have:=i.isLt;omega⟩ (by dsimp;omega))
  by_contra loss
  obtain ⟨y,Y,l⟩:=pk_free_middle_hole_loss_requires_near_triple H (by omega) hf f loss
  exact l (pk_free_middle_hole_near_triple_capture H con h8 hf f y Y)
