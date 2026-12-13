import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightStripAscendingBridgeReduction
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_ascending_bridge_test_iff_witness_descent

Topic: combinatorics   Node: fd67b337c78d

Provenance: helper lemma. OP-2872, arXiv:2612.03291v1 §7. Finite sign walks and the witness–descent conjecture.

The unrestricted witness–descent inequality for all finite sign walks is equivalent to its restriction to walks starting at zero and ending at their maximum while remaining nonnegative.
-/

theorem recaman_ascending_bridge_test_iff_witness_descent :
    (∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u →
       (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card) ↔
    (∀ (H M : Nat) (v : Fin (M+1) → Int), finite_walk M v →
       v 0=0 → v (Fin.last M)=H → (∀ i, 0≤v i ∧ v i≤H) →
       (finite_walk_witnessed_up_steps v).card ≤ (finite_walk_down_steps v).card) := by
  constructor
  · intro all H M v hv _ _ _
    exact all M v hv
  · intro test N u hu
    let levels:=Finset.univ.image u
    have ne : levels.Nonempty := ⟨u 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
    let b:=levels.min' ne
    let e:=levels.max' ne
    have h (i : Fin (N+1)) : b≤u i ∧ u i≤e := by
      have y : u i∈levels := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact ⟨Finset.min'_le _ _ y,Finset.le_max' _ _ y⟩
    let H:=(e-b).toNat
    have width : b+H=e := by have :=h 0;dsimp [H];omega
    obtain ⟨M,v,w,s,t,bd,dd,ww⟩:=recaman_height_strip_ascending_bridge_reduction u hu b H
      (fun i => by rw [width];exact h i)
    exact ww.trans ((test H M v w s t bd).trans_eq dd)
