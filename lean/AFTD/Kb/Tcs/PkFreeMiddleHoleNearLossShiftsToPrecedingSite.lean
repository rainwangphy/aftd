import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeMiddleHoleNearLossForcesRotatedEndpoints
import AFTD.Kb.Tcs.PkFreeHoleUncoveredRobberIsFarOrReplacementMiddle
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresBothAlternatingTriples
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix

/-!
# pk_free_middle_hole_near_loss_shifts_to_preceding_site

Topic: graphs   Node: fa696990b4b3

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Continuations of the middle-hole argument using the guarded-subdivision checker. Experiments 70484.

In a connected graph with no induced path of order k, k at least eight, take a losing near position at a k-hole. The robber sees exactly 013 and cops occupy 2 and 4 through k minus one. Rotate the labeling back one step. There is a cycle agreeing with this rotation except possibly at the new site 1, and a neighbor of the current robber giving the same losing near position there. The middle state with the robber on that new site 1 and cops on sites 3 through k minus one is losing too.
-/

theorem pk_free_middle_hole_near_loss_shifts_to_preceding_site {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (y : V)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (ly : ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩
      else Op606Rotation.block f i) y) :
    ∃ (F : SimpleGraph.cycleGraph k ↪g G) (v : V),
      (∀ i : Fin k, i.val≠1 → F i=f (i+⟨k-1,by omega⟩)) ∧
      G.Adj y v ∧ (∀ i, G.Adj v (F i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3) ∧
      ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then F ⟨2,by omega⟩
        else Op606Rotation.block F i) v ∧
      ¬CopsCanWinFrom G (k-3) (Op606Rotation.block F) (F ⟨1,by omega⟩) := by
  obtain ⟨g,v,_,_,yv,_,Vv,_,lv⟩:=pk_free_middle_hole_near_loss_forces_rotated_endpoints G hc hk hp f y Y ly
  let a : Fin k:=⟨k-1,by omega⟩
  let H:=Op606Rotation.turn f a
  have shift (i : Fin k) : (i+a).val=if i.val=0 then k-1 else i.val-1 := by
    have:=i.isLt
    rw [Fin.val_add]
    dsimp [a];split
    · rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  have pos (i : Fin k) (l : i.val≠1) : G.Adj v (H i) ↔ i.val=0 ∨ i.val=3 := by
    change G.Adj v (f (i+a)) ↔ _
    rw [Vv,shift]
    have:=i.isLt
    split <;> omega
  have short (i : Fin k) (e : G.Adj v (H i)) : i.val<4 := by
    by_cases h : i.val=1
    · omega
    have:=(pos i h).mp e;omega
  have eq : Op606Guard.Roll.group hk f=Op606Guard.Paired.first hk H := by
    funext i
    unfold Op606Guard.Roll.group Op606Guard.Paired.first Op606Rotation.block
    have:=i.isLt
    split_ifs
    all_goals
      change f _ = f (_ + a)
      apply congrArg f;apply Fin.ext;rw [shift];dsimp
  change ¬CopsCanWinFrom G (k-3) (Op606Guard.Roll.group hk f) v at lv
  rw [eq] at lv
  obtain ⟨z,vz,lz⟩:=Op606Guard.Paired.evade (D:=Op606Rotation.block H) lv (by
    intro i
    unfold Op606Guard.Paired.first Op606Rotation.block
    split
    · right;rw [H.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
      dsimp [Op606Long.cyclic];omega
    · exact .inl rfl) ⟨⟨0,by omega⟩,(pos ⟨3,by omega⟩ (by dsimp;omega)).mpr (.inr rfl)⟩
  have safe : ¬Op606Train.covered G (Op606Rotation.block H) z :=
    fun c => lz (Op606Rotation.covered_win c)
  rcases pk_free_hole_uncovered_robber_is_far_or_replacement_middle G (by omega) hp H z safe with off|⟨F,r,agree⟩
  · exfalso
    obtain ⟨R,hz,conn,far,boundary⟩:=Op606Guard.region H z off
    have full:=pk_free_hole_four_site_gate_complete G (by omega) hp H R conn far v
      (fun i e => (off i).2 (e ▸ vz.symm)) ⟨⟨3,by omega⟩,(pos _ (by dsimp;omega)).mpr (.inr rfl)⟩
      short ⟨z,hz,vz⟩
    exact lz (pk_free_hole_dominated_far_region_of_length_at_least_eight G hc hk hp H R conn far boundary
      ⟨v,fun x hx => .inr (full x hx)⟩ z hz)
  have same : Op606Rotation.block F=Op606Rotation.block H := by
    funext i;exact agree _ (by dsimp;omega)
  refine ⟨F,v,agree,yv,?_,?_,?_⟩
  · intro i
    by_cases b : i.val=1
    · rw [show i=⟨1,by omega⟩ from Fin.ext b,r]
      exact iff_of_true vz (.inr (.inl rfl))
    rw [agree _ b,pos _ b];omega
  · rw [same,agree ⟨2,by omega⟩ (by dsimp;omega)]
    exact lv
  · rwa [same,r]
