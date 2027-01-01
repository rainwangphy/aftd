import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCycleReplacement
import AFTD.Kb.Tcs.LongHoleUnblockedFailureForcesAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesOppositeBranches
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeAsteroidalTriple
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeLosingComponents
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_unblocked_replacement_outside_four

Topic: graphs   Node: a2e596bbd5fe

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Fix a hole of length c+3 in a finite connected graph with no longer hole, where c is at least three. Suppose c cops lose, there is no blocked full path and every charged vertex has at least two neighbors on this hole. Outside any four consecutive sites, there is a site with a losing replacement off the hole. More precisely, leave out the middle two of the four and open a gap on the remaining path. There is an interior gap with a losing robber clear of this path who can stay or step to a losing replacement at exactly that gap.
-/

namespace LongHoleRigid
open LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork LongHoleBeyond LongHoleCircuit
variable {V : Type*} {G : SimpleGraph V} {c j : ℕ} {r : V}
set_option maxHeartbeats 1600000

theorem moveToGap (pc : 3 ≤ c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (l : bad G (arc f) r c j) (jc : j < c) (sr : r∈safe G (arc f) c) :
    ∃ p a z, Rim G c (Set.range f) p a (arc f j) ∧ bad G p z c c ∧ z≠arc f j ∧ near G r z := by
  let t : Fin (c+3) := ⟨j+2,by omega⟩
  let g := Op606Rotation.turn f t
  have ran : Set.range g=Set.range f := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+t,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨i-t,by change f (i-t+t)=f i; rw [sub_add_cancel]⟩
  let D := LongHoleRoom.roster c c (arc g)
  let perm (i : Fin c) : Fin c :=
    ⟨if i.val < j then c-j+i.val else i.val-j,by split <;> omega⟩
  have inj : Function.Injective perm := by
    intro i k e
    have v := congrArg Fin.val e
    dsimp only [perm] at v
    apply Fin.ext
    split_ifs at v <;> omega
  let σ := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp inj)
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j (arc f) i) (D (σ i)) := by
    have lip : pos j i.val ≤ c := by unfold pos; split <;> omega
    change near G (arc f (pos j i.val)) (arc g (pos c (perm i).val))
    have ep : pos c (perm i).val=(perm i).val := if_pos (perm i).isLt
    rw [ep,arcEval f lip,arcEval g (perm i).isLt.le]
    right
    change G.Adj (f ⟨pos j i.val+2,by omega⟩) (f (⟨(perm i).val+2,by omega⟩+t))
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    have wrap (n : ℕ) (hn : c+3 ≤ n) (hn' : n < c+3+(c+3)) :
        n % (c+3) = n-(c+3) := by
      rw [Nat.mod_eq_sub_mod hn,Nat.mod_eq_of_lt (by omega)]
    have val : (⟨(perm i).val+2,by omega⟩+t : Fin (c+3)).val =
        ((perm i).val+2+(j+2))%(c+3) := rfl
    simp only [ne_eq,Fin.ext_iff,val]
    by_cases lt : i.val < j
    · have vi : (perm i).val=c-j+i.val := if_pos lt
      rw [vi,wrap _ (by omega) (by omega)]
      simp only [pos,if_pos lt]
      omega
    have vi : (perm i).val=i.val-j := if_neg lt
    rw [vi]
    simp only [pos,if_neg lt]
    by_cases last : i.val+1=c
    · rw [wrap _ (by omega) (by omega)]
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨z,e,k⟩ : ∃ z, near G r z ∧ ¬CopsCanWinFrom G c (fun i => D (σ i)) z := by
    by_contra! no
    exact l (.step _ _ _ (fun i => (mv i).imp_left Eq.symm)
      (fun z h => no z (h.imp_left Eq.symm)))
  have hg := frame pc g
  rw [ran] at hg
  have id : g 0 = arc f j := by
    change f (0+t) = _
    rw [zero_add,arcEval f jc.le]
  rw [id] at hg
  refine ⟨_,_,z,hg,fun win => k (Op606Triangle.reindex σ win),?_,e⟩
  intro eq
  exact sr j jc.le (by rwa [← eq])

end LongHoleRigid

theorem long_hole_unblocked_replacement_outside_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c)
    (un : ¬LongHoleFork.stopped G c)
    (f : SimpleGraph.cycleGraph (c+3) ↪g G) (t : LongHoleRigid.twice G c (Set.range f)) :
    ∃ j r q a z, 0<j ∧ j<c ∧ r∈LongHoleRoom.safe G (LongHoleCircuit.arc f) c ∧
      LongHoleRoom.bad G (LongHoleCircuit.arc f) r c j ∧ LongHoleTrace.near G r z ∧
      LongHoleCircuit.Rim G c (Set.range f) q a (LongHoleCircuit.arc f j) ∧
      z∉Set.range f ∧ G.Adj z a ∧ G.Adj z (q c) ∧
      (∀ i, i<c → ¬LongHoleTrace.near G z (q i)) ∧ LongHoleRoom.bad G q z c c := by
  have h := LongHoleCircuit.frame pc f
  let p := LongHoleCircuit.arc f
  obtain ⟨r,l⟩ : ∃ r, LongHoleRoom.bad G p r c c := by
    by_contra! no
    exact hl ⟨LongHoleRoom.roster c c p,fun r => Classical.byContradiction (no r)⟩
  have fr : r∈LongHoleRoom.safe G p (c-1) := by
    intro i hi hit
    apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨i,by omega⟩,LongHoleTrace.flip ?_⟩
    simpa only [LongHoleRoom.roster,LongHoleRoom.pos,if_pos (by omega : i < c)] using hit
  obtain ⟨y,j,_,sy,jc,k⟩ := LongHoleBeyond.gap pc (fun z => un z.1) h.path fr l
  have i := LongHoleRigid.interior hc pc hh un h t sy jc k
  obtain ⟨q,a,z,u,lz,ne,hit⟩ := LongHoleRigid.moveToGap pc f k i.2 sy
  have v := LongHoleRigid.fill hc pc hh un u t lz
  refine ⟨j,y,q,a,z,i.1,i.2,sy,k,hit,u,?_,v.link.symm,v.last,v.miss,lz⟩
  intro hz
  rcases (u.sites z).mp hz with eq|eq|⟨d,dc,eq⟩
  · exact v.link.symm.ne eq
  · exact ne eq
  rcases lt_or_eq_of_le dc with lt|e
  · exact v.miss d lt (.inl eq)
  exact v.last.ne (by rwa [← e])
