import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedStockPersists
import AFTD.Kb.Tcs.LongHoleGateMissForcesCommonContacts
import AFTD.Kb.Tcs.LongHoleUnblockedShiftAlignment
import AFTD.Kb.Tcs.LongHoleUnblockedEndpointGuardsShift
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumMatchedVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedShiftedLineGuardsNeighborhood
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesChargedPrism
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies
import AFTD.Kb.Tcs.LongHoleUnblockedGateMissForcesPanOrPrism
import AFTD.Kb.Tcs.LongHoleUnblockedMinimumGate
import AFTD.Kb.Tcs.LongHoleUnblockedEveryGapCharged
import AFTD.Kb.Tcs.LongHoleUnblockedConsecutiveSubstitutions
import AFTD.Kb.Tcs.LongHoleUnblockedCrossingCapsTouch
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPans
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
# long_hole_full_region_uncovered_exit

Topic: graphs   Node: a9077e1cfe53

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 at cutoffs at least seven. Uses the path pursuit from OP-606 and the local descent in long_hole_cop_loss_forces_high_degree_in_same_component.

Fix a path p on c sites, c at least three, and an entrance a seeing only the first site. Inside a minimum full losing region S take any subset R containing a robber x losing on the line a,p(0),...,p(c−1) with one vacancy after a. Let n see a, p(1) and some member of R, and miss p(2) through p(c−1). There is a vertex outside R adjacent to R and clear of n and p(1) through p(c−1). This needs no cycle or stopped path restriction.
-/

namespace LongHoleStock
open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd
set_option maxHeartbeats 1800000

def exits {V : Type*} (G : SimpleGraph V) (p : ℕ → V) (c : ℕ) (R : Set V) : Set V :=
  {w | w∉R ∧ LongHoleStock.tail G p c w ∧ ∃ s∈R, G.Adj s w}

end LongHoleStock

open LongHolePlain LongHoleTrace LongHoleRoom LongHolePair LongHoleLocal LongHoleFork
  LongHoleBeyond LongHoleCircuit LongHoleRigid LongHoleEnd LongHoleStock
set_option maxHeartbeats 2300000

theorem long_hole_full_region_uncovered_exit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c j : ℕ} {p : ℕ → V}
    {R S : Set V} {x y a n : V}
    (pc : 3≤c) (bs : LongHoleFork.base G c S) (rs : R ⊆ S)
    (path : LongHolePair.Path G p (c-1)) (ga : LongHoleRoom.gate G p (c-1) a)
    (pj : 0<j) (hx : x∈R) (l : LongHoleRoom.bad G (LongHolePair.front a p) x c j)
    (hy : y∈R) (yn : G.Adj y n) (an : G.Adj a n)
    (n1 : G.Adj n (p 1)) (rest : ∀ i, 2 ≤ i → i ≤ c-1 → ¬LongHoleTrace.near G n (p i)) :
    ∃ t ∈ LongHoleStock.exits G p c R, ¬LongHoleTrace.near G t n := by
  by_contra! all
  let q := front n (fun i => p (i+1))
  let D := LongHoleRoom.roster c c q
  have zero : D ⟨0,by omega⟩ = n := by
    simp only [D,q,LongHoleRoom.roster,pos,if_pos (show 0<c by omega)]; rfl
  have site (i : ℕ) (lo : 1 ≤ i) : q i=p i := by
    obtain _|i := i
    · omega
    rfl
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j (front a p) i) (D i) := by
    by_cases s : i.val=0
    · have e : i = ⟨0,by omega⟩ := Fin.ext s
      rw [e,zero,LongHoleRoom.roster,pos,if_pos pj]
      exact .inr an
    change near G (front a p (pos j i.val)) (q (pos c i.val))
    rw [show pos c i.val=i.val from if_pos i.isLt,site i.val (by omega)]
    change near G (front a p (pos j i.val)) (front a p (i.val+1))
    exact LongHoleRoom.move (pushPath pc path ga).walk _ _
      (by unfold pos; split <;> omega) (by unfold pos; split <;> omega)
  obtain ⟨t,tx,k⟩ : ∃ t, near G t x ∧ ¬CopsCanWinFrom G c D t := by
    by_contra! win
    exact l (.step _ _ D (fun i => (mv i).imp_left Eq.symm)
      (fun r e => win r (e.imp_right SimpleGraph.Adj.symm)))
  have st : t∈safe G q (c-1) := by
    intro i hi hit
    have lt : i<c := by omega
    apply k
    refine Op606Rotation.covered_win ⟨⟨i,lt⟩,flip ?_⟩
    simpa only [D,LongHoleRoom.roster,pos,if_pos lt] using hit
  have keepRegion : HolePacking.sealed G (safe G q (c-1)) R := by
    intro s hs r sr e
    by_contra out
    apply sr 0 (by omega)
    apply all r
    refine ⟨out,?_,s,hs,e⟩
    intro i lo hi
    rw [← site i lo]
    exact sr i hi
  have tr : t∈R := tx.elim (fun eq => eq.symm ▸ hx) (fun e => keepRegion _ hx _ st e.symm)
  have hq : Path G q (c-1) := by
    refine ⟨frontLine n1 (fun i => path.walk (i+1)),?_,?_⟩
    · rintro (_|i) hi
      · exact n1
      exact path.edge (i+1) (by omega)
    rintro (_|i) (_|k) lo hi <;> try omega
    · exact rest (k+1) (by omega) hi
    exact path.far (i+1) (k+1) (by omega) (by omega)
  obtain ⟨U,tu,sub,cl,conn⟩ := HolePacking.region st G
  have room : Room G q U (c-1) := ⟨hq,sub,cl⟩
  have ur := LongHoleSquare.sealSubset keepRegion sub conn tu tr
  have us := ur.trans rs
  have loss : quiet G c (c-1) q t := by
    have eq : hold c (c-1) q = D := by
      funext i
      simp only [hold,D,LongHoleRoom.roster,pos,if_pos i.isLt,min_eq_left (by omega : i.val≤c-1)]
    unfold quiet
    rw [eq]
    exact k
  have eq := Set.eq_of_subset_of_ncard_le us
    (bs U (c-1) us ⟨by omega,q,t,room,tu,loss⟩).1
  have yu : y∈U := eq.symm ▸ rs hy
  exact sub yu 0 (by omega) (.inr yn)
