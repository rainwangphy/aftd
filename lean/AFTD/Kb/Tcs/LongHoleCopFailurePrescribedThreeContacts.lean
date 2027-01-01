import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedRealizesAllVacancies
import AFTD.Kb.Tcs.LongHoleCopFailureForcesFanOrAsteroidalCaps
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
# long_hole_cop_failure_prescribed_three_contacts

Topic: graphs   Node: c6c9c60f8f1a

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/pdf/2001.00477#page=3 for cutoffs at least seven. Builds on the fan and cap alternatives in long_hole_cop_failure_forces_fan_or_asteroidal_caps and the path shifts of OP-606. The ordered simultaneous move and iteration at the three prescribed vacancies are proved in long_hole_unblocked_realizes_all_vacancies.

Fix c at least three. If a finite connected simple graph with no induced cycle longer than c+3 defeats c cops, it contains an induced cycle of length c+3. Also, either the graph has the fan described below, or the following holds for every induced cycle f of that length. Choose any three sites T on f such that each has a cycle neighbor outside T. There is an induced cycle g of the same length agreeing with f at every site outside T. Either g also agrees with f at one or more sites of T and some vertex x satisfying the cap condition below has at most one neighbor on g, or some vertex outside g is adjacent to exactly the sites of T on g. The fan is an induced path numbered 0 through c+1 whose vertex 0 has degree at least c+2, with an outside vertex adjacent on the path exactly to 0 and j for every j from 2 through c+1. The cap condition on x requires degree at least c+2 and an induced cycle numbered 0 through c+2 with x outside, adjacent on it exactly to sites 0 and 1. Some neighbor of x sees 2, misses 1 and sees 0 or c+2. Some neighbor of x sees c+2, misses 0 and sees 1 or 2.
-/

theorem long_hole_cop_failure_prescribed_three_contacts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    Nonempty (SimpleGraph.cycleGraph (c+3) ↪g G) ∧
    (LongHoleShape.fan G c ∨
      ∀ (f : SimpleGraph.cycleGraph (c+3) ↪g G) (T : Finset (Fin (c+3))),
        T.card=3 →
        (∀ i∈T, ∃ j∉T, (SimpleGraph.cycleGraph (c+3)).Adj i j) →
        ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G, (∀ j∉T, g j=f j) ∧
          (((∃ i∈T, g i=f i) ∧
            ∃ x, LongHoleShape.double G c x ∧ ∀ i j, G.Adj x (g i) → G.Adj x (g j) → i=j) ∨
           ∃ r, r∉Set.range g ∧ ∀ i, G.Adj r (g i) ↔ i∈T)) := by
  classical
  obtain ⟨f,_,_⟩ := long_hole_two_consecutive_losses G hc c (by omega) hh hl
  refine ⟨⟨f⟩,?_⟩
  by_cases blk : LongHoleFork.stopped G c
  · exact .inl (LongHoleShape.getFan pc blk)
  right
  intro f T size sep
  have cnt : (Tᶜ).card=c := by
    rw [Finset.card_compl,size,Fintype.card_fin]
    omega
  let s := (Tᶜ).orderEmbOfFin cnt
  have eq (i : Fin (c+3)) : i∈Set.range s ↔ i∉T := by
    rw [show Set.range s = ↑(Tᶜ) from (Tᶜ).range_orderEmbOfFin cnt]
    exact Finset.mem_compl
  have fixed (g : SimpleGraph.cycleGraph (c+3) ↪g G)
      (e : ∀ j, g (s j) = f (s j)) : ∀ j∉T, g j=f j := by
    intro j hj
    obtain ⟨v,rfl⟩ := (eq j).mpr hj
    exact e v
  obtain ⟨r,l⟩ : ∃ r, ¬CopsCanWinFrom G c (fun i => f (s i)) r := by
    by_contra! w
    exact hl ⟨_,w⟩
  rcases long_hole_unblocked_realizes_all_vacancies G hc c pc hh blk f s s.injective r l with
    ⟨g,e,⟨i,hi,gi⟩,x,hx,miss⟩|⟨g,e,d⟩
  · exact ⟨g,fixed g e,.inl ⟨⟨i,not_not.mp (fun no => hi ((eq i).mpr no)),gi⟩,
      x,LongHoleShape.getDouble pc hh hx,miss⟩⟩
  have sees (i) : LongHoleTrace.near G r (g i) ↔ i∈T := by
    rw [d,eq,not_not]
  have out : r∉Set.range g := by
    rintro ⟨i,gi⟩
    obtain ⟨j,hj,ij⟩ := sep i ((sees i).mp (.inl gi.symm))
    exact hj ((sees j).mp (.inr (gi ▸ g.map_rel_iff.mpr ij)))
  refine ⟨g,fixed g e,.inr ⟨r,out,?_⟩⟩
  intro i
  exact ⟨fun ri => (sees i).mp (.inr ri),fun hi =>
    ((sees i).mpr hi).resolve_left (fun h => out ⟨i,h.symm⟩)⟩
