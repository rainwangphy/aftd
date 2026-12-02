import AFTD.Prelude
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenGraphWalkCoordinateLowerBound
import AFTD.Kb.Tcs.SupertokenCycleFixedDirectionCounterexample
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.G

/-!
# supertoken_cycle_rooted_two_deficient_layers_obstruction

Topic: graphs   Node: 3f2dcfd55cab

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

There are two configurations of eight labels on the five-cycle with at most two labels per site, such that every walk between them with capacity two off site zero and capacity three at zero has length strictly greater than sixteen.
-/

open SimpleGraph Finset Fin.CommRing TokenCycleBalanced
namespace RootedDeficit
abbrev region : Set (C 5 8 3) := {z | ∀v,pop univ z.val v ≤ 2+(if v=0 then 1 else 0)}
abbrev f : Fin 8 → Fin 5 := ![1,1,2,2,3,3,4,4]
abbrev g : Fin 8 → Fin 5 := ![3,3,4,4,1,1,2,2]
def start : region := ⟨⟨f,by decide⟩,by decide⟩
def finish : region := ⟨⟨g,by decide⟩,by decide⟩
theorem first :
    ∀ (i : Fin 8) (w : Fin 5),(w=f i+1 ∨ w=f i-1) →
      (∀v,pop univ (Function.update f i w) v ≤ 2+(if v=0 then 1 else 0)) →
      g i=w+2 ∨ g i=w+2+1 := by decide
end RootedDeficit

theorem supertoken_cycle_rooted_two_deficient_layers_obstruction :
    ∃ (x y : RootedDeficit.region),
      (∀ v,pop univ x.val.val v ≤ 2 ∧ pop univ y.val.val v ≤ 2) ∧
      ∀ p : ((supertoken_graph (cycleGraph 5) 8 3).induce RootedDeficit.region).Walk x y,16<p.length := by
  classical
  refine ⟨RootedDeficit.start,RootedDeficit.finish,by decide,?_⟩
  intro p
  obtain ⟨w,ad,tail,rfl⟩ := Walk.exists_eq_cons_of_ne (by
    intro h
    have eq := congrArg (fun z : RootedDeficit.region => z.val.val 0) h
    exact (by decide : RootedDeficit.f 0≠RootedDeficit.g 0) eq) p
  have adCopy := ad
  obtain ⟨i,edge,rest⟩ := adCopy
  change (cycleGraph 5).Adj (RootedDeficit.f i) (w.val.val i) at edge
  have update : w.val.val=Function.update RootedDeficit.f i (w.val.val i) := by
    funext j; by_cases eq : j=i
    · simp [eq]
    · rw [Function.update_of_ne eq]; exact (rest j eq).symm
  have a := RootedDeficit.first i (w.val.val i) ((SupertokenBarriers.step_cases (by decide) _ _).mp edge)
    (fun v => by rw [←update]; exact w.property v)
  have far (j : Fin 8) : (cycleGraph 5).dist (w.val.val j) (RootedDeficit.finish.val.val j)=2 := by
    apply (odd_cycle_farthest_vertices_and_adjacency 2 (by decide) _ _).2.2.mpr
    by_cases eq : j=i
    · subst j; exact a
    · have same : RootedDeficit.f j=w.val.val j := rest j eq
      rw [←same]
      exact (by decide : ∀ j : Fin 8,RootedDeficit.g j=RootedDeficit.f j+2 ∨ RootedDeficit.g j=RootedDeficit.f j+2+1) j
  let q := tail.map (SimpleGraph.Embedding.induce RootedDeficit.region).toHom
  have lb := supertoken_graph_walk_coordinate_lower_bound (cycleGraph 5) (cycleGraph_connected (n:=4)) q
  change (∑ j,(cycleGraph 5).dist (w.val.val j) (RootedDeficit.finish.val.val j)) ≤ q.length at lb
  simp only [far,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lb
  have length : q.length=tail.length := SimpleGraph.Walk.length_map _ _
  change 16<tail.length+1
  change 16 ≤ q.length at lb
  omega
