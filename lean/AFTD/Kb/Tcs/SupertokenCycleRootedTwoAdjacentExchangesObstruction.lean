import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphOneVacancyTwoLayerReduction
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenCycleSparseDirectionExcessWalk
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.G

/-!
# supertoken_cycle_rooted_two_adjacent_exchanges_obstruction

Topic: graphs   Node: f87a4e8aa949

Provenance: helper lemma. Counterexample to a multiple-exchange strengthening of the rooted pair-step route for arXiv:2611.06275, Conjecture 4.5; experiments 48655–48657.

For the two explicit uniform labelled configurations on the five-cycle defined in the helpers, every walk with capacity two away from site zero and capacity three at zero has length strictly greater than ten. The target is obtained by applying disjoint exchanges at edges 0–1 and 2–3 in the first layer followed by a negative unit rotation, while the second layer rotates positively.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SupertokenTwoExchange
abbrev region := SupertokenRooted.region 10 (0 : Fin 5)
abbrev f : Fin 10 → Fin 5 := ![0,1,2,3,4,0,1,2,3,4]
abbrev g : Fin 10 → Fin 5 := ![0,4,2,1,3,1,2,3,4,0]
def start : region := ⟨⟨f,by decide⟩,by change ∀ v, TokenCycleBalanced.pop univ f v ≤ 2+(if v=0 then 1 else 0); decide⟩
def finish : region := ⟨⟨g,by decide⟩,by change ∀ v, TokenCycleBalanced.pop univ g v ≤ 2+(if v=0 then 1 else 0); decide⟩

def search : ℕ → (Fin 10 → Fin 5) → Bool
  | 0, x => decide (x=g)
  | b+1, x =>
      decide ((∑ j, SupertokenBarriers.coord (x j) (g j)) ≤ b+1) &&
      (decide (x=g) || (List.finRange 10).any (fun i =>
        [x i+1,x i-1].any (fun w =>
          decide (SupertokenBarriers.load x w < 2+(if w=0 then 1 else 0)) &&
          search b (Function.update x i w))))

theorem unit : ∀ i : Fin 10, ∀ u : Fin 5,
    SupertokenBarriers.coord u (g i) ≤ SupertokenBarriers.coord (u+1) (g i)+1 ∧
    SupertokenBarriers.coord u (g i) ≤ SupertokenBarriers.coord (u-1) (g i)+1 := by decide

theorem search_walk (B : ℕ) (x : region)
    (p : ((supertoken_graph (cycleGraph 5) 10 3).induce region).Walk x finish)
    (h : p.length ≤ B) : search B x.val.val=true := by
  induction B generalizing x with
  | zero =>
    cases p with
    | nil => simp [search,finish]
    | cons _ _ => simp at h
  | succ B ih =>
    let q := p.map (SimpleGraph.Embedding.induce region).toHom
    have lb : (∑ j, SupertokenBarriers.coord (x.val.val j) (g j)) ≤ B+1 := by
      have hr := SupertokenBarriers.low (fun i u => SupertokenBarriers.coord u (g i)) finish.val
        (fun i => by simp [finish,SupertokenBarriers.coord]) (by
          intro i u v ha
          rcases (SupertokenBarriers.step_cases (by decide) _ _).mp ha with rfl|rfl
          · exact (unit i u).1
          · exact (unit i u).2) q
      have hlen : q.length=p.length := SimpleGraph.Walk.length_map _ _
      exact hr.trans (hlen.le.trans h)
    simp only [search,decide_eq_true lb,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    cases p with
    | nil => exact Or.inl rfl
    | @cons z t q a w =>
      obtain ⟨i,adj,eq,_⟩ := SupertokenBarriers.unroll a
      change (cycleGraph 5).Adj (x.val.val i) (t.val.val i) at adj
      change t.val.val = Function.update x.val.val i (t.val.val i) at eq
      have free : SupertokenBarriers.load x.val.val (t.val.val i) <
          2+(if t.val.val i=0 then 1 else 0) := by
        have count := SparseCycleSchedule.upd x.val.val i (t.val.val i) (t.val.val i)
        rw [←eq,if_neg adj.ne,if_pos rfl] at count
        have cap := t.property (t.val.val i)
        change SupertokenBarriers.load t.val.val (t.val.val i) ≤ _ at cap
        simp only [Nat.add_zero] at count
        change SupertokenBarriers.load t.val.val (t.val.val i) = SupertokenBarriers.load x.val.val (t.val.val i) + 1 at count
        omega
      apply Or.inr
      rw [List.any_eq_true]
      refine ⟨i,by simp,?_⟩
      rw [List.any_eq_true]
      refine ⟨t.val.val i,?_,?_⟩
      · simpa using (SupertokenBarriers.step_cases (by decide) _ _).mp adj
      · simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨free,by rw [←eq]; exact ih t w (by simpa using h)⟩
end SupertokenTwoExchange

theorem supertoken_cycle_rooted_two_adjacent_exchanges_obstruction :
    ∀ p : ((supertoken_graph (cycleGraph 5) 10 3).induce SupertokenTwoExchange.region).Walk
      SupertokenTwoExchange.start SupertokenTwoExchange.finish, 10 < p.length := by
  intro p
  by_contra! h
  have yes := SupertokenTwoExchange.search_walk 10 SupertokenTwoExchange.start p h
  have no : SupertokenTwoExchange.search 10 SupertokenTwoExchange.f=false := by decide
  simp [SupertokenTwoExchange.start,no] at yes
