import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenGraphWalkCoordinateLowerBound
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.Potential

/-!
# supertoken_cycle_odd_boundary_meeting_counterexample

Topic: graphs   Node: 55eac57ace55

Provenance: helper lemma. Finite check of a proposed routing step for arXiv:2611.06275, Conjecture 4.5.

On the five-cycle at capacity two, in the stated maximal-block antipodal configuration no eighteen-move route visits a configuration where the first two labels meet.
-/

open SimpleGraph Finset Fin.CommRing
namespace In1404BoundaryBridge
abbrev C := SupertokenBarriers.C 5 9 2

def start : Fin 9→Fin 5 := ![0,4,1,2,2,3,0,3,4]
def goal : Fin 9→Fin 5 := ![2,1,3,4,4,0,3,1,2]
def endpoint : C := ⟨goal,by decide⟩
def distance (i : Fin 9) (v : Fin 5) := SupertokenBarriers.coord v (goal i)
def potential (u : C) := ∑ i, distance i (u.val i)

theorem at_end : ∀ i, distance i (endpoint.val i)=0 := by decide

theorem lip : ∀ i u v, (cycleGraph 5).Adj u v → distance i u ≤ distance i v+1 := by
  intro i u v adj
  rcases (SupertokenBarriers.step_cases (n:=5) (by decide) u v).mp adj with e|e
  · subst v
    have h : ∀ i u, distance i u ≤ distance i (u+1)+1 := by decide
    exact h i u
  · subst v
    have h : ∀ i u, distance i u ≤ distance i (u-1)+1 := by decide
    exact h i u

theorem initial_potential : potential ⟨start,by decide⟩=18 := by decide

theorem step_decrease {a b : C} (edge : (supertoken_graph (cycleGraph 5) 9 2).Adj a b)
    (p : (supertoken_graph (cycleGraph 5) 9 2).Walk b endpoint)
    (budget : potential a=p.length+1) :
    potential b=p.length ∧
      ∃ i : Fin 9, (cycleGraph 5).Adj (a.val i) (b.val i) ∧
        b.val=Function.update a.val i (b.val i) ∧
        (univ.filter fun j => a.val j=b.val i).card < 2 ∧
        distance i (b.val i)+1=distance i (a.val i) := by
  classical
  obtain ⟨i,adj,eq,free⟩ := SupertokenBarriers.unroll edge
  have low : potential b ≤ p.length := SupertokenBarriers.low distance endpoint at_end lip p
  have decompose (u : C) : potential u =
      (∑ j ∈ (univ : Finset (Fin 9)).erase i, distance j (u.val j)) + distance i (u.val i) := by
    exact (sum_erase_add _ (fun j => distance j (u.val j)) (mem_univ i)).symm
  have same : (∑ j ∈ (univ : Finset (Fin 9)).erase i, distance j (a.val j)) =
      ∑ j ∈ (univ : Finset (Fin 9)).erase i, distance j (b.val j) := by
    apply sum_congr rfl
    intro j hj
    have ne := ne_of_mem_erase hj
    rw [eq,Function.update_of_ne ne]
  have before := decompose a
  have after := decompose b
  have moveLip := lip i (a.val i) (b.val i) adj
  constructor
  · omega
  · refine ⟨i,adj,eq,free,?_⟩
    omega
end In1404BoundaryBridge


open In1404BoundaryBridge
namespace In1404BoundaryDirect
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def search : ℕ → (Fin 9→Fin 5) → Bool → Bool
  | 0, x, flag => decide (x=goal) && flag
  | n+1, x, flag => (List.finRange 9).any (fun i => [true,false].any (fun b =>
      let v := if b then x i+1 else x i-1
      let y := Function.update x i v
      decide ((univ.filter fun j => x j=v).card < 2) &&
      decide (distance i v+1=distance i (x i)) &&
      search n y (flag || decide (y 0=y 1))))

theorem no_search : search 18 start false=false := by decide +kernel

end In1404BoundaryDirect
open SimpleGraph Finset Fin.CommRing In1404BoundaryBridge
namespace In1404BoundaryDirect

private theorem prepend {u v : C} (edge : (supertoken_graph (cycleGraph 5) 9 2).Adj u v)
    (i : Fin 9) (adj : (cycleGraph 5).Adj (u.val i) (v.val i))
    (eq : v.val=Function.update u.val i (v.val i))
    (free : (univ.filter fun j => u.val j=v.val i).card < 2)
    (dec : distance i (v.val i)+1=distance i (u.val i))
    (n : ℕ) (flag : Bool)
    (tail : search n v.val (flag || decide (v.val 0=v.val 1))=true) :
    search (n+1) u.val flag=true := by
  simp only [search,List.any_eq_true]
  refine ⟨i,by simp,?_⟩
  rcases (SupertokenBarriers.step_cases (n:=5) (by decide) _ _).mp adj with h|h
  · refine ⟨true,by simp,?_⟩
    simp only [if_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [←h]
    exact ⟨⟨free,dec⟩,by rw [←eq]; exact tail⟩
  · refine ⟨false,by simp,?_⟩
    simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq]
    rw [←h]
    exact ⟨⟨free,dec⟩,by rw [←eq]; exact tail⟩

private theorem complete {u v : C} (p : (supertoken_graph (cycleGraph 5) 9 2).Walk u v)
    (hend : v=endpoint) (budget : potential u=p.length) : search p.length u.val true=true := by
  induction p with
  | nil =>
    subst_vars
    simp [search,endpoint]
  | @cons u v w edge tail ih =>
    let tail' := tail.copy rfl hend
    have budget' : potential u=tail'.length+1 := by simpa [tail'] using budget
    obtain ⟨pot,i,adj,eq,free,dec⟩ := step_decrease edge tail' budget'
    have htail := ih hend (by simpa [tail'] using pot)
    have done : search tail.length v.val (true || decide (v.val 0=v.val 1))=true := by simpa using htail
    simpa using prepend edge i adj eq free dec tail.length true done

private theorem prefix_route {u v : C}
    (p : (supertoken_graph (cycleGraph 5) 9 2).Walk u v)
    (q : (supertoken_graph (cycleGraph 5) 9 2).Walk v endpoint)
    (met : v.val 0=v.val 1) (flag : Bool)
    (flagged : u.val 0=u.val 1 → flag=true)
    (budget : potential u=p.length+q.length) :
    search (p.length+q.length) u.val flag=true := by
  induction p generalizing flag with
  | nil =>
    have hf : flag=true := flagged met
    subst flag
    simpa using complete q rfl (by simpa using budget)
  | @cons u v w edge tail ih =>
    let rest := tail.append q
    have bud : potential u=rest.length+1 := by
      simp only [rest,Walk.length_append,Walk.length_cons] at *
      omega
    obtain ⟨pot,i,adj,eq,free,dec⟩ := step_decrease edge rest bud
    let flag' := flag || decide (v.val 0=v.val 1)
    have flagged' : v.val 0=v.val 1 → flag'=true := by intro h; simp [flag',h]
    have next_budget : potential v=tail.length+q.length := by simpa only [rest,Walk.length_append] using pot
    have htail := ih q met flag' flagged' next_budget
    have step := prepend edge i adj eq free dec (tail.length+q.length) flag htail
    simpa [Walk.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step
end In1404BoundaryDirect

theorem supertoken_cycle_odd_boundary_meeting_counterexample :
    let x : {g : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,4,1,2,2,3,0,3,4], by decide⟩
    let y : {g : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![2,1,3,4,4,0,3,1,2], by decide⟩
    ∀ (z : {g : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => g i=v).card ≤ 2})
      (p : (supertoken_graph (cycleGraph 5) 9 2).Walk x z)
      (q : (supertoken_graph (cycleGraph 5) 9 2).Walk z y),
      z.val 0=z.val 1 → p.length+q.length ≠ 18 := by
  dsimp only
  intro z p q meet len
  have initflag : In1404BoundaryBridge.start 0=In1404BoundaryBridge.start 1 → false=true := by decide
  have budget : In1404BoundaryBridge.potential ⟨In1404BoundaryBridge.start,by decide⟩=p.length+q.length := by
    rw [In1404BoundaryBridge.initial_potential,len]
  have yes := In1404BoundaryDirect.prefix_route p q meet false initflag budget
  change In1404BoundaryDirect.search (p.length+q.length) In1404BoundaryBridge.start false=true at yes
  have yes' : In1404BoundaryDirect.search 18 In1404BoundaryBridge.start false=true := by
    simpa only [len] using yes
  rw [In1404BoundaryDirect.no_search] at yes'
  contradiction
