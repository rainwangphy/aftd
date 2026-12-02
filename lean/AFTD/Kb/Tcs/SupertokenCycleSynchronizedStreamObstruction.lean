import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenGraphWalkCoordinateLowerBound
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# supertoken_cycle_synchronized_stream_obstruction

Topic: graphs   Node: 669459948817

Provenance: helper lemma. Structural step for the bounded-capacity odd-cycle diameter conjecture, arXiv:2611.06275, Conjecture 4.5 (OP-1169).

A capacity-three five-cycle with thirteen antipodal labels has a route of length 26. Neither choice of synchronized direction admits the two one-edge rounds with the natural movement budget for the other direction. The impossibility is expressed by intermediate capacities, directed edge conservation, and the blocked initial full site.
-/

open SimpleGraph Finset Fin.CommRing
namespace CycleRoundObstruction
private theorem chain {V : Type*} {G : SimpleGraph V} (L : ℕ) (f : Fin (L+1)→V)
    (hop : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    ∃ p : G.Walk (f 0) (f (Fin.last L)),p.length=L := by
  induction L with
  | zero => exact ⟨.nil,rfl⟩
  | succ L ih =>
    obtain ⟨p,hp⟩ := ih (fun i => f i.succ) (fun i => hop i.succ)
    exact ⟨.cons (hop 0) p,by change p.length+1=L+1; omega⟩
end CycleRoundObstruction
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem supertoken_cycle_synchronized_stream_obstruction :
    let x : {g : Fin 13→Fin 5 // ∀ v,(Finset.univ.filter fun i => g i=v).card ≤ 3} :=
      ⟨![0,1,1,1,2,2,2,3,3,3,4,4,4],by decide⟩
    let y : {g : Fin 13→Fin 5 // ∀ v,(Finset.univ.filter fun i => g i=v).card ≤ 3} :=
      ⟨![3,3,3,4,4,4,0,0,1,1,2,2,2],by decide⟩
    let P : Fin 5→ℕ := ![0,2,2,1,0]
    let Q : Fin 5→ℕ := ![1,1,1,2,3]
    (supertoken_graph (SimpleGraph.cycleGraph 5) 13 3).dist x y=26 ∧
    ∀ d : Bool,
      let A := if d then P else Q
      let B := if d then Q else P
      let back (v : Fin 5) := if d then v-1 else v+1
      let front (v : Fin 5) := if d then v+1 else v-1
      ¬∃ (u w F G H : Fin 5→ℕ),
        (∀ v,u v+B v ≤ 3 ∧ u v+B (front v) ≤ 3 ∧
             w v+B (front v) ≤ 3 ∧ w v+B (front (front v)) ≤ 3) ∧
        (∀ v,u v+F v=A v+F (back v) ∧ w v+G v=u v+G (back v) ∧
             A (back (back v))+H v=w v+H (back v)) ∧
        (∀ v,B v=3 → F v=0) ∧ (∑ v,F v)+(∑ v,G v)+(∑ v,H v)=2*∑ v,A v := by
  constructor
  · let sites : Fin 27→Fin 13→Fin 5 := ![
    ![0,1,1,1,2,2,2,3,3,3,4,4,4],
    ![0,1,1,0,2,2,2,3,3,3,4,4,4],
    ![0,1,1,0,2,2,1,3,3,3,4,4,4],
    ![0,1,1,0,2,2,0,3,3,3,4,4,4],
    ![0,1,1,0,2,2,0,3,2,3,4,4,4],
    ![0,1,1,0,3,2,0,3,2,3,4,4,4],
    ![0,2,1,0,3,2,0,3,2,3,4,4,4],
    ![0,2,1,0,3,2,0,3,1,3,4,4,4],
    ![0,2,1,0,3,2,0,3,1,2,4,4,4],
    ![0,2,1,0,3,2,0,3,1,1,4,4,4],
    ![0,2,2,0,3,2,0,3,1,1,4,4,4],
    ![0,2,2,0,3,2,0,3,1,1,3,4,4],
    ![0,2,2,0,3,2,0,4,1,1,3,4,4],
    ![0,2,2,0,3,3,0,4,1,1,3,4,4],
    ![0,2,2,0,3,3,0,4,1,1,2,4,4],
    ![0,2,2,0,3,3,0,4,1,1,2,3,4],
    ![4,2,2,0,3,3,0,4,1,1,2,3,4],
    ![4,2,2,0,3,3,0,0,1,1,2,3,4],
    ![4,2,2,0,4,3,0,0,1,1,2,3,4],
    ![4,2,2,0,4,3,0,0,1,1,2,3,3],
    ![4,2,2,0,4,4,0,0,1,1,2,3,3],
    ![4,3,2,0,4,4,0,0,1,1,2,3,3],
    ![4,3,2,0,4,4,0,0,1,1,2,2,3],
    ![4,3,3,0,4,4,0,0,1,1,2,2,3],
    ![4,3,3,0,4,4,0,0,1,1,2,2,2],
    ![3,3,3,0,4,4,0,0,1,1,2,2,2],
    ![3,3,3,4,4,4,0,0,1,1,2,2,2]]
    have cap : ∀ (j : Fin 27) (v : Fin 5),(univ.filter fun i => sites j i=v).card ≤ 3 := by decide
    let f (j : Fin 27) : {g : Fin 13→Fin 5 // ∀ v,(univ.filter fun i => g i=v).card ≤ 3} := ⟨sites j,cap j⟩
    have h : ∀ j : Fin 26, (supertoken_graph (cycleGraph 5) 13 3).Adj (f j.castSucc) (f j.succ) := by
      change ∀ j : Fin 26, ∃ i : Fin 13,
        (cycleGraph 5).Adj (sites j.castSucc i) (sites j.succ i) ∧
        ∀ l,l≠i → sites j.castSucc l=sites j.succ l
      decide
    obtain ⟨p,hp⟩ := CycleRoundObstruction.chain 26 f h
    have dis : ∀ i : Fin 13, (f (Fin.last 26)).val i=(f 0).val i+2 ∨ (f (Fin.last 26)).val i=(f 0).val i+2+1 := by
      change ∀ i : Fin 13, sites (Fin.last 26) i=sites 0 i+2 ∨ sites (Fin.last 26) i=sites 0 i+2+1
      decide
    have far (i : Fin 13) : (cycleGraph 5).dist ((f 0).val i) ((f (Fin.last 26)).val i)=2 :=
      ((odd_cycle_farthest_vertices_and_adjacency 2 (by decide) _ _).2.2).mpr (dis i)
    obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
    have low := supertoken_graph_walk_coordinate_lower_bound (cycleGraph 5) cycleGraph_connected q
    simp only [far,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
    have high := SimpleGraph.dist_le p
    change (supertoken_graph (cycleGraph 5) 13 3).dist (f 0) (f (Fin.last 26))=26
    omega
  · intro d
    cases d <;> dsimp only <;> rintro ⟨u,w,F,G,H,cap,flow,stop,len⟩
    · have c0 : u 0+0 ≤ 3 ∧ u 0+0 ≤ 3 ∧ w 0+0 ≤ 3 ∧ w 0+1 ≤ 3 := cap 0
      have f0 : u 0+F 0=1+F 1 ∧ w 0+G 0=u 0+G 1 ∧ 1+H 0=w 0+H 1 := flow 0
      have c1 : u 1+2 ≤ 3 ∧ u 1+0 ≤ 3 ∧ w 1+0 ≤ 3 ∧ w 1+0 ≤ 3 := cap 1
      have f1 : u 1+F 1=1+F 2 ∧ w 1+G 1=u 1+G 2 ∧ 2+H 1=w 1+H 2 := flow 1
      have c2 : u 2+2 ≤ 3 ∧ u 2+2 ≤ 3 ∧ w 2+2 ≤ 3 ∧ w 2+0 ≤ 3 := cap 2
      have f2 : u 2+F 2=1+F 3 ∧ w 2+G 2=u 2+G 3 ∧ 3+H 2=w 2+H 3 := flow 2
      have c3 : u 3+1 ≤ 3 ∧ u 3+2 ≤ 3 ∧ w 3+2 ≤ 3 ∧ w 3+2 ≤ 3 := cap 3
      have f3 : u 3+F 3=2+F 4 ∧ w 3+G 3=u 3+G 4 ∧ 1+H 3=w 3+H 4 := flow 3
      have c4 : u 4+0 ≤ 3 ∧ u 4+1 ≤ 3 ∧ w 4+1 ≤ 3 ∧ w 4+2 ≤ 3 := cap 4
      have f4 : u 4+F 4=3+F 0 ∧ w 4+G 4=u 4+G 0 ∧ 1+H 4=w 4+H 0 := flow 4
      have sum5 (f : Fin 5→ℕ) : (∑ i,f i)=f 0+f 1+f 2+f 3+f 4 := by
        simp [Fin.sum_univ_succ,add_assoc]
      simp only [sum5] at len
      have tot : (F 0+F 1+F 2+F 3+F 4)+(G 0+G 1+G 2+G 3+G 4)+(H 0+H 1+H 2+H 3+H 4)=16 := len
      omega
    · have c0 : u 0+1 ≤ 3 ∧ u 0+1 ≤ 3 ∧ w 0+1 ≤ 3 ∧ w 0+1 ≤ 3 := cap 0
      have f0 : u 0+F 0=0+F 4 ∧ w 0+G 0=u 0+G 4 ∧ 1+H 0=w 0+H 4 := flow 0
      have c1 : u 1+1 ≤ 3 ∧ u 1+1 ≤ 3 ∧ w 1+1 ≤ 3 ∧ w 1+2 ≤ 3 := cap 1
      have f1 : u 1+F 1=2+F 0 ∧ w 1+G 1=u 1+G 0 ∧ 0+H 1=w 1+H 0 := flow 1
      have c2 : u 2+1 ≤ 3 ∧ u 2+2 ≤ 3 ∧ w 2+2 ≤ 3 ∧ w 2+3 ≤ 3 := cap 2
      have f2 : u 2+F 2=2+F 1 ∧ w 2+G 2=u 2+G 1 ∧ 0+H 2=w 2+H 1 := flow 2
      have c3 : u 3+2 ≤ 3 ∧ u 3+3 ≤ 3 ∧ w 3+3 ≤ 3 ∧ w 3+1 ≤ 3 := cap 3
      have f3 : u 3+F 3=1+F 2 ∧ w 3+G 3=u 3+G 2 ∧ 2+H 3=w 3+H 2 := flow 3
      have c4 : u 4+3 ≤ 3 ∧ u 4+1 ≤ 3 ∧ w 4+1 ≤ 3 ∧ w 4+1 ≤ 3 := cap 4
      have f4 : u 4+F 4=0+F 3 ∧ w 4+G 4=u 4+G 3 ∧ 2+H 4=w 4+H 3 := flow 4
      have block : F 4=0 := stop 4 rfl
      omega
