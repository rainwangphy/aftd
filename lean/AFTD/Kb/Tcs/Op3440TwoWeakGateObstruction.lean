import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ThreeSingletonGateVertexObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3440_two_weak_gate_obstruction

Topic: graphs   Node: cb3341772254

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of disjoint runs and tests of the gate length conditions.

There exists a simple graph G on the labels 0 through 10 with these properties. Each nonempty vertex set X has at least three neighbors outside X when, in addition to its exterior graph neighbors, we count one extra neighbor for each of the sets {1,7}, {3,9}, {5} meeting X. There is a simple path of length ten from 0 to 10. Every simple path to 5 starting at any of 1, 3, 7, 9 has length at most four. Thus two alternative gates can both yield fewer than half the vertices on returns to a third gate under this three-neighbor condition.
-/

set_option maxHeartbeats 3000000

open SimpleGraph SimpleGraph.Walk Finset in
theorem op3440_two_weak_gate_obstruction :
    ∃ G : SimpleGraph (Fin 11),
      (∀ X : Finset (Fin 11), X.Nonempty →
        ∃ D : Finset (Fin 11), (∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
          3 ≤ D.card + (if (X ∩ {1,7}).Nonempty then 1 else 0) +
            (if (X ∩ {3,9}).Nonempty then 1 else 0) + (if 5 ∈ X then 1 else 0)) ∧
      ∃ P : G.Walk 0 10, P.IsPath ∧ P.length = 10 ∧
        ∀ a ∈ ({1,3,7,9} : Finset (Fin 11)), ∀ R : G.Walk a 5, R.IsPath → R.length ≤ 4 := by
  let N : Fin 11 → List (Fin 11) := ![[1,3,5],[0,2,3,4,5],[1,3,5],[0,1,2,4,5],
    [1,3,5],[0,1,2,3,4,6,7,8,9,10],[5,7,9],[5,6,8,9,10],[5,7,9],[5,6,7,8,10],[5,7,9]]
  let G := SimpleGraph.fromRel fun x y => y ∈ N x
  have ha : ∀ x y, G.Adj x y ↔ y ∈ N x := by unfold G N; decide
  have step (x : Fin 11) : ∃ i ∈ ({1,7} : Finset (Fin 11)), ∃ j ∈ ({3,9} : Finset (Fin 11)),
      (x = i ∨ G.Adj x i) ∧ (x = j ∨ G.Adj x j) ∧ (x = 5 ∨ G.Adj x 5) := by
    have left : ∀ x : Fin 11, x.val ≤ 5 → (x = 1 ∨ G.Adj x 1) ∧ (x = 3 ∨ G.Adj x 3) ∧
        (x = 5 ∨ G.Adj x 5) := by unfold G N; decide
    have right : ∀ x : Fin 11, ¬ x.val ≤ 5 → (x = 7 ∨ G.Adj x 7) ∧ (x = 9 ∨ G.Adj x 9) ∧
        (x = 5 ∨ G.Adj x 5) := by unfold G N; decide
    by_cases h : x.val ≤ 5
    · exact ⟨1,by decide,3,by decide,left _ h⟩
    · exact ⟨7,by decide,9,by decide,right _ h⟩
  have cut (X : Finset (Fin 11)) (hX : X.Nonempty) :
      ∃ D : Finset (Fin 11), (∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
        3 ≤ D.card + (if (X ∩ {1,7}).Nonempty then 1 else 0) +
          (if (X ∩ {3,9}).Nonempty then 1 else 0) + (if 5 ∈ X then 1 else 0) := by
    let D := univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v
    have hd : ∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v := fun _ => by simp [D]
    refine ⟨D,hd,?_⟩
    obtain ⟨x,hx⟩ := hX
    obtain ⟨i,hi,j,hj,ai,aj,az⟩ := step x
    have cover (y : Fin 11) (h : x=y ∨ G.Adj x y) (he : y ∉ X) : y ∈ D :=
      (hd _).mpr ⟨he,x,hx,h.resolve_left (by rintro rfl; contradiction)⟩
    have ie : i ∈ X → (X ∩ {1,7}).Nonempty := fun h => ⟨i,mem_inter.mpr ⟨h,hi⟩⟩
    have je : j ∈ X → (X ∩ {3,9}).Nonempty := fun h => ⟨j,mem_inter.mpr ⟨h,hj⟩⟩
    have neq : i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 := by
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
    let T : Finset (Fin 11) := {i,j,5}
    have hc : T.card = 3 := by simp [T,neq.1,neq.2.1,neq.2.2]
    have ht : T \ X ⊆ D := by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
      apply cover y _ h2
      simp only [T,mem_insert,mem_singleton] at h1
      rcases h1 with rfl|rfl|rfl <;> assumption
    have sum := (card_le_card ht)
    have hx' := card_sdiff_add_card_inter T X
    have eq : (T ∩ X).card = (if i ∈ X then 1 else 0) + (if j ∈ X then 1 else 0) +
        (if 5 ∈ X then 1 else 0) := by
      trans ∑ y ∈ T, if y ∈ X then 1 else 0
      · simp [filter_mem_eq_inter]
      · unfold T
        rw [sum_insert (by simp [neq.1,neq.2.1]),sum_insert (by simp [neq.2.2]),sum_singleton,add_assoc]
    rw [eq] at hx'
    grind
  have e0 : G.Adj 0 1 := by rw [ha]; unfold N; decide
  have e1 : G.Adj 1 2 := by rw [ha]; unfold N; decide
  have e2 : G.Adj 2 3 := by rw [ha]; unfold N; decide
  have e3 : G.Adj 3 4 := by rw [ha]; unfold N; decide
  have e4 : G.Adj 4 5 := by rw [ha]; unfold N; decide
  have e5 : G.Adj 5 6 := by rw [ha]; unfold N; decide
  have e6 : G.Adj 6 7 := by rw [ha]; unfold N; decide
  have e7 : G.Adj 7 8 := by rw [ha]; unfold N; decide
  have e8 : G.Adj 8 9 := by rw [ha]; unfold N; decide
  have e9 : G.Adj 9 10 := by rw [ha]; unfold N; decide
  let P := cons e0 (cons e1 (cons e2 (cons e3 (cons e4 (cons e5 (cons e6 (cons e7 (cons e8 e9.toWalk))))))))
  refine ⟨G,cut,P,?_,rfl,?_⟩
  · rw [isPath_def]
    change ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)).Nodup
    decide
  intro a ha' R hR
  have chk : OP3440.GateCheck.accepts N 5 (fun L => decide (L.length ≤ 5)) 11 a [] = true := by
    simp only [mem_insert,mem_singleton] at ha'
    rcases ha' with rfl|rfl|rfl|rfl <;> unfold N <;> decide +kernel
  have h := OP3440.GateCheck.apply_check (fun x y => (ha x y).mp) _ R hR chk
  simp only [decide_eq_true_eq,List.length_reverse,length_support] at h
  omega
