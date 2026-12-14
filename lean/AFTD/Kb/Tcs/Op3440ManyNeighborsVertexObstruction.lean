import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ThreeSingletonGateVertexObstruction

/-!
# op3440_many_neighbors_vertex_obstruction

Topic: graphs   Node: e3ec1d475d08

Provenance: helper lemma. Auxiliary three-contact model in work on OP-3440, arXiv:2612.14683, Conjecture 1. Experiments 61516. The example tests a proposed estimate for an exterior component, leaving the original conjecture open.

For each nonempty set X count its outside neighbors plus the number of the three designated gates meeting X. There exists a simple graph on 0 through 6 with gates {0,2,4,5,6}, {1}, {3} where the count is always at least three. There is a simple path P from 0 to 6 of length six such that no pair of simple paths from an arbitrary vertex and from 1 to 3 covers every vertex of P.
-/

open SimpleGraph SimpleGraph.Walk Finset OP3440.GateCheck in
theorem op3440_many_neighbors_vertex_obstruction :
    ∃ G : SimpleGraph (Fin 7),
      (∀ X : Finset (Fin 7), X.Nonempty →
        ∃ D : Finset (Fin 7), (∀ v, v ∈ D ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
          3 ≤ D.card + (if (X ∩ {0,2,4,5,6}).Nonempty then 1 else 0) +
            (if 1 ∈ X then 1 else 0) + (if 3 ∈ X then 1 else 0)) ∧
      ∃ P : G.Walk 0 6, P.IsPath ∧ P.length = 6 ∧
        ¬ ∃ a : Fin 7, ∃ (R : G.Walk a 3) (S : G.Walk 1 3),
          R.IsPath ∧ S.IsPath ∧ ∀ x ∈ P.support, x ∈ R.support ∨ x ∈ S.support := by
  let N : Fin 7 → List (Fin 7) := ![[1,3],[0,2,5],[1,3],[0,2,4,5,6],[3,5],[1,3,4,6],[3,5]]
  let G := SimpleGraph.fromRel fun x y => y ∈ N x
  have ha : ∀ x y, G.Adj x y ↔ y ∈ N x := by unfold G N; decide
  have e0 : G.Adj 0 1 := by rw [ha]; unfold N; decide
  have e1 : G.Adj 1 2 := by rw [ha]; unfold N; decide
  have e2 : G.Adj 2 3 := by rw [ha]; unfold N; decide
  have e3 : G.Adj 3 4 := by rw [ha]; unfold N; decide
  have e4 : G.Adj 4 5 := by rw [ha]; unfold N; decide
  have e5 : G.Adj 5 6 := by rw [ha]; unfold N; decide
  let P := cons e0 (cons e1 (cons e2 (cons e3 (cons e4 e5.toWalk))))
  refine ⟨G,?_,P,?_,rfl,?_⟩
  · have hh : ∀ X : Finset (Fin 7), X.Nonempty →
        3 ≤ (univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v).card +
          (if (X ∩ {0,2,4,5,6}).Nonempty then 1 else 0) +
            (if 1 ∈ X then 1 else 0) + (if 3 ∈ X then 1 else 0) := by
      unfold G N
      decide +kernel
    intro X hX
    exact ⟨univ.filter (fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v),fun v => by simp,hh X hX⟩
  · rw [isPath_def]
    change ([0,1,2,3,4,5,6] : List (Fin 7)).Nodup
    decide
  rintro ⟨a,R,S,hr,hs,h⟩
  let f (L : List (Fin 7)) (i : Fin 7) := if i ∈ L then 1 else 0
  let b (L : List (Fin 7)) := f L 0 + f L 2 + f L 4 + f L 6
  let u (L : List (Fin 7)) := decide (b L ≤ 2)
  let v (L : List (Fin 7)) := decide (b L ≤ 1)
  have hc := fun x y => (ha x y).mp
  have all : ∀ a, accepts N 3 u 7 a [] = true := by unfold u b f N; decide +kernel
  have hR := apply_check hc u R hr (all a)
  have hS := apply_check hc v S hs (by unfold v b f N; decide +kernel)
  simp only [u,v,decide_eq_true_eq,b] at hR hS
  have hit (i : Fin 7) (hi : i ∈ P.support) : 1 ≤ f R.support.reverse i + f S.support.reverse i := by
    rcases h i hi with h1|h1 <;> simp [f,h1]
  have := hit 0 (by simp [P,Adj.toWalk])
  have := hit 2 (by simp [P,Adj.toWalk])
  have := hit 4 (by simp [P,Adj.toWalk])
  have := hit 6 (by simp [P,Adj.toWalk])
  omega
