import AFTD.Prelude
import AFTD.Kb.Tcs.IsUnicyclic
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHitEqOfLaplacian
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# unicyclic_prescribed_merge_seven_vertex_counterexample

Topic: graphs   Node: 45312dd940b4

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

There is a five-vertex unicyclic core with marked vertices r,s where adding unit paths at both marks gives index 1078/3, and the two-edge path at s gives only 1060/3. This refutes the proposed arbitrary prescribed-root merger.
-/

open Finset
namespace UnicyclicMergeWitness

def adjacent (i j : Fin 5) : Prop :=
  (i=0 ∧ (j=1 ∨ j=2 ∨ j=4)) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3)

def core : SimpleGraph (Fin 5) where
  Adj i j := adjacent i j ∨ adjacent j i
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by unfold adjacent; decide⟩

local instance  aftdLocal_fce5a7ace3e3366d_0 : DecidableRel core.Adj := fun x y => by unfold core adjacent; infer_instance

theorem conn : core.Connected := by
  have hh : ∀ v, core.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (show core.Adj 0 1 by decide).reachable
    · exact (show core.Adj 0 2 by decide).reachable
    · exact (show core.Adj 0 2 by decide).reachable.trans (show core.Adj 2 3 by decide).reachable
    · exact (show core.Adj 0 4 by decide).reachable
  exact ⟨fun i j => (hh i).symm.trans (hh j)⟩

theorem uni : is_unicyclic core := by
  constructor
  · exact conn
  · have he : core.edgeFinset.card=5 := by decide
    have eqcard (I J : Fintype core.edgeSet) : (@SimpleGraph.edgeFinset _ core I).card = (@SimpleGraph.edgeFinset _ core J).card := by rw [Subsingleton.elim I J]
    exact (eqcard _ _).trans he

local instance decAttach {V : Type*} [DecidableEq V] (q : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) : DecidableRel (tree_attach_pendant_path q G r).Adj := by
  rintro (i|i) (j|j) <;> dsimp [tree_attach_pendant_path] <;> infer_instance

abbrev S := tree_attach_pendant_path 1 (tree_attach_pendant_path 1 core 3) (.inr 0)
abbrev J := tree_attach_pendant_path 2 core 0

def sidx : Fin 1 ⊕ (Fin 1 ⊕ Fin 5) → Fin 7
  | .inl _ => 6
  | .inr (.inl _) => 5
  | .inr (.inr i) => i.castLE (by omega)
def jidx : Fin 2 ⊕ Fin 5 → Fin 7
  | .inl i => ⟨5+i.val,by omega⟩
  | .inr i => i.castLE (by omega)

def sn : Fin 7 → Fin 7 → ℕ :=
  ![![0,18,14,47,39,86,39],![10,0,10,43,49,82,49],![14,18,0,33,53,72,53],
    ![23,27,9,0,62,39,62],![3,21,17,50,0,89,42],![26,30,12,3,65,0,65],![3,21,17,50,42,89,0]]
def jn : Fin 7 → Fin 7 → ℕ :=
  ![![0,20,18,57,39,33,72],![8,0,12,51,47,41,80],![10,16,0,39,49,43,82],
    ![13,19,3,0,52,46,85],![3,23,21,60,0,36,75],![9,29,27,66,48,0,39],![12,32,30,69,51,3,0]]
def matS (x y : Fin 1 ⊕ (Fin 1 ⊕ Fin 5)) : ℚ := (sn (sidx x) (sidx y) : ℚ)/3
def matJ (x y : Fin 2 ⊕ Fin 5) : ℚ := (jn (jidx x) (jidx y) : ℚ)/3

theorem index_of_solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (Q : V → V → ℚ)
    (hz : ∀ v,Q v v=0) (hl : ∀ x y, x≠y →
      (G.degree x:ℚ)*Q x y - ∑ w ∈ G.neighborFinset x, Q w y = (G.degree x:ℚ)) :
    simple_walk_hitting_time_index G = (∑ x, ∑ y,max (Q x y) (Q y x))/2 := by
  have he (x y) := simple_walk_mean_hit_eq_of_laplacian G y (Q · y) hc (hz y) (fun i => hl i y) x
  simp only [simple_walk_hitting_time_index,he]

set_option maxHeartbeats 2000000 in
theorem splitValue : simple_walk_hitting_time_index S = 1078/3 := by
  have hc := (tree_attach_pendant_path_geometry 1 core conn (3:Fin 5)).1
  rw [index_of_solution S (tree_attach_pendant_path_geometry 1 _ hc (.inr 0)).1 matS (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxHeartbeats 2000000 in
theorem joinValue : simple_walk_hitting_time_index J = 1060/3 := by
  rw [index_of_solution J (tree_attach_pendant_path_geometry 2 core conn 0).1 matJ (by decide +kernel) (by decide +kernel)]
  decide +kernel

end UnicyclicMergeWitness
open UnicyclicMergeWitness

theorem unicyclic_prescribed_merge_seven_vertex_counterexample : ∃ (H : SimpleGraph (Fin 5)) (r s : Fin 5), is_unicyclic H ∧
    simple_walk_hitting_time_index (tree_attach_pendant_path 1 (tree_attach_pendant_path 1 H r) (.inr s)) = 1078/3 ∧
    simple_walk_hitting_time_index (tree_attach_pendant_path 2 H s) = 1060/3 := by
  exact ⟨core,3,0,uni,splitValue,joinValue⟩
