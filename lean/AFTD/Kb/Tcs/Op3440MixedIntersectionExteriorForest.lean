import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440LongExteriorWitness
import AFTD.Kb.Tcs.Op3440ExteriorReturnCuts
import AFTD.Kb.Tcs.Op3440VariableFanCircumference
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_intersection_exterior_forest

Topic: graphs   Node: 3f368f549ab0

Provenance: original. Related work: For OP-3440, arXiv:2612.14683, Conjecture 1. Extend the exterior fan argument of op3440_external_path_circumference by charging both ends of a position interval. Compare arXiv:2611.07145, Lemma 7. Theorem 1 of arXiv:2612.14683 proves the mixed conjecture through seven. The previous op3440_mixed_intersection_exterior_cycles requires k≥3010 even for d=0 and concerns cycles on the path outside C. Here the entire exterior is a forest.

In a finite simple k-connected graph with k≥3 let P be a longest simple path and C a longest simple cycle, both maximized over all choices of ends or basepoint. If the subgraph induced by the vertices outside C is acyclic, then P and C have at least k common vertices.
-/

namespace OP3440.Fans.Strong.Paired.Sweep
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {k n m i : ℕ} {D : Finset V}

lemma same_path {S : Set V} (ht : (G.induce S).IsAcyclic) {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hp' : ∀ w ∈ p.support, w ∈ S)
    (hq' : ∀ w ∈ q.support, w ∈ S) : p = q := by
  have hp'' : (p.induce S hp').IsPath := IsPath.of_map (f := (Embedding.induce S).toHom)
    (by rwa [map_induce])
  have hq'' : (q.induce S hq').IsPath := IsPath.of_map (f := (Embedding.induce S).toHom)
    (by rwa [map_induce])
  have h : p.induce S hp' = q.induce S hq' :=
    congrArg Subtype.val ((ht.subsingleton_path _ _).elim ⟨_,hp''⟩ ⟨_,hq''⟩)
  have he := congrArg (fun t => Walk.map (Embedding.induce S).toHom t) h
  simp only [map_induce] at he
  exact he

lemma near_cut (P : G.Walk a b) (u : V) :
    ∃ D : Finset V, D.card ≤ (if u = a then 1 else 2) ∧
      ∀ v ∈ P.support, Rect.dist P u v = 1 → v ∈ D := by
  by_cases hu : u = a
  · subst u
    refine ⟨{P.getVert 1},by simp,?_⟩
    intro v hv hd
    unfold Rect.dist at hd
    rw [pos_first] at hd
    rw [mem_singleton,← show pos P v = 1 by omega]
    exact (P.getVert_support_idxOf hv).symm
  refine ⟨{P.getVert (pos P u-1),P.getVert (pos P u+1)},?_,?_⟩
  · rw [if_neg hu]
    exact (card_insert_le ..).trans (by simp)
  intro v hv hd
  have he := P.getVert_support_idxOf hv
  change P.getVert (pos P v) = v at he
  unfold Rect.dist at hd
  simp only [mem_insert,mem_singleton]
  by_cases h : pos P u < pos P v
  · right
    rwa [show pos P u+1 = pos P v by omega,eq_comm]
  left
  rwa [show pos P u-1 = pos P v by omega,eq_comm]

lemma forest_cut (ht : (G.induce {x | x ∉ C.support}).IsAcyclic)
    (hp : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ C.support) (hu : u ∈ P.support) :
    ∃ D : Finset V, D.card ≤ (if u = a then 1 else 2) ∧ Shield P C u D := by
  obtain ⟨D,hD,hadj⟩ := near_cut P u
  refine ⟨D,hD,?_⟩
  intro v hv hvu q hq hq'
  obtain ⟨r,hr,hs',-⟩ := part_dist hp hu hv
  have heq := same_path ht hq hr hq' (fun _ h => hs _ (hs' h))
  obtain ⟨z,e,t,rfl⟩ := exists_eq_cons_of_ne hvu.symm q
  have hz : z ∈ (cons e t).support := List.mem_cons_of_mem _ t.start_mem_support
  have hz' := hs' (heq ▸ hz)
  obtain ⟨s,hs'',hs''',hl⟩ := part_dist hp hu hz'
  have he := same_path ht e.isPath_toWalk hs''
    (by intro w hw; simp only [Adj.toWalk,support_cons,support_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hw; rcases hw with rfl|rfl; exact hs _ hu; exact hs _ hz')
    (fun _ h => hs _ (hs''' h))
  rw [← he] at hl
  exact ⟨z,hz,e.ne.symm,hadj _ hz' (by simpa [Adj.toWalk] using hl.symm)⟩

end OP3440.Fans.Strong.Paired.Sweep

open OP3440.Fans.Strong.Paired.Sweep in
theorem op3440_mixed_intersection_exterior_forest {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (ht : (G.induce {x | x ∉ C.support}).IsAcyclic) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! hlt
  obtain ⟨a,b,Q,hq,_,hs,_,hc⟩ :=
    op3440_long_exterior_witness G k (by omega) hG P hP hPmax C hC hCmax hlt
  exact hc.not_gt (op3440_exterior_return_cuts G k hk hG C hC hCmax Q hq hs
    (fun u => if u = a then 1 else 2) (by simp) (by intro u hu; split <;> omega)
    (.inl (by intro u hu; split <;> omega)) (fun _ hu => forest_cut ht hq hs hu))
