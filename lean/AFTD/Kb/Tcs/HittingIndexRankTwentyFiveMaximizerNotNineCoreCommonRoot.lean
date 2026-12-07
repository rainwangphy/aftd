import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkNineVertexDenseCoreShorterArmRelocationGain
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndexIso
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# hitting_index_rank_twenty_five_maximizer_not_nine_core_common_root

Topic: graphs   Node: b36a9fa26d36

Provenance: original. Related work: AFTD original question OP-3141, which predicts that for large n the maximizers of the hitting-time index among connected n-vertex graphs with n+24 edges are a 9-vertex 33-edge core with two pendant paths at one common core vertex. The question of the structure of maximizers is raised in arXiv:2611.34295, section 3; AFTD's simple_walk_rooted_splice_sharp_density_dichotomy compares two paths at one root with one joined path at that root, and does not move a path to another root.

There is a natural number N such that for every natural number n ≥ N and every simple graph G on Fin n with decidable adjacency the following holds. Suppose G is connected, G has exactly n+24 edges (G.edgeFinset.card = n+24), and simple_walk_hitting_time_index K ≤ simple_walk_hitting_time_index G for every connected simple graph K on Fin n with decidable adjacency and exactly n+24 edges. Then for every simple graph C on Fin 9 with decidable adjacency and exactly 33 edges, every vertex r of C and all natural numbers a ≥ 1 and b ≥ 1, there is no simple-graph isomorphism from G to tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r), that is, to C with a pendant path on b new vertices and a pendant path on a new vertices both attached at the same vertex r. So for all sufficiently large n, no maximizer of the hitting-time index among connected n-vertex graphs with n+24 edges is a 9-vertex 33-edge core with two pendant paths at one core vertex, which is the shape OP-3141 conjectures for every maximizer.
-/

namespace Rank25CommonRoot

theorem core_connected {C : Type*} {q : ℕ} {G : SimpleGraph C} {r : C}
    (hc : (tree_attach_pendant_path q G r).Connected) : G.Connected := by
  let π : Fin q ⊕ C → C := Sum.elim (fun _ => r) id
  have e {x y : Fin q ⊕ C} (h : (tree_attach_pendant_path q G r).Adj x y) :
      G.Reachable (π x) (π y) := by
    rcases x with i|u <;> rcases y with j|w
    · exact SimpleGraph.Reachable.refl _
    · change i.val=0 ∧ w=r at h
      simp [π,h.2]
    · change j.val=0 ∧ u=r at h
      simp [π,h.2]
    · exact (show G.Adj u w from h).reachable
  have walk {x y} (p : (tree_attach_pendant_path q G r).Walk x y) :
      G.Reachable (π x) (π y) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (e h).trans ih
  let _ : Nonempty C := ⟨r⟩
  exact ⟨fun u w => (hc (.inr u) (.inr w)).elim fun p => walk p⟩

theorem nc {U : Type*} (H : SimpleGraph U) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm

theorem ncIso {U W : Type*} (G : SimpleGraph U) (H : SimpleGraph W) (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- Exchange the order of two attachments at the same root. -/
def swapEquiv (a b : ℕ) (V : Type*) : Fin a ⊕ (Fin b ⊕ V) ≃ Fin b ⊕ (Fin a ⊕ V) where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl j) => .inl j
    | .inr (.inr v) => .inr (.inr v)
  invFun
    | .inl j => .inr (.inl j)
    | .inr (.inl i) => .inl i
    | .inr (.inr v) => .inr (.inr v)
  left_inv := by rintro (i|j|v) <;> rfl
  right_inv := by rintro (i|j|v) <;> rfl

def swapIso {V : Type*} (a b : ℕ) (C : SimpleGraph V) (r : V) :
    tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r) ≃g
      tree_attach_pendant_path b (tree_attach_pendant_path a C r) (Sum.inr r) where
  toEquiv := swapEquiv a b V
  map_rel_iff' := by
    rintro (i|j|v) (i'|j'|v') <;>
      simp [swapEquiv, tree_attach_pendant_path]

theorem key (N : ℕ)
    (hN : ∀ (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (r s : Fin 9) (a b : ℕ),
      C.edgeFinset.card = 33 → r ≠ s → 1 ≤ a → a ≤ b → N ≤ a + b →
      simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r)) <
        simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr s)))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (hmax : ∀ (K : SimpleGraph (Fin n)), K.Connected → K.edgeSet.ncard = n + 24 →
        simple_walk_hitting_time_index K ≤ simple_walk_hitting_time_index G)
    (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (r : Fin 9) (a b : ℕ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hNab : N ≤ a + b) (hC : C.edgeFinset.card = 33)
    (e : G ≃g tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r)) : False := by
  classical
  let B := tree_attach_pendant_path b C r
  let S := tree_attach_pendant_path a B (Sum.inr r)
  obtain ⟨s, hs⟩ := exists_ne r
  let T := tree_attach_pendant_path a B (Sum.inr s)
  have hS : S.Connected := e.connected_iff.mp hc
  have hB : B.Connected := core_connected hS
  have hT : T.Connected := (tree_attach_pendant_path_geometry a B hB (Sum.inr s)).1
  have hlt : simple_walk_hitting_time_index S < simple_walk_hitting_time_index T :=
    hN C r s a b hC (Ne.symm hs) ha hab hNab
  have hcard : Fintype.card (Fin a ⊕ (Fin b ⊕ Fin 9)) = n :=
    (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin n)
  have hn : n = a + (b + 9) := by
    rw [← hcard]; simp
  let f : (Fin a ⊕ (Fin b ⊕ Fin 9)) ≃ Fin n := (Fintype.equivFin _).trans (finCongr hcard)
  let K : SimpleGraph (Fin n) := T.map f.toEmbedding
  let g : T ≃g K := SimpleGraph.Iso.map f T
  have hK : K.Connected := g.connected_iff.mp hT
  have hBe : B.edgeFinset.card = C.edgeFinset.card + b :=
    tree_attach_pendant_path_edge_count_positive b C r (by omega)
  have hTe : T.edgeFinset.card = B.edgeFinset.card + a :=
    tree_attach_pendant_path_edge_count_positive a B (Sum.inr s) (by omega)
  have heK : K.edgeSet.ncard = n + 24 := by
    rw [← ncIso T K g, ← nc, hTe, hBe, hC, hn]; omega
  have h := hmax K hK heK
  rw [← simple_walk_hitting_time_index_iso T K g, simple_walk_hitting_time_index_iso G S e] at h
  exact absurd hlt (not_lt.mpr h)

end Rank25CommonRoot

theorem hitting_index_rank_twenty_five_maximizer_not_nine_core_common_root :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → G.edgeFinset.card = n + 24 →
      (∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj], K.Connected → K.edgeFinset.card = n + 24 →
        simple_walk_hitting_time_index K ≤ simple_walk_hitting_time_index G) →
      ∀ (C : SimpleGraph (Fin 9)) [DecidableRel C.Adj] (r : Fin 9) (a b : ℕ),
        1 ≤ a → 1 ≤ b → C.edgeFinset.card = 33 →
        ¬ Nonempty (G ≃g tree_attach_pendant_path a (tree_attach_pendant_path b C r) (Sum.inr r)) := by
  classical
  obtain ⟨N, hN⟩ := simple_walk_nine_vertex_dense_core_shorter_arm_relocation_gain
  refine ⟨N + 9, ?_⟩
  intro n hn G _ hc _ hmax C _ r a b ha hb hC ⟨e⟩
  have hmax' : ∀ (K : SimpleGraph (Fin n)), K.Connected → K.edgeSet.ncard = n + 24 →
      simple_walk_hitting_time_index K ≤ simple_walk_hitting_time_index G := by
    intro K hK hKe
    exact hmax K hK (by rw [Rank25CommonRoot.nc]; exact hKe)
  have hcard : Fintype.card (Fin a ⊕ (Fin b ⊕ Fin 9)) = n :=
    (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin n)
  have hnab : n = a + (b + 9) := by
    rw [← hcard]; simp
  rcases le_total a b with hab | hba
  · exact Rank25CommonRoot.key N hN G hc hmax' C r a b ha hab (by omega) hC e
  · exact Rank25CommonRoot.key N hN G hc hmax' C r b a hb hba (by omega) hC (e.trans (Rank25CommonRoot.swapIso a b C r))
