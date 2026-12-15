import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ExteriorTreeBudget
import AFTD.Kb.Tcs.Op3440DetourCummerbundSeventyFour
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support

/-!
# op3440_exterior_cycle_edge_budget

Topic: graphs   Node: e9436a2dbe4a

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Count cycle edges in a connected region outside a longest path by averaging cuts of a spanning forest.

In a finite k-connected simple graph with k at least two, let P be a longest path and C a longest cycle. Let X be a nonempty connected set of vertices outside P with every edge leaving X going to P. The number of edges of C having both ends in X, plus 2k, is at most the length of C.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} {G : SimpleGraph V} {a b x y z u v w : V} {X : Set V} {C : G.Walk w w}

def keep (G : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ X ∧ v ∈ X
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def tour (C : G.Walk w w) : SimpleGraph V where
  Adj := C.toSubgraph.Adj
  symm := C.toSubgraph.symm
  loopless := C.toSubgraph.loopless

lemma along {R : V → Prop} (p : G.Walk a b) (h : R a)
    (step : ∀ x y, G.Adj x y → R x → R y) : R b := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (step _ _ e h)

lemma same_region (p : G.Walk a b) (hp : ∀ v ∈ p.support, v ∈ X) :
    (keep G X).Reachable a b := by
  induction p with
  | nil => exact .rfl
  | cons e q ih =>
    rw [support_cons] at hp
    have h : (keep G X).Adj _ _ :=
      ⟨e,hp _ (List.mem_cons_self ..),hp _ (List.mem_cons_of_mem _ q.start_mem_support)⟩
    exact h.reachable.trans (ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)))

lemma tour_edges (C : G.Walk w w) : ∀ e ∈ C.edges, e ∈ (tour C).edgeSet := by
  rintro ⟨a,b⟩ h
  exact adj_toSubgraph_iff_mem_edges.mpr h

lemma tour_conn (hx : x ∈ C.support) (hy : y ∈ C.support) : (tour C).Reachable x y := by
  let q := C.transfer (tour C) (tour_edges C)
  have aux (z) (h : z ∈ C.support) : (tour C).Reachable w z := by
    obtain ⟨r,_,_⟩ := mem_support_iff_exists_append.mp (show z ∈ q.support by simpa [q] using h)
    exact ⟨r⟩
  exact (aux _ hx).symm.trans (aux _ hy)

lemma private_acyclic [Fintype V] (hc : C.IsCycle) (h : ∃ x ∈ C.support, x ∉ X) :
    (keep (tour C) X).IsAcyclic := by
  intro a D hD
  have incl (x) : D.toSubgraph.neighborSet x ⊆ C.toSubgraph.neighborSet x :=
    fun _ h => (D.toSubgraph.adj_sub h).1
  have mem (x) (hx : x ∈ D.support) : x ∈ C.support ∧ x ∈ X := by
    obtain ⟨z,_,_,hz⟩ := Set.ncard_eq_two.mp (hD.ncard_neighborSet_toSubgraph_eq_two hx)
    have h1 : D.toSubgraph.Adj x z := (show z ∈ D.toSubgraph.neighborSet x by rw [hz]; simp)
    exact ⟨mem_support_of_adj_toSubgraph (D.toSubgraph.adj_sub h1).1,
      (D.toSubgraph.adj_sub h1).2.1⟩
  have step (x y : V) (hxy : (tour C).Adj x y) (hx : x ∈ D.support) : y ∈ D.support := by
    have e := Set.eq_of_subset_of_ncard_le (incl x) (by
      rw [hc.ncard_neighborSet_toSubgraph_eq_two (mem _ hx).1,hD.ncard_neighborSet_toSubgraph_eq_two hx])
    have hy : y ∈ D.toSubgraph.neighborSet x := by rw [e]; exact hxy
    exact mem_support_of_adj_toSubgraph (D.toSubgraph.adj_symm hy)
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨Q⟩ := tour_conn (mem a D.start_mem_support).1 hz
  exact hz' (mem _ (along (R := fun z => z ∈ D.support) Q D.start_mem_support step)).2

lemma reach_side (hc : C.IsCycle) (hxy : (tour C).Adj x y)
    {T : SimpleGraph V} (ht : keep (tour C) X ≤ T)
    (hx : x ∈ X) (he : T.IsBridge s(x,y)) :
    ∃ a ∈ X, ∃ b ∉ X, (tour C).Adj a b ∧ (T.deleteEdges {s(x,y)}).Reachable x a := by
  let R := (tour C).deleteEdges {s(x,y)}
  let U := T.deleteEdges {s(x,y)}
  have havePath : R.Reachable x y := by
    by_contra h
    have hb : (tour C).IsBridge s(x,y) := isBridge_iff.mpr h
    have hD : (C.transfer (tour C) (tour_edges C)).IsCycle := hc.transfer _
    have ha := hb.notMem_edges_of_isCycle hD
    rw [edges_transfer] at ha
    exact ha (adj_toSubgraph_iff_mem_edges.mp hxy)
  by_contra! hn
  have step (a b : V) (hab : R.Adj a b) (ha : a ∈ X ∧ U.Reachable x a) :
      b ∈ X ∧ U.Reachable x b := by
    obtain ⟨h1,h2⟩ := deleteEdges_adj.mp hab
    have hb : b ∈ X := by by_contra hb; exact hn a ha.1 b hb h1 ha.2
    have h3 : U.Adj a b := deleteEdges_adj.mpr ⟨ht (show (keep (tour C) X).Adj a b from
      ⟨h1,ha.1,hb⟩),h2⟩
    exact ⟨hb,ha.2.trans h3.reachable⟩
  obtain ⟨q⟩ := havePath
  exact isBridge_iff.mp he (along (R := fun a => a ∈ X ∧ U.Reachable x a) q ⟨hx,.rfl⟩ step).2

lemma supply [Fintype V] (P : G.Walk u v) (hp : P.IsPath)
    {k : ℕ} (hG : simple_graph_is_k_connected G k) (hl : k ≤ P.length+1)
    (hX : X.Nonempty) (ho : ∀ a ∈ X, a ∉ P.support)
    (hb : ∀ a ∈ X, ∀ b, G.Adj a b → b ∉ X → b ∈ P.support)
    (Y : Finset V) (hy : ∀ x, x ∈ Y ↔ x ∈ P.support ∧ ∃ z ∈ X, G.Adj x z) :
    k ≤ Y.card := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := hX
  obtain ⟨y,hy0,hny⟩ : ∃ y ∈ P.support, y ∉ Y := by
    by_contra! hh
    have := card_le_card (show P.support.toFinset ⊆ Y from
      fun z hz => hh z (List.mem_toFinset.mp hz))
    rw [List.toFinset_card_of_nodup hp.support_nodup,length_support] at this
    omega
  obtain ⟨q,hq⟩ := within_cut hG h a (fun h' => ho _ ha ((hy _).mp h').1) y hny
  have endIn {a b} (W : G.Walk a b) (ha : a ∈ X) (hw : ∀ z ∈ W.support, z ∉ Y) : b ∈ X := by
    induction W with
    | nil => exact ha
    | cons e R ih =>
      have hn : ∀ z ∈ R.support, z ∉ Y := fun z hz => hw z (List.mem_cons_of_mem _ hz)
      apply ih _ hn
      by_contra hh
      exact hn _ R.start_mem_support ((hy _).mpr ⟨hb _ ha _ e hh,_,ha,e.symm⟩)
  exact ho _ (endIn q ha hq) hy0
end OP3440.Forest

open SimpleGraph Finset OP3440.Forest in
theorem op3440_exterior_cycle_edge_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ x y : V, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hC : ∀ x : V, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ C.length)
    (X : Set V) (hX : X.Nonempty) (ho : ∀ a ∈ X, a ∉ P.support)
    (hb : ∀ a ∈ X, ∀ b, G.Adj a b → b ∉ X → b ∈ P.support)
    (hw : ∀ a ∈ X, ∀ b ∈ X, ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∈ X) :
    (keep (tour C) X).edgeSet.ncard + 2 * k ≤ C.length := by
  classical
  have hi : ∃ x ∈ C.support, x ∉ X := by
    have h := op3440_detour_cummerbund_seventy_four G k hk hG P hp hP C hc hC
    obtain ⟨x,hx,hx'⟩ := Set.nonempty_of_ncard_ne_zero
      (show {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard ≠ 0 by omega)
    exact ⟨x,hx',fun he => ho _ he hx⟩
  let K := keep G X
  let H := keep (tour C) X
  have le : H ≤ K := fun _ _ h => ⟨C.toSubgraph.adj_sub h.1,h.2⟩
  obtain ⟨T,hT,hK,ht,hr⟩ := K.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le
    (private_acyclic hc hi)
  let Y := P.support.toFinset.filter fun x => ∃ z ∈ X, G.Adj x z
  have hy (x : V) : x ∈ Y ↔ x ∈ P.support ∧ ∃ z ∈ X, G.Adj x z := by simp [Y]
  have hh := op3440_longest_cycle_length_le_longest_path_length_add_one G P hP C hc
  have hh' := op3440_k_connected_longest_cycle_length_gt G k hk hG C hc hC
  have hyk := supply P hp hG (by omega) hX ho hb Y hy
  have pair (x : V) : ∃ a b, x ∈ Y →
      (∀ z, z = a ∨ z = b → G.Adj x z ∧ z ∈ X) ∧
      (∀ z ∈ X, (tour C).Adj x z → z = a ∨ z = b) := by
    by_cases h : x ∈ Y
    swap
    · exact ⟨x,x,fun e => (h e).elim⟩
    obtain ⟨z,hz,hxz⟩ := ((hy _).mp h).2
    by_cases hs : x ∈ C.support
    swap
    · exact ⟨z,z,fun _ => ⟨by rintro _ (rfl|rfl) <;> exact ⟨hxz,hz⟩,
        fun _ _ he => (hs (Walk.mem_support_of_adj_toSubgraph he)).elim⟩⟩
    obtain ⟨a,b,_,hab⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hs)
    have adj (v : V) : (tour C).Adj x v ↔ v = a ∨ v = b := by
      change v ∈ C.toSubgraph.neighborSet x ↔ _
      rw [hab]; simp
    let f (y : V) := if y ∈ X then y else z
    have good (y : V) (he : (tour C).Adj x y) : G.Adj x (f y) ∧ f y ∈ X := by
      unfold f
      split
      · exact ⟨C.toSubgraph.adj_sub he,by assumption⟩
      exact ⟨hxz,hz⟩
    refine ⟨f a,f b,fun _ => ⟨?_,?_⟩⟩
    · rintro v (rfl|rfl)
      · exact good _ ((adj _).mpr (.inl rfl))
      exact good _ ((adj _).mpr (.inr rfl))
    intro v hv he
    rcases (adj _).mp he with rfl|rfl <;> simp [f,hv]
  choose A B hAB using pair
  let E := H.edgeSet.toFinset
  have sides (e : Sym2 V) (he : e ∈ E) : ∃ a b, e = s(a,b) ∧ T.IsBridge e ∧
      (∀ z, z = a ∨ z = b → ∃ x ∈ Y, ∃ w, (w = A x ∨ w = B x) ∧ (T.deleteEdges {e}).Reachable z w) := by
    obtain ⟨a,b⟩ := e
    have he' : H.Adj a b := by
      change s(a,b) ∈ H.edgeSet
      exact Set.mem_toFinset.mp he
    have br : T.IsBridge s(a,b) := isAcyclic_iff_forall_isBridge.mp ht (hT he')
    have look (z w : V) (hz : H.Adj z w) (ee : s(z,w) = s(a,b)) :
        ∃ x ∈ Y, ∃ u, (u = A x ∨ u = B x) ∧ (T.deleteEdges {s(a,b)}).Reachable z u := by
      obtain ⟨d,hd,x,ho',hdx,hw'⟩ := reach_side hc hz.1 hT hz.2.1 (by rw [ee]; exact br)
      have h1 := C.toSubgraph.adj_sub hdx
      have hx := (hy x).mpr ⟨hb _ hd _ h1 ho',d,hd,h1.symm⟩
      rw [ee] at hw'
      exact ⟨x,hx,d,(hAB x hx).2 d hd hdx.symm,hw'⟩
    exact ⟨a,b,rfl,br,by rintro _ (rfl|rfl); exact look _ _ he' rfl; exact look _ _ he'.symm (Sym2.eq_swap)⟩
  have h1 := op3440_exterior_tree_budget P hp (hP u v) C.length hh hC
    Y (fun _ h => ((hy _).mp h).1) (hk.trans hyk) T
    (fun _ _ h => (hK h).1) (fun _ _ h => ho _ (hK h).2.1) A B
    (fun x h z he => ⟨((hAB x h).1 z he).1,ho _ ((hAB x h).1 z he).2⟩)
    (fun x hx y hy a b ha hb => by
      rw [hr]
      obtain ⟨q,hq⟩ := hw a ((hAB x hx).1 a ha).2 b ((hAB y hy).1 b hb).2
      exact same_region q hq) E sides
  have he : H.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card' _
  change H.edgeSet.ncard + 2*k ≤ C.length
  omega
