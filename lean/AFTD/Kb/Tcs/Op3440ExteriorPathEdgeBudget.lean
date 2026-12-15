import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoTailsTreeBudget
import AFTD.Kb.Tcs.Op3440SuccessiveTailAttachments
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.Tcs.Op3440DetourCummerbundSeventyFour
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Bit

/-!
# op3440_exterior_path_edge_budget

Topic: graphs   Node: c96079487943

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Track edges of the longest path in a tree outside a longest cycle and use the parity of crossings at the two free ends.

In a finite k-connected simple graph with k at least two, let P be a longest path and C a longest cycle. Let X be a connected set outside C containing both endpoints of P, with every edge leaving X going to C. The number of edges of P internal to X, plus 2k, is at most the length of P.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {u v : V}
  {P : G.Walk u v} {X : Set V}

lemma ports_small (h : P.IsPath) (hn : ¬P.Nil) (x : V) :
    (P.toSubgraph.neighborSet x ∩ X).ncard ≤ 2 := by
  classical
  by_cases hx : x ∈ P.support
  · exact (Set.ncard_le_ncard Set.inter_subset_left).trans (low_degree h hn x hx)
  have he : P.toSubgraph.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem
    (fun _ h => hx (mem_support_of_adj_toSubgraph h))
  simp [he]

omit [Fintype V] in
lemma choose_second (N : Finset V) (hN : N.card ≤ 2) (a : V) (ha : N.Nonempty → a ∈ N) :
    ∃ b, (b = a ∨ b ∈ N) ∧ (a ≠ b → N.card = 2) ∧
      ∀ L : V → Bool, ∀ r, mass N.card (L a) (L b) r = ∑ z ∈ N, bit (L z) r := by
  by_cases hn : N.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨a,.inl rfl,by simp,by simp [mass]⟩
  have ha' := ha hn
  by_cases hs : N ⊆ {a}
  · have he : N = {a} := Subset.antisymm hs (singleton_subset_iff.mpr ha')
    exact ⟨a,.inl rfl,by simp,by simp [he,mass]⟩
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hs
  have hn' : a ≠ b := fun h => hb' (mem_singleton.mpr h.symm)
  have he : N = {a,b} := (eq_of_subset_of_card_le
    (insert_subset ha' (singleton_subset_iff.mpr hb)) (by simpa [hn'] using hN)).symm
  exact ⟨b,.inr hb,by simp [he,hn'],by simp [he,hn',mass]⟩

lemma colorings (ht : T.IsAcyclic) (E : Finset (Sym2 V)) (he : ∀ e ∈ E, e ∈ T.edgeSet) :
    ∃ L : Sym2 V → V → Bool,
      (∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b) ∧
      (∀ e ∈ E, (∑ i ∈ E, toll (L e) i) = 1) := by
  classical
  have aux (e) : ∃ l : V → Bool, e ∈ E →
      (∀ a b, (T.deleteEdges {e}).Reachable a b → l a = l b) ∧ (∑ i ∈ E, toll l i) = 1 := by
    by_cases hh : e ∈ E
    swap
    · exact ⟨fun _ => false,fun h => (hh h).elim⟩
    obtain ⟨a,b⟩ := e
    let D := T.deleteEdges {s(a,b)}
    let l (z : V) := decide (D.Reachable a z)
    have heq (x y) (hxy : D.Reachable x y) : l x = l y := by
      have hh : D.Reachable a x ↔ D.Reachable a y :=
        ⟨fun h => h.trans hxy,fun h => h.trans hxy.symm⟩
      simp only [l,hh]
    refine ⟨l,fun _ => ⟨heq,?_⟩⟩
    rw [sum_eq_single_of_mem s(a,b) hh]
    · have hn : ¬D.Reachable a b := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp ht (he _ hh))
      change bit (l a) (l b) = 1
      simp [bit,l,hn]
    rintro ⟨x,y⟩ hxy hne
    have hD : D.Adj x y := deleteEdges_adj.mpr ⟨he _ hxy,hne⟩
    change bit (l x) (l y) = 0
    simp [bit,heq _ _ hD.reachable]
  choose L hL using aux
  exact ⟨L,fun e he => (hL e he).1,fun e he => (hL e he).2⟩
end OP3440.Forest

open SimpleGraph SimpleGraph.Walk Finset OP3440 OP3440.Forest in
theorem op3440_exterior_path_edge_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (h : P.IsPath)
    (hp : ∀ x y : V, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hm : ∀ x : V, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ C.length)
    (X : Set V) (hu : u ∈ X) (hv : v ∈ X) (ho : ∀ a ∈ X, a ∉ C.support)
    (hb : ∀ a ∈ X, ∀ b, G.Adj a b → b ∉ X → b ∈ C.support)
    (hw : ∀ a ∈ X, ∀ b ∈ X, ∃ q : G.Walk a b, ∀ z ∈ q.support, z ∈ X) :
    (keep (traceGraph P) X).edgeSet.ncard + 2 * k ≤ P.length := by
  classical
  have hx : ∃ z ∈ P.support, z ∉ X := by
    have hh := op3440_detour_cummerbund_seventy_four G k hk hG P h hp C hc hm
    obtain ⟨z,hz,hz'⟩ := Set.nonempty_of_ncard_ne_zero
      (show {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard ≠ 0 by omega)
    exact ⟨z,hz,fun he => ho _ he hz'⟩
  have hn : ¬P.Nil := by
    intro hn
    obtain ⟨z,hz,hz'⟩ := hx
    rw [nil_iff_support_eq.mp hn,List.mem_singleton] at hz
    exact hz' (hz.symm ▸ hu)
  let K := keep G X
  let H := keep (traceGraph P) X
  have le : H ≤ K := fun _ _ h => ⟨P.toSubgraph.adj_sub h.1,h.2⟩
  have hac : H.IsAcyclic := (trace_forest h hn).anti (fun _ _ h => h.1)
  obtain ⟨T,hT,hK,ht,hr⟩ := K.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le hac
  have rt (a) (ha : a ∈ X) (b) (hb : b ∈ X) : T.Reachable a b := by
    rw [hr]
    obtain ⟨q,hq⟩ := hw a ha b hb
    exact same_region q hq
  let Y := C.support.toFinset.filter fun x => ∃ z ∈ X, G.Adj x z
  have hy (x : V) : x ∈ Y ↔ x ∈ C.support ∧ ∃ z ∈ X, G.Adj x z := by simp [Y]
  have hy' (x : V) : x ∈ Y ↔ x ∈ C.dropLast.support ∧ ∃ z ∈ X, G.Adj x z := by
    rw [mem_dl hc]; exact hy x
  have hh' := op3440_k_connected_longest_cycle_length_gt G k hk hG C hc hm
  have hyk := supply C.dropLast hc.isPath_dropLast hG
    (by rw [length_dropLast_add_one hc.not_nil]; omega) ⟨u,hu⟩
    (fun a ha h => ho a ha ((mem_dl hc _).mp h))
    (fun a ha b e hn => (mem_dl hc _).mpr (hb a ha b e hn)) Y hy'
  have hY (x) (hx : x ∈ Y) := ((hy' x).mp hx).1
  obtain ⟨j,hj,hne,hin⟩ := Fans.Strong.Paired.next_map hY (hk.trans hyk)
  have out (x) (hx : x ∈ Y) : x ∉ X := fun h => ho x h ((hy x).mp hx).1
  have touch (a b) (e : P.toSubgraph.Adj a b) (ha : a ∉ X) (hb' : b ∈ X) : a ∈ Y :=
    (hy a).mpr ⟨hb _ hb' _ (P.toSubgraph.adj_sub e).symm ha,b,hb',P.toSubgraph.adj_sub e⟩
  let N (x : V) := (P.toSubgraph.neighborSet x ∩ X).toFinset
  have hN (x z) : z ∈ N x ↔ P.toSubgraph.Adj x z ∧ z ∈ X := by
    rw [Set.mem_toFinset]; rfl
  let W x z := G.Adj x z ∧ z ∈ X ∧ ((N x).Nonempty → z ∈ N x)
  have take (x z) (hz : z ∈ N x) : W x z :=
    ⟨P.toSubgraph.adj_sub ((hN _ _).mp hz).1,((hN _ _).mp hz).2,fun _ => hz⟩
  have avail (x) (hx : x ∈ Y) : ∃ z, W x z := by
    by_cases he : (N x).Nonempty
    · obtain ⟨z,hz⟩ := he
      exact ⟨z,take _ _ hz⟩
    obtain ⟨z,hz,hz'⟩ := ((hy x).mp hx).2
    exact ⟨z,hz',hz,fun h => (he h).elim⟩
  obtain ⟨d,hd,a,b,ha,hb',R,S,hR,hS,hdis⟩ :=
    op3440_successive_tail_attachments P h X hu hv hx Y out touch j (fun _ h => (hj _ h).1)
      hin (circuit hY hj) T ht hT (rt _ hu) W avail (fun _ _ _ h => h.2.1)
      (fun x _ z hz e => take _ _ ((hN x z).mpr ⟨e,hz⟩))
  have ax (x : V) : ∃ z, (x = d → z = a) ∧ (x = j d → z = b) ∧ (x ∈ Y → W x z) := by
    by_cases h1 : x = d
    · subst x; exact ⟨a,fun _ => rfl,fun he => (hne _ hd he).elim,fun _ => ha⟩
    by_cases h2 : x = j d
    · subst x; exact ⟨b,fun he => (h1 he).elim,fun _ => rfl,fun _ => hb'⟩
    by_cases hy : x ∈ Y
    · obtain ⟨z,hz⟩ := avail _ hy
      exact ⟨z,by simp [h1,h2,hz]⟩
    exact ⟨u,by simp [h1,h2,hy]⟩
  choose A hA using ax
  have bx (x : V) : ∃ z, x ∈ Y → W x z ∧ (A x ≠ z → (N x).card = 2) ∧
      ∀ L : V → Bool, ∀ r, OP3440.Forest.mass (N x).card (L (A x)) (L z) r =
        ∑ i ∈ N x, OP3440.Forest.bit (L i) r := by
    by_cases hy : x ∈ Y
    swap
    · exact ⟨u,fun h => (hy h).elim⟩
    have he := (hA x).2.2 hy
    obtain ⟨z,hz,hz'⟩ := choose_second (N x) (by rw [show (N x).card = (P.toSubgraph.neighborSet x ∩ X).ncard from (Set.ncard_eq_toFinset_card' _).symm]; exact ports_small h hn _) _ he.2.2
    exact ⟨z,fun _ => ⟨hz.elim (fun h => h.symm ▸ he) (take _ _),hz'⟩⟩
  choose B hB using bx
  have good (x) (hx : x ∈ Y) (z) (hz : z = A x ∨ z = B x) : W x z := by
    rcases hz with rfl|rfl
    · exact (hA _).2.2 hx
    exact (hB _ hx).1
  let E := H.edgeSet.toFinset
  have he (x y) : s(x,y) ∈ E ↔ P.toSubgraph.Adj x y ∧ x ∈ X ∧ y ∈ X := by
    rw [Set.mem_toFinset]; rfl
  obtain ⟨L,hL,hL'⟩ := colorings ht E (by
    rintro ⟨x,y⟩ he'
    exact hT ((he x y).mp he'))
  have hpar (e) (he' : e ∈ E) (r : Bool) :
      (∑ x ∈ Y, OP3440.Forest.mass (N x).card (L e (A x)) (L e (B x)) r) % 2 =
        if decide (L e u ≠ L e v) then 0 else 1 := by
    rw [sum_congr rfl (fun x hx => (hB x hx).2.2 (L e) r)]
    have hh := op3440_path_port_parity P h X hu hv Y out touch N (fun x _ => hN x) E he (L e) r
    rw [hL' e he'] at hh
    by_cases hn' : L e u = L e v <;> simp [OP3440.Forest.bit,hn'] at hh ⊢ <;> omega
  have tails : ∃ (r : T.Walk (A d) u) (s : T.Walk (A (j d)) v),
      r.IsPath ∧ s.IsPath ∧ r.support.Disjoint s.support := by
    rw [(hA _).1 rfl,(hA _).2.1 rfl]
    exact ⟨R,S,hR,hS,hdis⟩
  obtain ⟨r,s,hr',hs',hd'⟩ := tails
  have pay := op3440_two_tails_tree_budget C hc hm P.length hp Y (fun x h => ((hy x).mp h).1)
    j hj hne hin T (fun _ _ h => (hK h).1) (fun _ _ h => ho _ (hK h).2.1) A B
    (fun x hx z hz => ⟨(good x hx z hz).1,ho _ (good x hx z hz).2.1⟩)
    (fun x hx y hy a b ha hb => rt a (good x hx a ha).2.1 b (good y hy b hb).2.1)
    d hd r s hr' hs' hd' E L hL (fun x => (N x).card) (fun x hx => (hB x hx).2.1) hpar
  have heq : H.edgeSet.ncard = E.card := Set.ncard_eq_toFinset_card' _
  change H.edgeSet.ncard + 2 * k ≤ P.length
  omega
