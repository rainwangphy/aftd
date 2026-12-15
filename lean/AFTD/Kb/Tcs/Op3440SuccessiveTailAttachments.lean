import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# op3440_successive_tail_attachments

Topic: graphs   Node: a4d73b63b8ed

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Track edges of the longest path in a tree outside a longest cycle and use the parity of crossings at the two free ends.

Let P be a simple path from u to v in a finite graph with both ends in X and some vertex outside X. Let Y outside X contain every outside vertex with a P-neighbor in X. Give each mark x in Y a nonempty set W x of allowed vertices of X containing all its P-neighbors in X. Let a forest T contain every P-edge internal to X and connect u to every vertex of X. In any cyclic order on Y, some consecutive marks admit allowed choices a,b respectively with disjoint simple paths in T from a to u and b to v.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} {P : G.Walk u v}

def toll (L : V → Bool) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => OP3440.Forest.bit (L x) (L y), fun x y => by simp only [OP3440.Forest.bit,eq_comm]⟩

lemma path_xor (h : P.IsPath) (L : V → Bool) :
    (∑ e ∈ P.edges.toFinset, toll L e) % 2 = OP3440.Forest.bit (L u) (L v) := by
  induction P with
  | nil => simp [OP3440.Forest.bit]
  | @cons x y z a q ih =>
    have hn := h.isTrail.edges_nodup
    rw [edges_cons,List.nodup_cons] at hn
    rw [edges_cons,List.toFinset_cons,sum_insert (by simpa using hn.1)]
    have hq := ih (cons_isPath_iff _ _ |>.mp h).1
    change (OP3440.Forest.bit (L x) (L y) + _) % 2 = _
    have he : ∀ d e f : Bool, (OP3440.Forest.bit d e + OP3440.Forest.bit e f) % 2 = OP3440.Forest.bit d f := by unfold OP3440.Forest.bit; decide
    rw [← he (L x) (L y) (L z)]
    omega

def traceGraph (P : G.Walk u v) : SimpleGraph V where
  Adj := P.toSubgraph.Adj
  symm := P.toSubgraph.symm
  loopless := P.toSubgraph.loopless

lemma toll_single (L : V → Bool) (b : Bool) (X : Set V) (Y : Finset V) (N : V → Finset V)
    (hn : ∀ x ∈ Y, ∀ z ∈ N x, x ∉ X ∧ z ∈ X)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ N x) :
    (∑ a ∈ Y, ∑ z ∈ N a, if s(x,y) = s(a,z) then OP3440.Forest.bit (L z) b else 0) = OP3440.Forest.bit (L y) b := by
  rw [sum_eq_single_of_mem x hx]
  · rw [sum_eq_single_of_mem y hy,if_pos rfl]
    intro z hz hz'
    rw [if_neg (by simp; grind)]
  intro a ha ha'
  apply sum_eq_zero
  intro z hz
  apply if_neg
  intro he
  rcases Sym2.eq_iff.mp he with ⟨e,_⟩|⟨e,_⟩
  · exact ha' e.symm
  exact (hn x hx y hy).1 (e.symm ▸ (hn a ha z hz).2)
end OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset OP3440.Forest in
theorem op3440_path_port_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Walk u v) (h : P.IsPath) (X : Set V) (hu : u ∈ X) (hv : v ∈ X)
    (Y : Finset V) (ho : ∀ x ∈ Y, x ∉ X)
    (hb : ∀ x y, P.toSubgraph.Adj x y → x ∉ X → y ∈ X → x ∈ Y)
    (N : V → Finset V) (hn : ∀ x ∈ Y, ∀ z, z ∈ N x ↔ P.toSubgraph.Adj x z ∧ z ∈ X)
    (E : Finset (Sym2 V)) (he : ∀ x y, s(x,y) ∈ E ↔ P.toSubgraph.Adj x y ∧ x ∈ X ∧ y ∈ X)
    (L : V → Bool) (b : Bool) :
    ((∑ x ∈ Y, ∑ z ∈ N x, OP3440.Forest.bit (L z) b) + ∑ e ∈ E, OP3440.Forest.toll L e) % 2 = OP3440.Forest.bit (L u) (L v) := by
  classical
  let M x := if x ∈ X then L x else b
  let F (e : Sym2 V) (x : V) (z : V) := if e = s(x,z) then OP3440.Forest.bit (L z) b else 0
  have hn' (x) (hx : x ∈ Y) (z) (hz : z ∈ N x) := And.intro (ho x hx) (((hn x hx z).mp hz).2)
  have h0 (x y) (hxy : x ∈ X ↔ y ∈ X) :
      (∑ a ∈ Y, ∑ z ∈ N a, F s(x,y) a z) = 0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro z hz
    have hh := hn' a ha z hz
    unfold F
    apply if_neg
    intro e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have eq (e) (h' : e ∈ P.edges.toFinset) :
      OP3440.Forest.toll M e = (∑ x ∈ Y, ∑ z ∈ N x, F e x z) + if e ∈ E then OP3440.Forest.toll L e else 0 := by
    obtain ⟨x,y⟩ := e
    have ha : P.toSubgraph.Adj x y := adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp h')
    change OP3440.Forest.bit (M x) (M y) = _
    change OP3440.Forest.bit (M x) (M y) = (∑ a ∈ Y, ∑ z ∈ N a, F s(x,y) a z) +
      if s(x,y) ∈ E then OP3440.Forest.toll L s(x,y) else 0
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · rw [h0 x y (by simp [hx,hy]),if_pos ((he _ _).mpr ⟨ha,hx,hy⟩),zero_add]
        simp only [M,if_pos hx,if_pos hy]
        rfl
      have hyy := hb y x ha.symm hy hx
      rw [if_neg (fun h => hy ((he _ _).mp h).2.2),add_zero,Sym2.eq_swap]
      simpa only [M,if_pos hx,if_neg hy,F] using
        (toll_single L b X Y N hn' hyy ((hn y hyy x).mpr ⟨ha.symm,hx⟩)).symm
    by_cases hy : y ∈ X
    · have hxx := hb x y ha hx hy
      rw [if_neg (fun h => hx ((he _ _).mp h).2.1),add_zero]
      simp only [M,if_neg hx,if_pos hy]
      rw [show OP3440.Forest.bit b (L y) = OP3440.Forest.bit (L y) b by simp only [OP3440.Forest.bit,eq_comm]]
      exact (toll_single L b X Y N hn' hxx ((hn x hxx y).mpr ⟨ha,hy⟩)).symm
    rw [h0 x y (by simp [hx,hy])]
    rw [if_neg (fun h => hx ((he _ _).mp h).2.1)]
    simp [M,hx,hy,OP3440.Forest.bit]
  have ht := path_xor h M
  rw [sum_congr rfl eq,sum_add_distrib,← sum_filter] at ht
  have hs : (P.edges.toFinset.filter fun e => e ∈ E) = E := by
    ext e
    obtain ⟨x,y⟩ := e
    rw [mem_filter]
    exact and_iff_right_of_imp (fun he' =>
      List.mem_toFinset.mpr (adj_toSubgraph_iff_mem_edges.mp (((he x y).mp he').1)))
  rw [hs,sum_comm] at ht
  have ht' (x) (hx : x ∈ Y) :
      (∑ e ∈ P.edges.toFinset, ∑ z ∈ N x, F e x z) = ∑ z ∈ N x, OP3440.Forest.bit (L z) b := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z hz
    have hm : s(x,z) ∈ P.edges.toFinset :=
      List.mem_toFinset.mpr (adj_toSubgraph_iff_mem_edges.mp (((hn x hx z).mp hz).1))
    unfold F
    rw [sum_ite_eq',if_pos hm]
  rw [sum_congr rfl ht'] at ht
  simpa only [M,if_pos hu,if_pos hv] using ht
set_option maxHeartbeats 3000000
namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G H T : SimpleGraph V} {u v : V}
  {P : G.Walk u v} {X : Set V}

omit [Fintype V] [DecidableEq V] in
lemma trace_edges (P : G.Walk u v) : ∀ e ∈ P.edges, e ∈ (traceGraph P).edgeSet := by
  rintro ⟨a,b⟩ h
  exact adj_toSubgraph_iff_mem_edges.mpr h

omit [Fintype V] in
lemma low_degree (h : P.IsPath) (hn : ¬P.Nil) (x) (hx : x ∈ P.support) :
    (P.toSubgraph.neighborSet x).ncard ≤ 2 := by
  by_cases hu : x = u
  · subst x
    rw [h.neighborSet_toSubgraph_startpoint hn]
    simp
  by_cases hv : x = v
  · subst x
    rw [h.neighborSet_toSubgraph_endpoint hn]
    simp
  obtain ⟨n,rfl,hl⟩ := mem_support_iff_exists_getVert.mp hx
  exact (h.ncard_neighborSet_toSubgraph_internal_eq_two
    (by rintro rfl; simp at hu) (hl.lt_of_ne (by intro he; rw [he,getVert_length] at hv; exact hv rfl))).le

lemma trace_forest (h : P.IsPath) (hn : ¬P.Nil) : (traceGraph P).IsAcyclic := by
  intro a D hD
  have incl (x) : D.toSubgraph.neighborSet x ⊆ P.toSubgraph.neighborSet x :=
    fun _ h => D.toSubgraph.adj_sub h
  have mem (x) (hx : x ∈ D.support) : x ∈ P.support := by
    obtain ⟨z,_,_,hz⟩ := Set.ncard_eq_two.mp (hD.ncard_neighborSet_toSubgraph_eq_two hx)
    exact mem_support_of_adj_toSubgraph (show P.toSubgraph.Adj x z from
      incl x (by rw [hz]; simp))
  have step (x y : V) (hxy : (traceGraph P).Adj x y) (hx : x ∈ D.support) : y ∈ D.support := by
    have e := Set.eq_of_subset_of_ncard_le (incl x) (by
      rw [hD.ncard_neighborSet_toSubgraph_eq_two hx]; exact low_degree h hn x (mem x hx))
    have hy : y ∈ D.toSubgraph.neighborSet x := by rw [e]; exact hxy
    exact mem_support_of_adj_toSubgraph (D.toSubgraph.adj_symm hy)
  let Q := P.transfer (traceGraph P) (trace_edges P)
  obtain ⟨R,_,_⟩ := mem_support_iff_exists_append.mp (show a ∈ Q.support by
    simpa only [Q,support_transfer] using mem _ D.start_mem_support)
  have hu := along (R := fun z => z ∈ D.support) R.reverse D.start_mem_support step
  have hc := Set.ncard_le_ncard (incl u)
  rw [hD.ncard_neighborSet_toSubgraph_eq_two hu,h.neighborSet_toSubgraph_startpoint hn] at hc
  simp at hc

lemma must_leave (h : P.IsPath) (hn : ¬P.Nil) (hu : u ∈ X) (hx : ∃ z ∈ P.support, z ∉ X) :
    ¬(keep (traceGraph P) X).Reachable u v := by
  intro hr
  obtain ⟨Q,hQ⟩ := hr.exists_isPath
  have le : keep (traceGraph P) X ≤ traceGraph P := fun _ _ h => h.1
  have he : Q.mapLe le = P.transfer (traceGraph P) (trace_edges P) :=
    Subtype.mk.inj <| ((trace_forest h hn).subsingleton_path u v).elim
      ⟨_,by simpa only [isPath_def,support_mapLe_eq_support] using hQ.support_nodup⟩
      ⟨_,h.transfer _⟩
  obtain ⟨z,hz,hz'⟩ := hx
  have hmem : z ∈ Q.support := by rw [← support_mapLe_eq_support le Q,he,support_transfer]; exact hz
  obtain ⟨R,_,_⟩ := mem_support_iff_exists_append.mp hmem
  exact hz' (along (R := fun z => z ∈ X) R hu (fun _ _ e _ => e.2.2))

omit [Fintype V] in
lemma bridge_split (ht : T.IsAcyclic) (hr : T.Reachable u v) (hn : ¬H.Reachable u v) :
    ∃ e ∉ H.edgeSet, ¬(T.deleteEdges {e}).Reachable u v ∧
      ∀ z, T.Reachable u z → (T.deleteEdges {e}).Reachable u z ∨ (T.deleteEdges {e}).Reachable v z := by
  obtain ⟨Q,hQ⟩ := hr.exists_isPath
  obtain ⟨e,he,he'⟩ : ∃ e ∈ Q.edges, e ∉ H.edgeSet := by
    by_contra! h
    exact hn ⟨Q.transfer H h⟩
  have hsep : ¬(T.deleteEdges {e}).Reachable u v := by
    intro hd
    obtain ⟨R,hR⟩ := hd.exists_isPath
    have le : T.deleteEdges {e} ≤ T := fun _ _ h => (deleteEdges_adj.mp h).1
    have heq : R.mapLe le = Q :=
      Subtype.mk.inj <| (ht.subsingleton_path u v).elim
        ⟨_,by simpa only [isPath_def,support_mapLe_eq_support] using hR.support_nodup⟩ ⟨Q,hQ⟩
    rw [← heq,edges_mapLe_eq_edges] at he
    have := R.edges_subset_edgeSet he
    simp at this
  refine ⟨e,he',hsep,?_⟩
  obtain ⟨a,b⟩ := e
  let D := T.deleteEdges {s(a,b)}
  let R z := D.Reachable u z ∨ D.Reachable v z
  have side (x y) (hxy : s(x,y) = s(a,b)) : R y := by
    change s(a,b) ∈ Q.edges at he
    rw [← hxy] at he
    unfold R D
    rw [← hxy]
    by_contra! hn
    exact hQ.isTrail.not_mem_edges_of_not_reachable hn.1 hn.2 he
  rintro z ⟨q⟩
  apply along (R := R) q (.inl .rfl)
  intro x y hxy hx
  by_cases heq : s(x,y) = s(a,b)
  · exact side x y heq
  have hh : D.Adj x y := deleteEdges_adj.mpr ⟨hxy,heq⟩
  exact Or.imp (fun h => h.trans hh.reachable) (fun h => h.trans hh.reachable) hx

lemma next_opposite {Y : Finset V} {j : V → V} (hj : ∀ x ∈ Y, j x ∈ Y) (hi : Set.InjOn j ↑Y)
    (hc : ∀ S ⊂ Y, S.Nonempty → ∃ x ∈ S, j x ∉ S)
    (W : V → V → Prop) (hw : ∀ x ∈ Y, ∃ z, W x z) (L : V → Bool)
    (hh : ∀ b, ∃ x ∈ Y, ∃ z, W x z ∧ L z = b) :
    ∃ d ∈ Y, (∃ z, W d z ∧ L z = true) ∧ (∃ z, W (j d) z ∧ L z = false) := by
  classical
  let U := Y.filter fun x => ∃ z, W x z ∧ L z = true
  obtain ⟨x,hx,hx'⟩ := hh true
  obtain ⟨y,hy,hy'⟩ := hh false
  have hn : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩
  by_cases h : U ⊂ Y
  · obtain ⟨z,hz,hz'⟩ := hc U h hn
    obtain ⟨hz,hz0⟩ := mem_filter.mp hz
    obtain ⟨r,hr⟩ := hw _ (hj _ hz)
    refine ⟨z,hz,hz0,r,hr,?_⟩
    exact Bool.eq_false_iff.mpr fun h => hz' (mem_filter.mpr ⟨hj _ hz,r,hr,h⟩)
  have hU : Y ⊆ U := by by_contra h'; exact h ⟨filter_subset _ _,h'⟩
  have he : Y.image j = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr hj) (card_image_of_injOn hi).ge
  obtain ⟨z,hz,e⟩ := mem_image.mp (show y ∈ Y.image j by rw [he]; exact hy)
  exact ⟨z,hz,(mem_filter.mp (hU hz)).2,by rw [e]; exact hy'⟩

omit [Fintype V] [DecidableEq V] in
lemma no_contact {D : SimpleGraph V} {a b : V} (R : D.Walk a u) (S : D.Walk b v)
    (h : ¬D.Reachable u v) : R.support.Disjoint S.support := by
  intro z hz hz'
  obtain ⟨_,p,_⟩ := mem_support_iff_exists_append.mp hz
  obtain ⟨_,q,_⟩ := mem_support_iff_exists_append.mp hz'
  exact h ⟨p.reverse.append q⟩

lemma port_colors (h : P.IsPath) (hu : u ∈ X) (hv : v ∈ X)
    (Y : Finset V) (ho : ∀ x ∈ Y, x ∉ X)
    (hb : ∀ x y, P.toSubgraph.Adj x y → x ∉ X → y ∈ X → x ∈ Y)
    (L : V → Bool) (hL : ∀ x y, (keep (traceGraph P) X).Adj x y → L x = L y)
    (hne : L u ≠ L v) :
    ∀ b, ∃ x ∈ Y, ∃ z ∈ X, P.toSubgraph.Adj x z ∧ L z = b := by
  classical
  let N (x : V) := (P.toSubgraph.neighborSet x ∩ X).toFinset
  let E := (keep (traceGraph P) X).edgeSet.toFinset
  have hn (x) (_ : x ∈ Y) (z) : z ∈ N x ↔ P.toSubgraph.Adj x z ∧ z ∈ X := by
    rw [Set.mem_toFinset]; rfl
  have he (x y) : s(x,y) ∈ E ↔ P.toSubgraph.Adj x y ∧ x ∈ X ∧ y ∈ X := by
    rw [Set.mem_toFinset]; rfl
  intro b
  have hh := op3440_path_port_parity P h X hu hv Y ho hb N hn E he L (!b)
  have he0 : (∑ e ∈ E, toll L e) = 0 := by
    apply sum_eq_zero
    rintro ⟨x,y⟩ he'
    change OP3440.Forest.bit (L x) (L y) = 0
    simp [OP3440.Forest.bit,hL x y ((he _ _).mp he')]
  by_contra! hbad
  have hz0 : (∑ x ∈ Y, ∑ z ∈ N x, OP3440.Forest.bit (L z) (!b)) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro z hz
    obtain ⟨ha,hz⟩ := (hn _ hx _).mp hz
    have aux : ∀ a c : Bool, a ≠ c → OP3440.Forest.bit a (!c) = 0 := by
      unfold OP3440.Forest.bit
      decide
    exact aux _ _ (hbad x hx z hz ha)
  rw [he0,hz0] at hh
  simp [OP3440.Forest.bit,hne] at hh
end OP3440.Forest

open SimpleGraph SimpleGraph.Walk Finset OP3440.Forest in
theorem op3440_successive_tail_attachments {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (P : G.Walk u v) (h : P.IsPath)
    (X : Set V) (hu : u ∈ X) (hv : v ∈ X) (hx : ∃ z ∈ P.support, z ∉ X)
    (Y : Finset V) (ho : ∀ x ∈ Y, x ∉ X)
    (hb : ∀ x y, P.toSubgraph.Adj x y → x ∉ X → y ∈ X → x ∈ Y)
    (j : V → V) (hj : ∀ x ∈ Y, j x ∈ Y) (hi : Set.InjOn j ↑Y)
    (hc : ∀ S ⊂ Y, S.Nonempty → ∃ x ∈ S, j x ∉ S)
    (T : SimpleGraph V) (ht : T.IsAcyclic) (hle : keep (traceGraph P) X ≤ T)
    (hr : ∀ x ∈ X, T.Reachable u x)
    (W : V → V → Prop) (hw : ∀ x ∈ Y, ∃ z, W x z) (hwX : ∀ x ∈ Y, ∀ z, W x z → z ∈ X)
    (hwP : ∀ x ∈ Y, ∀ z ∈ X, P.toSubgraph.Adj x z → W x z) :
    ∃ d ∈ Y, ∃ a b, W d a ∧ W (j d) b ∧ ∃ (R : T.Walk a u) (S : T.Walk b v),
      R.IsPath ∧ S.IsPath ∧ R.support.Disjoint S.support := by
  classical
  have hn : ¬P.Nil := by
    intro hn
    obtain ⟨z,hz,hz'⟩ := hx
    rw [nil_iff_support_eq.mp hn,List.mem_singleton] at hz
    exact hz' (hz.symm ▸ hu)
  obtain ⟨e,he,hsep,hside⟩ := bridge_split ht (hr _ hv) (must_leave h hn hu hx)
  let D := T.deleteEdges {e}
  let L (z : V) := decide (D.Reachable u z)
  have hL (x y) (hxy : (keep (traceGraph P) X).Adj x y) : L x = L y := by
    have hn : s(x,y) ≠ e := by rintro rfl; exact he hxy
    have hadj : D.Adj x y := deleteEdges_adj.mpr ⟨hle hxy,hn⟩
    have iff : D.Reachable u x ↔ D.Reachable u y :=
      ⟨fun h => h.trans hadj.reachable,fun h => h.trans hadj.symm.reachable⟩
    simp only [L,iff]
  have hne : L u ≠ L v := by
    change ¬D.Reachable u v at hsep
    simp [L,hsep]
  have hh (b) : ∃ x ∈ Y, ∃ z, W x z ∧ L z = b := by
    obtain ⟨x,hx,z,hz,ha,hb'⟩ := port_colors h hu hv Y ho hb L hL hne b
    exact ⟨x,hx,z,hwP x hx z hz ha,hb'⟩
  obtain ⟨d,hd,⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := next_opposite hj hi hc W hw L hh
  have h1 : D.Reachable u a := of_decide_eq_true ha'
  have h2 : D.Reachable v b := (hside b (hr _ (hwX _ (hj _ hd) _ hb))).resolve_left
    (of_decide_eq_false hb')
  obtain ⟨R,hR⟩ := h1.symm.exists_isPath
  obtain ⟨S,hS⟩ := h2.symm.exists_isPath
  have hdt : D ≤ T := fun _ _ h => (deleteEdges_adj.mp h).1
  refine ⟨d,hd,a,b,ha,hb,R.mapLe hdt,S.mapLe hdt,?_,?_,?_⟩
  · simpa only [isPath_def,support_mapLe_eq_support] using hR.support_nodup
  · simpa only [isPath_def,support_mapLe_eq_support] using hS.support_nodup
  simpa only [support_mapLe_eq_support] using no_contact R S hsep
