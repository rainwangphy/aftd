import AFTD.Prelude
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.F

/-!
# regular_balanced_cut_recognition

Topic: graphs   Node: cf38b799ca84

Provenance: helper lemma. Terminal mass flags of the original fixed-core law, arXiv:2612.02091v1 Corollary 4.6, in the reconstruction question of Conjecture 4.4.

In a finite tree whose vertices all have degree one or d, for d at least three, let an oriented edge separate two equal-sized nonempty terminal sets. Assume their hulls are disjoint, contain their respective cut endpoints, and all crossing terminal distances go through the edge. Among nonempty terminal subsets, jointly matching the terminal count and unweighted hull cardinality of the first side characterizes exactly these two sides.
-/

open Finset SimpleGraph

namespace TerminalHullBoundary

noncomputable def outward {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) : ℕ :=
  ∑ x ∈ H, ((G.neighborFinset x) \ H).card

theorem degree_split {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (x : (H : Set V)) :
    (G.induce (H : Set V)).degree x + ((G.neighborFinset x.val) \ H).card = G.degree x.val := by
  classical
  have he := congrArg Finset.card (G.map_neighborFinset_induce x)
  simp only [card_map,card_neighborFinset_eq_degree,Finset.toFinset_coe] at he
  convert (congrArg (fun n => n + ((G.neighborFinset x.val) \ H).card) he).trans
    (card_inter_add_card_sdiff _ _) using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

theorem connected_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ht : G.IsTree) (H : Finset V) (hc : (G.induce (H : Set V)).Connected) :
    (∑ x ∈ H, G.degree x)+2=outward G H+2*H.card := by
  classical
  let T := G.induce (H : Set V)
  have ht' : T.IsTree := ⟨hc,ht.isAcyclic.induce _⟩
  have hcard := ht'.card_edgeFinset
  have hcard' : Fintype.card (H : Set V) = H.card := Fintype.card_coe H
  change T.edgeFinset.card + 1 = Fintype.card (H : Set V) at hcard
  rw [hcard'] at hcard
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hsplit := sum_congr (s₁ := (univ : Finset (H : Set V))) rfl (fun x _ => degree_split G H x)
  rw [sum_add_distrib] at hsplit
  have hf (f : V → ℕ) : (∑ x : (H : Set V), f x.val) = ∑ x ∈ H, f x := by
    convert H.sum_coe_sort f using 1 <;> congr 1
  rw [hf (fun z => ((G.neighborFinset z) \ H).card),hf (fun z => G.degree z)] at hsplit
  unfold outward
  change (∑ x : (H : Set V),T.degree x)+_=_ at hsplit
  omega

end TerminalHullBoundary

open TerminalHullBoundary in
theorem regular_tree_terminal_hull_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree) (d : ℕ)
    (hregular : ∀ x,G.degree x=1 ∨ G.degree x=d)
    (s : Finset V) (hs : s.Nonempty) (hleaf : ∀ x∈s,G.degree x=1) :
    let H := tree_metric_hull G s
    outward G H + 2*H.card = s.card + (H.card-s.card)*d + 2 := by
  classical
  let H := tree_metric_hull G s
  have hsub : s ⊆ H := tree_metric_hull_extensive G s
  have rest (x : V) (hx : x∈H \ s) : G.degree x=d := by
    rcases hregular x with h|h
    · exact ((mem_sdiff.mp hx).2 ((tree_metric_hull_terminal_iff ht s h).mp (mem_sdiff.mp hx).1)).elim
    · exact h
  have hsum := connected_degree G ht H (tree_metric_hull_connected ht hs)
  have hss := sum_sdiff (f := fun x => G.degree x) hsub
  have h1 := sum_congr (s₁ := H \ s) rfl rest
  have h2 := sum_congr (s₁ := s) rfl hleaf
  simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,mul_one,Nat.cast_id] at h1 h2
  change outward G H + 2 * H.card = s.card + (H.card-s.card)*d + 2
  omega



open Finset SimpleGraph TerminalHullBoundary

namespace CutBoundary

def arcs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Finset (V × V) :=
    univ.filter (fun z => z.1∈H ∧ z.2∉H ∧ G.Adj z.1 z.2)

theorem arcs_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : (arcs G H).card=outward G H := by
  classical
  unfold arcs outward
  rw [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  have split (x : V) : (∑ y : V, if x∈H ∧ y∉H ∧ G.Adj x y then 1 else 0) =
      if x∈H then ((G.neighborFinset x) \ H).card else 0 := by
    by_cases hx : x∈H
    · rw [if_pos hx,card_eq_sum_ones]
      have F : (G.neighborFinset x) \ H = univ.filter (fun y => y∉H ∧ G.Adj x y) := by
        ext y; simp [and_comm]
      rw [F,sum_filter]
      simp [hx]
    · simp [hx]
  rw [sum_congr rfl (fun x _ => split x),←sum_filter]
  simp

private theorem reach_exit {V : Type*} (G : SimpleGraph V) (H : Set V) {u : V}
    (uh : u∉H) (only : ∀ a b,G.Adj a b → a∉H → b∈H → a=u)
    {x y : V} (p : G.Walk x y) (hy : y∈H) (hx : x∉H) :
    (G.induce Hᶜ).Reachable ⟨x,hx⟩ ⟨u,uh⟩ := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons x z y h p ih =>
    by_cases hz : z∈H
    · have xu := only x z h hx hz
      subst x
      exact Reachable.refl _
    · exact (show (G.induce Hᶜ).Adj ⟨x,hx⟩ ⟨z,hz⟩ from h).reachable.trans (ih hy hz)

end CutBoundary

open CutBoundary in
theorem single_boundary_connected_complement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.Connected)
    (H : Finset V) (h : outward G H=1) : (G.induce (H : Set V)ᶜ).Connected := by
  classical
  obtain ⟨⟨a,b⟩,heq⟩ := card_eq_one.mp ((arcs_card G H).trans h)
  have hm : (a,b)∈arcs G H := heq ▸ mem_singleton_self _
  obtain ⟨ha,hb,hab⟩ := (mem_filter.mp hm).2
  have only (x y : V) (hyx : G.Adj x y) (hx : x∉H) (hy : y∈H) : x=b := by
    have hxy : (y,x)∈arcs G H := mem_filter.mpr ⟨mem_univ _,hy,hx,hyx.symm⟩
    rw [heq,mem_singleton] at hxy
    exact congrArg Prod.snd hxy
  have reach (x : ↥((H : Set V)ᶜ)) : (G.induce (H : Set V)ᶜ).Reachable x ⟨b,hb⟩ := by
    obtain ⟨p⟩ := hg.preconnected x.val a
    exact reach_exit G _ hb only p ha x.property
  letI : Nonempty ↥((H : Set V)ᶜ) := ⟨⟨b,hb⟩⟩
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩


open Finset SimpleGraph TerminalHullBoundary

namespace BalancedTerminalCut

private theorem difference {I} [DecidableEq I] {S T : Finset I} (h : S.card=T.card) (ne : S≠T) :
    ∃ i∈S,i∉T := by
  by_contra! hh
  exact ne (eq_of_subset_of_card_le hh h.ge)

private theorem meets_cut {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (p c : Fin v) (edge : G.Adj p c) (L R : Finset (Fin q))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist c (t j))
    (S : Finset (Fin q)) (i j) (hi : i∈L) (hj : j∈R) (is_ : i∈S) (js : j∈S) :
    p∈tree_metric_hull G (S.image t) := by
  have d := sep i hi j hj
  have p1 := ht.connected.dist_triangle (u := p) (v := c) (w := t j)
  have p2 := ht.connected.dist_triangle (u := t i) (v := p) (w := t j)
  rw [dist_eq_one_iff_adj.mpr edge] at p1
  exact tree_metric_hull_mem.mpr ⟨t i,mem_image_of_mem _ is_,t j,mem_image_of_mem _ js,by omega⟩

end BalancedTerminalCut

open BalancedTerminalCut in
theorem regular_balanced_edge_terminal_tag {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (d : ℕ) (hregular : ∀ x,G.degree x=1 ∨ G.degree x=d)
    (t : Fin q ↪ Fin v) (hleaf : ∀ i,G.degree (t i)=1)
    (p c : Fin v) (edge : G.Adj p c) (L R : Finset (Fin q)) (l : L.Nonempty)
    (tot : L∪R=univ) (bal : L.card=R.card)
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist c (t j))
    (cut : outward G (tree_metric_hull G (L.image t))=1)
    (sameSize : (tree_metric_hull G (L.image t)).card=(tree_metric_hull G (R.image t)).card)
    (S : Finset (Fin q)) (sn : S.Nonempty) :
    (S.card=L.card ∧ (tree_metric_hull G (S.image t)).card=(tree_metric_hull G (L.image t)).card)
      ↔ S=L ∨ S=R := by
  classical
  constructor
  · rintro ⟨k,h⟩
    by_contra! none_
    let H := tree_metric_hull G (S.image t)
    have leaf (A : Finset (Fin q)) : ∀ x∈A.image t,G.degree x=1 := by
      rintro _ hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact hleaf i
    have a := regular_tree_terminal_hull_boundary G ht d hregular (L.image t) (l.image _) (leaf L)
    have b := regular_tree_terminal_hull_boundary G ht d hregular (S.image t) (sn.image _) (leaf S)
    dsimp only at a b
    simp only [card_image_of_injective _ t.injective] at a b
    rw [k,h] at b
    have hc : outward G H=1 := (Nat.add_right_cancel (b.trans a.symm)).trans cut
    have conn := single_boundary_connected_complement G ht.connected H hc
    have outside : (↑(Sᶜ.image t) : Set (Fin v)) ⊆ (H : Set (Fin v))ᶜ := by
      rintro _ hx hH
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,e⟩ := mem_image.mp ((tree_metric_hull_terminal_iff ht _ (hleaf i)).mp hH)
      exact (mem_compl.mp hi) (t.injective e ▸ hj)
    have sub := tree_metric_hull_le_connected ht conn outside
    obtain ⟨i,is_,ir⟩ := difference (k.trans bal) none_.2
    obtain ⟨j,js,jl⟩ := difference k none_.1
    have parts (i : Fin q) : i∈L ∨ i∈R := mem_union.mp (tot ▸ mem_univ i)
    have inner := meets_cut G ht t p c edge L R sep S i j ((parts i).resolve_right ir) ((parts j).resolve_left jl) is_ js
    obtain ⟨u,ul,us⟩ := difference k.symm (Ne.symm none_.1)
    obtain ⟨w,wr,ws⟩ := difference (k.trans bal).symm (Ne.symm none_.2)
    exact (sub (meets_cut G ht t p c edge L R sep Sᶜ u w ul wr (mem_compl.mpr us) (mem_compl.mpr ws))) inner
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · exact ⟨bal.symm,sameSize.symm⟩



open Finset SimpleGraph TerminalHullBoundary SaturatedCutMetric CutBoundary

namespace AutomaticBalancedTag

theorem single_edge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsTree) (A B : Finset V) (a : (G.induce (A : Set V)).Connected) (b : (G.induce (B : Set V)).Connected)
    (hd : Disjoint A B) (cover : A∪B=univ) (p c : V) (hp : p∈A) (hc : c∈B) (e : G.Adj p c) :
    outward G A=1 ∧ outward G B=1 := by
  classical
  have aa := connected_degree G ht A a
  have bb := connected_degree G ht B b
  have hcard := card_union_of_disjoint hd
  rw [cover,card_univ] at hcard
  have sum := sum_union hd (f := fun x => G.degree x)
  rw [cover,G.sum_degrees_eq_twice_card_edges] at sum
  have edges := ht.card_edgeFinset
  have pos (A B : Finset V) (hd : Disjoint A B) (p c : V) (pA : p∈A) (cB : c∈B) (ed : G.Adj p c) :
      0<outward G A := by
    rw [←arcs_card]
    exact card_pos.mpr ⟨(p,c),mem_filter.mpr ⟨mem_univ _,pA,fun h => Finset.disjoint_left.mp hd h cB,ed⟩⟩
  have p1 := pos A B hd p c hp hc e
  have p2 := pos B A hd.symm c p hc hp e.symm
  omega

theorem regular_size_unique (d k n m : ℕ) (hd : 3 ≤ d) (kn : k ≤ n) (km : k ≤ m)
    (h1 : 1+2*n=k+(n-k)*d+2) (h2 : 1+2*m=k+(m-k)*d+2) : n=m := by
  have eq : ((d:ℤ)-2)*((n:ℤ)-m)=0 := by
    zify [kn,km] at h1 h2
    nlinarith
  rcases mul_eq_zero.mp eq with h|h <;> omega

end AutomaticBalancedTag

open Finset SimpleGraph TerminalHullBoundary SaturatedCutMetric CutBoundary AutomaticBalancedTag in
theorem regular_balanced_cut_recognition {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (d : ℕ) (d3 : 3 ≤ d) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (p c : Fin v) (edge : G.Adj p c) (L R : Finset (Fin q)) (ln : L.Nonempty) (rn : R.Nonempty)
    (tot : L∪R=univ) (bal : L.card=R.card)
    (hp : p∈tree_metric_hull G (L.image t)) (hc : c∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist c (t j))
    (S : Finset (Fin q)) (sn : S.Nonempty) :
    (S.card=L.card ∧ (tree_metric_hull G (S.image t)).card=(tree_metric_hull G (L.image t)).card)
      ↔ S=L ∨ S=R := by
  classical
  have leaf (i) := (henum (t i)).mpr ⟨i,rfl⟩
  have all_ : tree_metric_hull G ((L∪R).image t)=univ := by
    apply tree_metric_hull_of_all_terminals ht ((ln.mono subset_union_left).image _)
    intro x hx
    obtain ⟨i,rfl⟩ := (henum x).mp hx
    exact mem_image_of_mem _ (tot ▸ mem_univ i)
  have split := SaturatedCutMetric.split G ht p c edge (L.image t) (R.image t) (ln.image _) (rn.image _) (by
    rintro _ hx _ hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact sep i hi j hj)
  rw [←image_union,all_,rootHull,rootHull,(tree_metric_hull_insert_iff ht).mpr hp,(tree_metric_hull_insert_iff ht).mpr hc] at split
  have e := single_edge G ht _ _ (tree_metric_hull_connected ht (ln.image _)) (tree_metric_hull_connected ht (rn.image _))
    hd split.symm p c hp hc edge
  have cardeq (A : Finset (Fin q)) (an : A.Nonempty) (cut : outward G (tree_metric_hull G (A.image t))=1) :
      1+2*(tree_metric_hull G (A.image t)).card = A.card+((tree_metric_hull G (A.image t)).card-A.card)*d+2 := by
    have a := regular_tree_terminal_hull_boundary G ht d reg (A.image t) (an.image _) (by
      rintro _ hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact leaf i)
    dsimp only at a
    rw [cut,card_image_of_injective _ t.injective] at a
    exact a
  have kle (A : Finset (Fin q)) : A.card≤(tree_metric_hull G (A.image t)).card := by
    rw [←card_image_of_injective A t.injective]
    exact card_le_card (tree_metric_hull_extensive G _)
  have size := regular_size_unique d L.card _ _ d3 (kle L) (bal ▸ kle R) (cardeq L ln e.1) (bal ▸ cardeq R rn e.2)
  exact regular_balanced_edge_terminal_tag G ht d reg t leaf p c edge L R ln tot bal sep e.1 size S sn
