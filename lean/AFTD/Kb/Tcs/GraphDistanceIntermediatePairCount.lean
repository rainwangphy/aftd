import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphExistsGeodesicVertexFamily
import AFTD.Kb.Tcs.GraphGeodesicCommonNeighborAtMostThree
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# graph_distance_intermediate_pair_count

Topic: graphs   Node: 8ed7280b7f96

Provenance: helper lemma. Finite distance sequences at fixed order and size, https://arxiv.org/html/2411.13439v1, section 4; independent connected-set extension proof for OP-2435.

If a connected graph has a pair at distance above d, its ordered number of pairs at distances 2 through d is at least (d−1)(2n−d−2). Extend an isometric segment one neighboring vertex at a time.
-/

open Finset

private noncomputable def distanceLayerCount {V : Type*} (G : SimpleGraph V) (d : ℕ) (S : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0

private theorem distanceLayerInsert {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (S : Finset V) (x : V) (hx : x ∉ S) :
    distanceLayerCount G d (insert x S) = distanceLayerCount G d S +
      2*(S.filter fun y => 2 ≤ G.dist x y ∧ G.dist x y ≤ d).card := by
  classical
  unfold distanceLayerCount
  simp only [sum_insert hx,SimpleGraph.dist_self,show ¬2 ≤ 0 by decide,false_and,if_false,zero_add,
    sum_add_distrib]
  have hsym (y : V) : (if 2 ≤ G.dist y x ∧ G.dist y x ≤ d then 1 else 0 : ℕ) =
      (if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0) := by rw [SimpleGraph.dist_comm (G := G) (u := y) (v := x)]
  simp_rw [hsym]
  simp only [Finset.sum_boole,Nat.cast_id]
  omega

private theorem distanceLayerBase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ) (f : Fin (d+2) → V)
    (hgeo : ∀ i j, G.dist (f i) (f j) = Nat.dist i.val j.val) :
    let P := univ.image f
    P.card = d+2 ∧ (G.induce (P : Set V)).Connected ∧
      (d-1)*P.card ≤ distanceLayerCount G d P := by
  classical
  let P := univ.image f
  have hmem (i : Fin (d+2)) : f i ∈ P := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hi : Function.Injective f := by
    intro i j hh
    have h := hgeo i j
    rw [hh,SimpleGraph.dist_self] at h
    exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
  have hcard : P.card=d+2 := by simp [P,Finset.card_image_of_injective _ hi]
  let phi : SimpleGraph.pathGraph (d+2) →g G.induce (P : Set V) :=
    { toFun := fun i => ⟨f i,hmem i⟩
      map_rel' := by
        intro i j hij
        change G.Adj (f i) (f j)
        rw [← SimpleGraph.dist_eq_one_iff_adj,hgeo]
        rcases SimpleGraph.pathGraph_adj.mp hij with h|h <;> dsimp [Nat.dist] <;> omega }
  have hsur : Function.Surjective phi := by
    intro x
    obtain ⟨i,_,hi⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨hcard,SimpleGraph.Connected.map phi hsur (SimpleGraph.pathGraph_connected (d+1)),?_⟩
  have row (i : Fin (d+2)) :
      d-1 ≤ ∑ y ∈ P, if 2 ≤ G.dist (f i) y ∧ G.dist (f i) y ≤ d then 1 else 0 := by
    let n := d+2
    let pred : Fin n := ⟨if i.val=0 then d+1 else i.val-1,by dsimp only [n]; split_ifs <;> omega⟩
    let following : Fin n := ⟨if i.val=d+1 then 0 else i.val+1,by dsimp only [n]; split_ifs <;> omega⟩
    set good := fun j : Fin (d+2) => 2 ≤ Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ d
    have hsub : (univ.filter fun j => ¬good j) ⊆ {i,pred,following} := by
      intro j hj
      have hiBound := i.isLt
      have hjBound := j.isLt
      have h := (mem_filter.mp hj).2
      simp only [good,Nat.dist] at h
      simp only [mem_insert,mem_singleton,Fin.ext_iff,pred,following]
      split_ifs <;> omega
    have hsmall : ((univ : Finset (Fin (d+2))).filter fun j => ¬good j).card ≤ 3 := by
      apply (card_le_card hsub).trans
      exact Finset.card_le_three
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (d+2)))) good
    simp only [card_univ,Fintype.card_fin] at hsum
    dsimp only [P]
    rw [Finset.sum_image (by intro _ _ _ _ h; exact hi h)]
    simp_rw [hgeo]
    change d-1 ≤ ∑ j : Fin (d+2), if good j then 1 else 0
    rw [Finset.sum_boole]
    change d-1 ≤ (univ.filter good).card
    omega
  have hrow (x : V) (hx : x∈P) :
      d-1 ≤ ∑ y ∈ P, if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact row i
  have htot := Finset.sum_le_sum hrow
  change (d-1)*P.card ≤ distanceLayerCount G d P
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm P.card (d-1),distanceLayerCount] using htot

private theorem distanceLayerNewVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (d : ℕ) (f : Fin (d+2) → V)
    (hgeo : ∀ i j, G.dist (f i) (f j) = Nat.dist i.val j.val)
    (S : Finset V) (hp : univ.image f ⊆ S) (hconn : (G.induce (S : Set V)).Connected)
    (x u : V) (hx : x ∉ S) (hu : u∈S) (hadj : G.Adj x u) :
    d-1 ≤ (S.filter fun y => 2 ≤ G.dist x y ∧ G.dist x y ≤ d).card := by
  classical
  let good := S.filter fun y => 2 ≤ G.dist x y ∧ G.dist x y ≤ d
  change d-1 ≤ good.card
  by_cases far : ∃ v∈S, d ≤ G.dist x v
  · obtain ⟨v,hv,hfar⟩ := far
    have hsub : Icc 2 d ⊆ good.image (G.dist x) := by
      intro k hk
      obtain ⟨hmin,hmax⟩ := mem_Icc.mp hk
      let P : Set (S : Set V) := {w | G.dist x w.val < k}
      let a : (S : Set V) := ⟨u,hu⟩
      let b : (S : Set V) := ⟨v,hv⟩
      obtain ⟨w⟩ := hconn a b
      have ha : a ∈ P := by change G.dist x u < k; rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; omega
      have hb : b ∉ P := by change ¬ G.dist x v < k; omega
      obtain ⟨e,_,h1,h2⟩ := w.exists_boundary_dart P ha hb
      have ha' : G.dist x e.fst.val < k := h1
      have hb' : ¬ G.dist x e.snd.val < k := h2
      have he : G.Adj e.fst.val e.snd.val := e.adj
      have hh := hc.dist_triangle (u := x) (v := e.fst.val) (w := e.snd.val)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at hh
      have heq : G.dist x e.snd.val = k := by omega
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨e.snd.property,by rw [heq]; exact ⟨hmin,hmax⟩⟩,heq⟩
    have h := (card_le_card hsub).trans (Finset.card_image_le)
    rw [Nat.card_Icc] at h
    omega
  · push_neg at far
    let I := (univ : Finset (Fin (d+2))).filter fun i => ¬G.Adj x (f i)
    have hthree := graph_geodesic_common_neighbor_at_most_three G (d+1) f hgeo x
    have hall := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (d+2)))) (fun i => G.Adj x (f i))
    simp only [card_univ,Fintype.card_fin] at hall
    let J := (univ : Finset (Fin (d+2))).filter fun i => G.Adj x (f i)
    have hJ : J.card≤3 := hthree
    have hIJ : J.card+I.card=d+2 := hall
    have hI : d-1 ≤ I.card := by omega
    have hi : Function.Injective f := by
      intro i j hf
      have h := hgeo i j
      rw [hf,SimpleGraph.dist_self] at h
      exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
    have hsub : I.image f ⊆ good := by
      intro v hv
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hv
      have hm : f i ∈ S := hp (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      have hne : x ≠ f i := fun he => hx (he.symm ▸ hm)
      have hnear := hc.one_lt_dist_of_ne_of_not_adj hne (mem_filter.mp hi').2
      exact mem_filter.mpr ⟨hm,hnear, (far _ hm).le⟩
    have h := card_le_card hsub
    rw [card_image_of_injective _ hi] at h
    omega

theorem graph_distance_intermediate_pair_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (d : ℕ)
    (hd : 1 ≤ d) (hfar : ∃ x y, d < G.dist x y) :
    2*(d-1)*Fintype.card V ≤
      (∑ x : V, ∑ y : V, if 2 ≤ G.dist x y ∧ G.dist x y ≤ d then 1 else 0) + (d-1)*(d+2) := by
  classical
  obtain ⟨x,y,hxy⟩ := hfar
  obtain ⟨v,_,_,his⟩ := simple_graph_exists_geodesic_vertex_family G (rfl : G.dist x y = _) (hc x y)
  let f := fun i : Fin (d+2) => v i.val
  have hg (i j : Fin (d+2)) : G.dist (f i) (f j) = Nat.dist i.val j.val :=
    his _ _ (by have := i.isLt; omega) (by have := j.isLt; omega)
  let P := univ.image f
  obtain ⟨hpc,hcon,hbase⟩ := distanceLayerBase G d f hg
  let ok := fun (S : Finset V) => P ⊆ S ∧ (G.induce (S : Set V)).Connected ∧
    2*(d-1)*S.card ≤ distanceLayerCount G d S+(d-1)*(d+2)
  have hP : ok P := by
    refine ⟨fun _ h => h,hcon,?_⟩
    change (d-1)*(univ.image f).card ≤ _ at hbase
    change 2*(d-1)*(univ.image f).card ≤ _
    rw [hpc] at hbase ⊢
    dsimp only [P]; nlinarith only [hbase]
  have growth (S : Finset V) (hs : ok S) (hne : S ≠ univ) : ∃ w∉S, ok (insert w S) := by
    obtain ⟨hPS,hscon,hbound⟩ := hs
    obtain ⟨z,hz⟩ : ∃ z, z ∉ S := by
      by_contra! hall
      exact hne (Finset.eq_univ_of_forall hall)
    have hh : f 0 ∈ S := hPS (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
    obtain ⟨walk⟩ := hc (f 0) z
    obtain ⟨e,_,hu,hw⟩ := walk.exists_boundary_dart (S : Set V) hh hz
    have he := e.adj
    have hnew := distanceLayerNewVertex G hc d f hg S hPS hscon e.snd e.fst hw hu he.symm
    refine ⟨e.snd,hw, hPS.trans (subset_insert _ _), ?_, ?_⟩
    · have hc1 := SimpleGraph.induce_pair_connected_of_adj he
      have hj := SimpleGraph.induce_union_connected hscon.preconnected hc1.preconnected ⟨e.fst,hu,by simp⟩
      have hs' : ((insert e.snd S : Finset V) : Set V) = (S : Set V) ∪ {e.fst,e.snd} := by
        ext w; simp only [Finset.coe_insert,Set.mem_insert_iff,Set.mem_union,Set.mem_singleton_iff]
        constructor
        · rintro (rfl|h)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h
        · rintro (h|rfl|rfl)
          · exact Or.inr h
          · exact Or.inr hu
          · exact Or.inl rfl
      rwa [hs']
    · rw [card_insert_of_notMem hw,distanceLayerInsert G d S e.snd hw]
      nlinarith only [hbound,hnew]
  have finish (k : ℕ) : ∀ S : Finset V, Fintype.card V-S.card=k → ok S → ok univ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hk hs
      by_cases he : S=univ
      · simpa [he] using hs
      · obtain ⟨w,hw,hi⟩ := growth S hs he
        have hh := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr he)
        rw [card_univ] at hh
        have hless : Fintype.card V-(insert w S).card < k := by
          rw [card_insert_of_notMem hw]; omega
        exact ih _ hless (insert w S) rfl hi
  have hf := (finish _ P rfl hP).2.2
  simpa only [distanceLayerCount,card_univ] using hf
