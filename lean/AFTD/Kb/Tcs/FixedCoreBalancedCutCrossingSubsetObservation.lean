import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCentroidDistanceMoment
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FiniteTwoTimeHullCutKernel

/-!
# fixed_core_balanced_cut_crossing_subset_observation

Topic: graphs   Node: ca0b41dabb30

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

At nearest-terminal distance one, the signed two-time growth counts identify the contribution from early terminal subsets meeting both sides of any balanced terminal edge. The edge may belong to a corridor of degree-two vertices; crossing pairs need not be identifiable by their distances.
-/

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck MedianCuts
namespace SideHistories
variable {v q : ℕ}
private theorem passes (G : SimpleGraph (Fin v)) (ht : G.IsTree) {r p y : Fin v}
    (ep : G.Adj y p) (hr : r∈side G y p) (u : Fin v) :
    y∈pathSet G r u ↔ u∈side G p y := by
  have rp:=(mem_side ..).mp hr
  have md : y∈pathSet G r u ↔ G.dist r y+G.dist y u=G.dist r u := by simp [pathSet]
  rw [md]
  by_cases h : u∈side G p y
  · have eq:=distance_across G ht ep hr h
    exact iff_of_true (by omega) h
  · have opp : u∈side G y p:=side_compl G ht ep.symm ▸ mem_compl.mpr h
    have du:=(mem_side ..).mp opp
    have tr:=ht.connected.dist_triangle (u:=r) (v:=p) (w:=u)
    rw [G.dist_comm (u:=u) (v:=p),G.dist_comm (u:=u) (v:=y)] at du
    exact iff_of_false (by omega) h

private theorem kept (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {d k u : ℕ} {z : History v q} (ez : z∈earlyHistories G t d k u) {y : Fin v} (fy : y∈freeSites G t z) :
    (avoids G t (t z.1.2) y).card=k+1+(HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) {y}).card := by
  classical
  obtain ⟨⟨x,i⟩,S⟩:=z
  let E:=insert i S
  let A:=avoids G t (t i) y
  have subS:=mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ez).2.2).1
  have no:y∉hullSet G t x i S:=(mem_sdiff.mp fy).2
  have nr:y≠t i:=by rintro rfl; apply no; apply mem_union_left; simp [pathSet]
  have es:E⊆A := by
    intro j hj
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hj with rfl|hs
    · intro hy; have h := (mem_filter.mp hy).2
      rw [SimpleGraph.dist_self] at h
      have h2:=G.dist_comm (u:=t j) (v:=y)
      have both : G.dist (t j) y=0:=by omega
      exact nr (ht.connected.dist_eq_zero_iff.mp both).symm
    · exact fun hp => no (mem_union_right _ (mem_biUnion.mpr ⟨j,hs,hp⟩))
  have eq : HullCut.allowed (freeLabels ((x,i),S)) (fun j => pathSet G (t i) (t j)) {y}=A\E := by
    ext j
    simp only [HullCut.allowed,freeLabels,A,E,avoids,mem_filter,mem_sdiff,mem_erase,mem_univ,and_true,true_and,mem_insert,
      Finset.disjoint_singleton_left]
    tauto
  rw [eq,card_sdiff_of_subset es]
  have ni : i∉S := fun hi => notMem_erase i univ (subS.1 hi)
  have ce : E.card=k+1 := (card_insert_of_notMem ni).trans (congrArg (fun n : ℕ => n+1) subS.2)
  have le:=card_le_card es
  change A.card=k+1+(A.card-E.card)
  omega


noncomputable def ports (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v) (z : History v q) (m : ℕ) :=
  univ.filter (fun e : Fin v × Fin v => G.Adj e.1 e.2 ∧ (labels t (side G e.1 e.2)).card=m ∧
    t z.1.2∈side G e.1 e.2 ∧ z.1.1∈side G e.1 e.2 ∧ z.2⊆labels t (side G e.1 e.2))

private theorem same_side (G : SimpleGraph (Fin v)) (ht : G.IsTree) {r p y : Fin v}
    (ep : G.Adj y p) (hr : r∈side G y p) (u : Fin v) :
    y∉pathSet G r u ↔ u∈side G y p := by
  rw [passes G ht ep hr,←side_compl G ht ep.symm,mem_compl]

private theorem no_hit (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (z : History v q) {y p : Fin v} (edge : G.Adj y p) (within : t z.1.2∈side G y p) :
    y∈freeSites G t z ↔ z.1.1∈side G y p ∧ z.2⊆labels t (side G y p) := by
  unfold freeSites hullSet
  simp only [mem_sdiff,mem_univ,true_and,mem_union,not_or,mem_biUnion,not_exists,not_and,
    same_side G ht edge within,Finset.subset_iff,labels,mem_filter,true_and]

theorem count (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {d k u : ℕ} {z : History v q} (hz : z∈earlyHistories G t d k u) (s : ℕ) :
    (ports G t z (k+1+s)).card=
    (((freeSites G t z).powersetCard 1).filter (fun D =>
       (HullCut.allowed (freeLabels z) (fun i => pathSet G (t z.1.2) (t i)) D).card=s)).card := by
  classical
  let K (y : Fin v):=(HullCut.allowed (freeLabels z) (fun i => pathSet G (t z.1.2) (t i)) {y}).card
  have side_eq {y p : Fin v} (ep : G.Adj y p) (hr : t z.1.2∈side G y p) :
      avoids G t (t z.1.2) y=labels t (side G y p) := by
    ext i; simp [avoids,labels,same_side G ht ep hr]
  apply card_bij (fun e _ => {e.1})
  · rintro ⟨y,p⟩ h
    obtain ⟨ep,sz,hr,hx,hS⟩:=(mem_filter.mp h).2
    have free:=(no_hit G ht t z ep hr).mpr ⟨hx,hS⟩
    have eq:=kept G ht t hz free
    rw [side_eq ep hr,sz] at eq
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr free,card_singleton _⟩,by omega⟩
  · rintro ⟨y,p⟩ a ⟨x,b⟩ a' h
    have yx:y=x:=by simpa using h
    subst x
    have aa:=(mem_filter.mp a).2; have bb:=(mem_filter.mp a').2
    by_contra ne
    have pb:p≠b:=fun eq => ne (eq ▸ rfl)
    exact Finset.disjoint_left.mp (child_disjoint G ht aa.1 bb.1 pb) aa.2.2.1 bb.2.2.1
  · intro D hd
    obtain ⟨sub,one⟩:=mem_powersetCard.mp (mem_filter.mp hd).1
    obtain ⟨y,rfl⟩:=card_eq_one.mp one
    have free:=sub (mem_singleton_self _)
    have ne:t z.1.2≠y:=by
      rintro eq; apply (mem_sdiff.mp free).2
      exact mem_union_left _ (by simp [pathSet,←eq])
    obtain ⟨p,ep,rd⟩:=lower_neighbor ht (t z.1.2) ne
    have hr:t z.1.2∈side G y p:=(mem_side ..).mpr rd.symm
    have val:=kept G ht t hz free
    rw [side_eq ep hr,(mem_filter.mp hd).2] at val
    exact ⟨(y,p),mem_filter.mpr ⟨mem_univ _,ep,val,hr,(no_hit G ht t z ep hr).mp free⟩,rfl⟩

theorem observation {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (d : ℕ) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x d k l u w : ℚ)=0)
    (k u s : ℕ) :
    ∑ z∈earlyHistories G t d k u,a z.1.1*((ports G t z (k+1+s)).card : ℚ)=0 := by
  have hist:=(fixed_core_nearest_suffix_cut_kernel G t d a).mp zero_ k u 1 s
  rw [←hist]; unfold cutRows; apply sum_congr rfl; intro z hz
  rw [count G ht t hz]
end SideHistories

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck SideHistories
namespace BalancedPorts
variable {v q : ℕ}
theorem compatible (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {c p : Fin v} (cp : G.Adj c p) (bal : (labels t (side G c p)).card=(labels t (side G p c)).card)
    {y b : Fin v} (yb : G.Adj y b) (sz : (labels t (side G y b)).card=(labels t (side G c p)).card) :
    labels t (side G y b)=labels t (side G c p) ∨ labels t (side G y b)=labels t (side G p c) := by
  classical
  let L:=labels t (side G c p); let R:=labels t (side G p c)
  have split_:Lᶜ=R:=labels_compl G ht t cp
  have away {x w : Fin v} (e : G.Adj x w) (out : c∉side G x w) (sz' : (labels t (side G x w)).card=L.card) :
      labels t (side G x w)=L ∨ labels t (side G x w)=R := by
    obtain ⟨u,eu,sub⟩:=contained_branch G ht e out
    by_cases eq:u=p
    · subst u
      exact Or.inl (eq_of_subset_of_card_le (fun i hi => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hi).2⟩) sz'.ge)
    · have dis:=child_disjoint G ht eu cp eq
      have inc : labels t (side G x w)⊆R:=by
        intro i hi; rw [←split_]
        exact mem_compl.mpr (fun m => Finset.disjoint_left.mp dis (sub (mem_filter.mp hi).2) (mem_filter.mp m).2)
      exact Or.inr (eq_of_subset_of_card_le inc (sz'.trans bal).ge)
  by_cases out:c∉side G y b
  · exact away yb out sz
  · have cm:c∈side G y b:=not_not.mp out
    have cc:c∉side G b y:=by rw [←side_compl G ht yb]; simpa using cm
    have sz' : (labels t (side G b y)).card=L.card := by
      rw [←labels_compl G ht t yb,card_compl,sz]
      have hh:=congrArg card split_
      rw [card_compl] at hh
      exact hh.trans bal.symm
    rcases away yb.symm cc sz' with e|e
    · right; rw [←labels_compl G ht t yb.symm,e,split_]
    · left; rw [←labels_compl G ht t yb.symm,e,←split_,compl_compl]

noncomputable def edges (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v) (L : Finset (Fin q)) :=
  univ.filter (fun e : Fin v × Fin v => G.Adj e.1 e.2 ∧ labels t (side G e.1 e.2)=L)

theorem reverse (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (L : Finset (Fin q)) :
    (edges G t L).card=(edges G t Lᶜ).card := by
  classical
  apply card_bij (fun e _ => e.swap)
  · rintro ⟨x,y⟩ h; obtain ⟨e,eq⟩:=(mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,e.symm,(labels_compl G ht t e).symm.trans (congrArg (fun S : Finset (Fin q) => Sᶜ) eq)⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨x,y⟩ h
    obtain ⟨e,eq⟩:=(mem_filter.mp h).2
    refine ⟨(y,x),mem_filter.mpr ⟨mem_univ _,e.symm,?_⟩,rfl⟩
    rw [←labels_compl G ht t e,eq,compl_compl]

private theorem neighbor_within (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (leaf : ∀ i,G.degree (t i)=1) {y b x : Fin v} (yb : G.Adj y b) {i : Fin q}
    (mem : t i∈side G y b) (sz : 2≤(labels t (side G y b)).card) (dist : G.dist x (t i)=1) :
    x∈side G y b := by
  classical
  have mi:i∈labels t (side G y b):=mem_filter.mpr ⟨mem_univ _,mem⟩
  obtain ⟨j,mj,ne⟩:=exists_mem_ne (s:=labels t (side G y b)) (a:=i) (by omega)
  have xedge:=dist_eq_one_iff_adj.mp dist
  apply ReducedSide.hull_inside G ht yb (S:={t i,t j}) (by
    apply insert_subset mem; exact singleton_subset_iff.mpr (mem_filter.mp mj).2)
  apply tree_metric_hull_mem.mpr
  exact ⟨t i,mem_insert_self ..,t j,mem_insert_of_mem (mem_singleton_self _),
    by rw [dist_eq_one_iff_adj.mpr xedge.symm,leaf_first_step_distance G ht.connected (t i) x (t j) (leaf i) xedge.symm (t.injective.ne ne.symm)]⟩

theorem tag (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hl : ∀ i,G.degree (t i)=1) {c p : Fin v} (cp : G.Adj c p)
    (bal : (labels t (side G c p)).card=(labels t (side G p c)).card) (many : 2≤(labels t (side G c p)).card)
    (z : History v q) (dist : G.dist z.1.1 (t z.1.2)=1) :
    (ports G t z (labels t (side G c p)).card).card=
      if insert z.1.2 z.2⊆labels t (side G c p) ∨ insert z.1.2 z.2⊆labels t (side G p c)
      then (edges G t (labels t (side G c p))).card else 0 := by
  classical
  let L:=labels t (side G c p); let R:=labels t (side G p c); let E:=insert z.1.2 z.2
  have cmp:Lᶜ=R:=labels_compl G ht t cp
  have dj:Disjoint L R:=cmp ▸ disjoint_compl_right
  have allowed (e : Fin v × Fin v) : e∈ports G t z L.card ↔
      (e∈edges G t L ∧ E⊆L) ∨ (e∈edges G t R ∧ E⊆R) := by
    obtain ⟨y,b⟩:=e
    constructor
    · intro he
      obtain ⟨ed,sz,mem,_,ss⟩:=(mem_filter.mp he).2
      have sub:E⊆labels t (side G y b):=insert_subset (mem_filter.mpr ⟨mem_univ _,mem⟩) ss
      rcases compatible G ht t cp bal ed sz with eq|eq
      · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,ed,eq⟩,sub.trans (le_of_eq eq)⟩
      · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,ed,eq⟩,sub.trans (le_of_eq eq)⟩
    · have use_ {S : Finset (Fin q)} (edge:(y,b)∈edges G t S) (sub:E⊆S) (sz:S.card=L.card) :
          (y,b)∈ports G t z L.card := by
        obtain ⟨e,eq⟩:=(mem_filter.mp edge).2
        have inc:E⊆labels t (side G y b):=eq ▸ sub
        have within:=(mem_filter.mp (inc (mem_insert_self ..))).2
        exact mem_filter.mpr ⟨mem_univ _,e,(congrArg card eq).trans sz,within,
          neighbor_within G ht t hl e within (by rw [eq,sz];exact many) dist,fun _ m => inc (mem_insert_of_mem m)⟩
      rintro (⟨e,s⟩|⟨e,s⟩)
      · exact use_ e s rfl
      · exact use_ e s bal.symm
  have cannot (l:E⊆L) (r:E⊆R) : False:=Finset.disjoint_left.mp dj (l (mem_insert_self ..)) (r (mem_insert_self ..))
  change _=if E⊆L ∨ E⊆R then _ else 0
  by_cases l:E⊆L
  · have r:¬E⊆R:=cannot l
    rw [if_pos (Or.inl l)]
    congr 1; ext e; simpa [l,r] using allowed e
  by_cases r:E⊆R
  · rw [if_pos (Or.inr r)]
    have eq:ports G t z L.card=edges G t R:=by ext e; simpa [l,r] using allowed e
    rw [eq,←cmp,←reverse G ht t L]
  · rw [if_neg (not_or.mpr ⟨l,r⟩)]
    apply card_eq_zero.mpr; ext e; simpa [l,r] using allowed e
end BalancedPorts

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck SideHistories BalancedPorts
namespace BalancedHistory
variable {v q : ℕ}
private theorem zeroth (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (d : ℕ) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(count G t x d k l u w : ℚ)=0) (k u : ℕ) :
    ∑ z∈earlyHistories G t d k u,a z.1.1=0 := by
  classical
  have eq:=((fixed_core_nearest_suffix_cut_kernel G t d a).mp zero_) k u 0 (q-(k+1))
  unfold cutRows at eq
  have cell (z : History v q) (ez : z∈earlyHistories G t d k u) : (freeLabels z).card=q-(k+1) := by
    have sub:=mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ez).2.2).1
    simp only [freeLabels,card_sdiff_of_subset sub.1,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,sub.2]
    omega
  have one (z : History v q) (ez : z∈earlyHistories G t d k u) : (((freeSites G t z).powersetCard 0).filter
      (fun D => (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) D).card=q-(k+1))).card=1 := by
    rw [powersetCard_zero]
    have hit : (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) ∅).card=q-(k+1) := by simp [HullCut.allowed,cell z ez]
    rw [filter_singleton]; simp [hit]
  rw [←eq]
  apply sum_congr rfl; intro z hz; rw [one z hz,Nat.cast_one,mul_one]


variable {v q : ℕ}
def mixed (L R T : Finset (Fin q)) : ℚ:=if T⊆L ∨ T⊆R then 0 else 1
end BalancedHistory

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck SideHistories BalancedPorts BalancedHistory in
theorem fixed_core_balanced_cut_crossing_subset_observation {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hl : ∀ i,G.degree (t i)=1) {c p : Fin v} (cp : G.Adj c p)
    (bal : (labels t (side G c p)).card=(labels t (side G p c)).card) (many : 2≤(labels t (side G c p)).card)
    (a : Fin v → ℚ) (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0)
    (k u : ℕ) : ∑ z∈earlyHistories G t 1 k u,a z.1.1*BalancedHistory.mixed (labels t (side G c p)) (labels t (side G p c)) (insert z.1.2 z.2)=0 := by
  classical
  let L:=labels t (side G c p); let R:=labels t (side G p c); let S:=earlyHistories G t 1 k u
  let E (z : History v q):=insert z.1.2 z.2
  let hit (z : History v q):=E z⊆L ∨ E z⊆R
  have total : ∑ z∈S,a z.1.1=0:=BalancedHistory.zeroth G t 1 a zero_ k u
  have mono : (∑ z∈S,if hit z then a z.1.1 else 0)=0 := by
    by_cases enough:k+1≤L.card
    · let D:=(edges G t L).card
      have pos:0<D:=card_pos.mpr ⟨(c,p),mem_filter.mpr ⟨mem_univ _,cp,rfl⟩⟩
      have obs:=SideHistories.observation G ht t 1 a zero_ k u (L.card-(k+1))
      rw [Nat.add_sub_of_le enough] at obs
      have cell (z) (hz:z∈S) : (if hit z then a z.1.1 else 0)*(D:ℚ)=a z.1.1*((ports G t z L.card).card:ℚ) := by
        have sz:=BalancedPorts.tag G ht t hl cp bal many z (mem_filter.mp hz).2.1
        change (ports G t z L.card).card=(if hit z then D else 0) at sz
        rw [sz]; by_cases h:hit z <;> simp [h]
      apply (mul_eq_zero.mp (show (∑ z∈S,if hit z then a z.1.1 else 0)*(D:ℚ)=0 by rw [sum_mul,sum_congr rfl cell];exact obs)).resolve_right (by exact_mod_cast pos.ne')
    · apply sum_eq_zero; intro z hz; apply if_neg; intro h
      obtain ⟨sub,sz⟩:=mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hz).2.2).1
      have no:z.1.2∉z.2:=fun m => notMem_erase _ _ (sub m)
      have card:(E z).card=k+1:=by dsimp only [E]; rw [card_insert_of_notMem no,sz]
      rcases h with h|h
      · exact enough (card ▸ card_le_card h)
      · have cb:R.card=L.card:=bal.symm
        exact enough (card ▸ cb ▸ card_le_card h)
  change (∑ z∈S,a z.1.1*mixed L R (E z))=0
  calc _=∑ z∈S,(a z.1.1-(if hit z then a z.1.1 else 0)) := by
          apply sum_congr rfl; intro z _; by_cases h:hit z
          · simp [mixed,show E z⊆L ∨ E z⊆R from h,h]
          · simp [mixed,show ¬(E z⊆L ∨ E z⊆R) from h,h]
       _=0 := by rw [sum_sub_distrib,total,mono,sub_zero]
