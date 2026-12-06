import AFTD.Prelude
import AFTD.Kb.Tcs.RootedSpanPolynomialArbitraryStemPrime
import AFTD.Kb.Tcs.ArbitraryCoreTerminalPaintRootedReconstruction
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.ReducedCorePlantedMarkedTipOrbitRank
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# arbitrary_core_planted_tip_incidence_rank

Topic: graphs   Node: 4b4aafe7c439

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For a fixed edge of any finite unit tree, including arbitrary chains of degree-two vertices, the planted terminal-subset incidence polynomial separates invariant signed tip weights on its forward side.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace UnaryTipDescent
variable {v q : ℕ}
noncomputable abbrev branch₂ {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v) := TerminalPaint.branchCode G t a 2

structure State (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) where
  parent : Fin v
  hub : Fin v
  edge : G.Adj parent hub
  mark : Fin q
  inside : t mark∈side G parent hub

def emptyMap : Fin 0 → Fin v := Fin.elim0
def onlyMap (x : Fin v) : Fin 1 → Fin v := fun _ => x

noncomputable def plain (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (s : State G t) :=
  branch₂ G t emptyMap s.parent s.hub

noncomputable def changed (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (s : State G t) :=
  branch₂ G t (onlyMap (t s.mark)) s.parent s.hub

noncomputable def size (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (s : State G t) := (side G s.parent s.hub).card

private theorem tip_side' (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {c p : Fin v} (e : G.Adj c p) (leaf : G.degree p=1) : side G c p={p} := by
  have sz := card_erase_of_mem ((G.mem_neighborFinset p c).mpr e.symm)
  rw [card_neighborFinset_eq_degree,leaf] at sz
  have empty : (G.neighborFinset p).erase c=∅ := card_eq_zero.mp (by omega)
  simpa only [empty,biUnion_empty,insert_empty_eq] using children_partition G ht e

theorem labels_children (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    {c p : Fin v} (e : G.Adj c p) (np : G.degree p≠1) : labels t (side G c p) =
    ((G.neighborFinset p).erase c).biUnion (fun u => labels t (side G p u)) := by
  rw [children_partition G ht e]
  ext i
  simp only [labels,mem_filter,mem_univ,true_and,mem_insert,mem_biUnion]
  have ne : t i≠p := fun h => np ((hd p).mpr ⟨i,h⟩)
  simp [ne]

private theorem pick (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (s : State G t) (h : G.degree s.hub≠1) :
    ∃ u∈(G.neighborFinset s.hub).erase s.parent,t s.mark∈side G s.hub u := by
  have mem : s.mark∈labels t (side G s.parent s.hub) := mem_filter.mpr ⟨mem_univ _,s.inside⟩
  rw [labels_children G ht t hd s.edge h] at mem
  obtain ⟨u,hu,hh⟩ := mem_biUnion.mp mem
  exact ⟨u,hu,(mem_filter.mp hh).2⟩

noncomputable def step (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (s : State G t) : State G t :=
  if h : G.degree s.hub≠1 then
    let w:=pick G ht t hd s h
    ⟨s.hub,w.choose,(G.mem_neighborFinset ..).mp (mem_erase.mp w.choose_spec.1).2,s.mark,w.choose_spec.2⟩
  else s

private theorem leaf_label (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (s : State G t) :
    G.degree s.hub=1 ↔ (plain G t s).leadingCoeff.natDegree=2 := by
  change _ ↔ (TerminalPaint.branchCode G t emptyMap 2 s.parent s.hub).leadingCoeff.natDegree=2
  rw [TerminalPaint.top_measure G ht t hd emptyMap 2 s.edge,natDegree_X_pow,TerminalPaint.tip_eq_hull G ht t hd s.edge,
    ←TerminalPaint.card_one (TerminalPaint.root_mem G t s.parent s.hub)]
  simp only [charge,Finset.univ_eq_empty,filter_empty,card_empty,add_zero]
  omega

private theorem trim (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {c p u : Fin v} (e : G.Adj c p) (hu : u∈(G.neighborFinset p).erase c) :
    (side G p u).card<(side G c p).card := by
  apply card_lt_card
  apply ssubset_of_subset_of_ne
  · rw [children_partition G ht e]
    exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hx⟩)
  · intro eq
    have hp := eq ▸ top_mem G e
    simpa [mem_side] using hp

theorem descends (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (s : State G t)
    (h : G.degree s.hub≠1) : size G t (step G ht t hd s)<size G t s := by
  simp only [size,step,dif_pos h]
  exact trim G ht s.edge (pick G ht t hd s h).choose_spec.1

private theorem off (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {p u x : Fin v} (e : G.Adj p u) (away : x∉side G p u) :
    branch₂ G t (onlyMap x) p u=branch₂ G t emptyMap p u := by
  unfold branch₂ TerminalPaint.branchCode PlantedSpan.code poly
  congr 1
  apply sum_congr rfl
  intro T h
  have inc : insert u (T.image t)⊆side G p u := by
    apply insert_subset (top_mem G e)
    rintro _ hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ((mem_subs.mp h).2 hi)).2
  have miss : x∉rootHull G u (T.image t) := fun hx => away (ReducedSide.hull_inside G ht e inc hx)
  simp [charge,onlyMap,emptyMap,miss]

theorem terminal_value (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (s : State G t) (h : G.degree s.hub=1) :
    changed G t s-plain G t s=term 1 3-term 1 2 := by
  have eq := tip_side' G ht s.edge h
  have site := s.inside
  rw [eq,mem_singleton] at site
  have lab : labels t (side G s.parent s.hub)={s.mark} := by
    ext i; simp only [labels,mem_filter,mem_univ,true_and,eq,mem_singleton]; rw [←site,t.injective.eq_iff]
  have subs_ : subs ({s.mark} : Finset (Fin q))={{s.mark}}  := by
    ext S
    rw [mem_singleton,mem_subs]
    constructor
    · rintro ⟨ne,inc⟩
      exact eq_of_subset_of_card_le inc (by simpa using ne.card_pos)
    · rintro rfl; exact ⟨singleton_nonempty _,Subset.rfl⟩
  have rH : rootHull G s.hub (({s.mark} : Finset (Fin q)).image t)={s.hub} := by
    rw [image_singleton,site]
    unfold rootHull
    rw [insert_eq_of_mem (mem_singleton_self _)]
    ext y
    simp only [tree_metric_hull_mem,mem_singleton,exists_eq_left,SimpleGraph.dist_self]
    exact ⟨fun h => (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist s.hub y=0)).symm,fun h => by subst y; simp⟩
  simp only [changed,plain,branch₂,TerminalPaint.branchCode,PlantedSpan.code,poly,lab,subs_,sum_singleton,card_singleton,rH]
  simp [charge,emptyMap,onlyMap,site]

theorem child_response (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (s : State G t)
    (non : G.degree s.hub≠1) :
    let next:=step G ht t hd s
    (changed G t s-plain G t s)*plain G t next =
      (plain G t s-1+term 0 2)*(changed G t next-plain G t next) := by
  classical
  let N:=(G.neighborFinset s.hub).erase s.parent
  let u:=(pick G ht t hd s non).choose
  have hu : u∈N := (pick G ht t hd s non).choose_spec.1
  have contains : t s.mark∈side G s.hub u := (pick G ht t hd s non).choose_spec.2
  have adj (w) (hw : w∈N) := (G.mem_neighborFinset s.hub w).mp (mem_erase.mp hw).2
  let Q (pnt : Fin 0 → Fin v) (j : Fin v):=branch₂ G t pnt s.hub j
  let H (j : Fin v):=branch₂ G t (onlyMap (t s.mark)) s.hub j
  have common : ∏ j∈N.erase u,H j=∏ j∈N.erase u,Q emptyMap j := by
    apply prod_congr rfl
    intro j hj
    have dj := child_disjoint G ht (adj j (mem_of_mem_erase hj)) (adj u hu) (ne_of_mem_erase hj)
    exact off G ht t (adj j (mem_of_mem_erase hj)) (fun in_ => Finset.disjoint_left.mp dj in_ contains)
  have split {m} (a : Fin m → Fin v) : branch₂ G t a s.parent s.hub=
      1+term 0 (charge a 2 {s.hub})*((∏ j∈N,branch₂ G t a s.hub j)-1) := by
    unfold branch₂ TerminalPaint.branchCode PlantedSpan.code
    rw [labels_children G ht t hd s.edge non,rooted_terminal_forest_product G ht t a 2 s.hub N (erase_subset ..)]
    rfl
  have distance : t s.mark ≠ s.hub := fun eq => non ((hd _).mpr ⟨s.mark,eq⟩)
  have e₁ := split (onlyMap (t s.mark))
  have e₀ := split (emptyMap : Fin 0 → Fin v)
  change _=1+term 0 _*((∏ j∈N,H j)-1) at e₁
  change _=1+term 0 _*((∏ j∈N,Q emptyMap j)-1) at e₀
  simp only [charge,onlyMap,mem_singleton,distance,filter_false,card_empty,card_singleton,mul_one,
    add_zero,Finset.univ_eq_empty,Finset.filter_empty] at e₁ e₀
  rw [←mul_prod_erase N H hu,common] at e₁
  rw [←mul_prod_erase N (Q emptyMap) hu] at e₀
  change (changed G t s-plain G t s)*plain G t (step G ht t hd s)=_
  have eq1 : plain G t (step G ht t hd s)=Q emptyMap u := by simp only [plain,step,dif_pos non,u,Q]
  have eq2 : changed G t (step G ht t hd s)=H u := by simp only [changed,step,dif_pos non,u,H]
  rw [eq1,eq2]
  dsimp only [changed,plain]
  rw [e₁,e₀]
  ring

end UnaryTipDescent
namespace UnaryTipDescent
variable {v q : ℕ}

private theorem delta_one : term 1 3-term 1 2≠0 := by
  intro h
  have e := congrArg (fun p : Code => (p.eval (Polynomial.C 2)).eval 2) h
  norm_num [term] at e

set_option maxHeartbeats 600000 in
theorem class_sums (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    {I : Type*} [DecidableEq I] (U : Finset I) (w : I → State G t) (b : I → ℚ[X]) (base : Code)
    (same : ∀ i∈U,plain G t (w i)=base)
    (hz : ∑ i∈U,Polynomial.C (b i)*(changed G t (w i)-plain G t (w i))=0) (y : Code) :
    ∑ i∈U.filter (fun i => changed G t (w i)-plain G t (w i)=y),b i=0 := by
  let d (s : State G t):=changed G t s-plain G t s
  have norm (s : State G t) : (plain G t s).eval 1=1 := PlantedSpan.eval_one ..
  have norm' (s : State G t) : (changed G t s).eval 1=1 := PlantedSpan.eval_one ..
  apply RootMarkedDescent.descent U b (plain G t) d (step G ht t hd) (size G t)
    (fun Q => Q.leadingCoeff.natDegree=2) (fun Q => Q-1+term 0 2) _ norm _ _ _ _ _ _ w base v _ same hz y
  · exact fun s => rooted_span_polynomial_arbitrary_stem_prime G ht t emptyMap 2 (by decide) s.hub _ (side_nonempty G ht t hd s.edge)
  · intro s; simp [d,norm,norm']
  · intro s
    have eq : (changed G t s).natDegree=(plain G t s).natDegree := by simp [changed,plain,branch₂,TerminalPaint.branchCode,PlantedSpan.degree]
    exact (natDegree_sub_le ..).trans (max_le eq.le (le_refl _))
  · intro s terminal
    have hs := (leaf_label G ht t hd s).mpr terminal
    have one : d s=term 1 3-term 1 2 := terminal_value G ht t s hs
    refine ⟨one ▸ delta_one,fun r hh => ?_⟩
    have rt : (plain G t r).leadingCoeff.natDegree=2 := by rw [hh]; exact terminal
    have hr := (leaf_label G ht t hd r).mpr rt
    exact (terminal_value G ht t r hr).trans one.symm
  · intro s notip; exact descends G ht t hd s (fun h => notip ((leaf_label G ht t hd s).mp h))
  · intro s notip; exact child_response G ht t hd s (fun h => notip ((leaf_label G ht t hd s).mp h))
  · intro s _
    have pos := card_pos.mpr (side_nonempty G ht t hd s.edge)
    have degree : (plain G t s).natDegree=(labels t (side G s.parent s.hub)).card := PlantedSpan.degree ..
    intro z
    have eq : plain G t s=1-term 0 2 := by linear_combination z
    have eqdeg := congrArg natDegree eq
    have zz : (1-term 0 2 : Code).natDegree=0 := by
      have hc : (1-term 0 2 : Code)=Polynomial.C (1-X^2) := by simp [term]
      rw [hc,natDegree_C]
    omega
  · intro i _; simpa only [size,Fintype.card_fin] using (card_le_univ (side G (w i).parent (w i).hub))

set_option maxHeartbeats 550000 in
theorem perturbed_rank (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (c p : Fin v) (edge : G.Adj c p) (b : Fin q → ℚ)
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : ∑ i∈labels t (side G c p),Polynomial.C (Polynomial.C (b i))*
        (branch₂ G t (onlyMap (t i)) c p-branch₂ G t emptyMap c p)=0) :
    ∀ i∈labels t (side G c p),b i=0 := by
  classical
  let L:=labels t (side G c p)
  let base:=branch₂ G t emptyMap c p
  let value (i : Fin q):=branch₂ G t (onlyMap (t i)) c p-base
  let witness:=(side_nonempty G ht t hd edge).choose
  have inW : t witness∈side G c p := (mem_filter.mp (side_nonempty G ht t hd edge).choose_spec).2
  let w (i : Fin q) : State G t := if hi : i∈L then ⟨c,p,edge,i,(mem_filter.mp hi).2⟩ else ⟨c,p,edge,witness,inW⟩
  have bl (i) (hi : i∈L) : plain G t (w i)=base := by simp [plain,w,hi,base]
  have val (i) (hi : i∈L) : changed G t (w i)-plain G t (w i)=value i := by simp [changed,plain,w,hi,value,base]
  have h : ∑ i∈L,Polynomial.C (Polynomial.C (b i))*(changed G t (w i)-plain G t (w i))=0 := by
    calc
      _=∑ i∈L,Polynomial.C (Polynomial.C (b i))*value i := sum_congr rfl (fun i hi => by rw [val i hi])
      _=0 := zero_
  have invar (i j : Fin q) (hi : i∈L) (hj : j∈L) (eq : value i=value j) : b i=b j := by
    have left' : branch₂ G t (onlyMap (t i)) c p=branch₂ G t (onlyMap (t j)) c p := sub_left_inj.mp eq
    have out (k : Fin q) (inside : k∈L) : t k∉side G p c := by
      rw [←side_compl G ht edge,mem_compl]
      exact not_not.mpr (mem_filter.mp inside).2
    have right' := (off G ht t edge.symm (out i hi)).trans (off G ht t edge.symm (out j hj)).symm
    obtain ⟨e,f,hf⟩ := arbitrary_core_terminal_paint_rooted_reconstruction G ht t hd (onlyMap (t i)) (onlyMap (t j)) (fun _ => (hd _).mpr ⟨i,rfl⟩) (fun _ => (hd _).mpr ⟨j,rfl⟩) 2 (by decide) p c p c edge edge
      (add_left_cancel left') (add_left_cancel right')
    exact invariant e i j (hf 0).symm
  intro j hj
  let S:=L.filter (fun i => value i=value j)
  have eq : S=L.filter (fun i => changed G t (w i)-plain G t (w i)=value j) := by
    apply filter_congr
    intro i hi; rw [val i hi]
  have sums := class_sums G ht t hd L w (fun i => Polynomial.C (b i)) base bl h (value j)
  rw [←eq,←map_sum,Polynomial.C_eq_zero] at sums
  have e : (∑ i∈S,b i)=S.card • b j := by
    rw [←sum_const]
    exact sum_congr rfl (fun i hi => invar i j (mem_filter.mp hi).1 hj (mem_filter.mp hi).2)
  have pos : 0<S.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  rw [e,nsmul_eq_mul] at sums
  exact (mul_eq_zero.mp sums).resolve_left (by exact_mod_cast pos.ne')

end UnaryTipDescent

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace AllTipIncidence
open TipIncidence

private theorem terminal_mem {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    {c p : Fin v} (edge : G.Adj c p) {U : Finset (Fin q)} (hU : U∈subs (labels t (side G c p)))
    (i : Fin q) : t i∈rootHull G p (U.image t) ↔ i∈U := by
  rw [rootHull,tree_metric_hull_terminal_iff ht _ ((hd _).mpr ⟨i,rfl⟩),mem_insert]
  have im : t i∈U.image t ↔ i∈U := t.injective.mem_finset_image
  rw [im]
  apply or_iff_right_of_imp
  intro eq
  have leaf := (hd p).mpr ⟨i,eq⟩
  have sz := card_erase_of_mem ((G.mem_neighborFinset p c).mpr edge.symm)
  rw [card_neighborFinset_eq_degree,leaf] at sz
  have empty : (G.neighborFinset p).erase c=∅ := card_eq_zero.mp (by omega)
  have side' : side G c p={p} := by simpa only [empty,biUnion_empty,insert_empty_eq] using children_partition G ht edge
  obtain ⟨j,hj⟩ := (mem_subs.mp hU).1
  have inside := (mem_filter.mp ((mem_subs.mp hU).2 hj)).2
  rw [side',mem_singleton] at inside
  rwa [t.injective (eq.trans inside.symm)]

private theorem term_perturb (n d : ℕ) (h : 0<n) :
    term n (d+1)-term n d=(Polynomial.X-1)*Polynomial.C (Polynomial.X-1)*(term (n-1) d) := by
  conv_lhs => rw [show n=n-1+1 by omega]
  simp only [term,pow_succ,Polynomial.C_mul,map_sub,map_one]
  ring

theorem response {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) {c p : Fin v} (edge : G.Adj c p)
    (b : Fin q → ℚ) :
    (∑ i∈labels t (side G c p),liftQ (b i)*
      (UnaryTipDescent.branch₂ G t (UnaryTipDescent.onlyMap (t i)) c p-UnaryTipDescent.branch₂ G t UnaryTipDescent.emptyMap c p))=
     ((Polynomial.X-1)*Polynomial.C (Polynomial.X-1))*
       marked (labels t (side G c p)) (fun U => 2*(rootHull G p (U.image t)).card) b := by
  classical
  let L:=labels t (side G c p)
  let H (U : Finset (Fin q)):=rootHull G p (U.image t)
  let F : Code := (Polynomial.X-1)*Polynomial.C (Polynomial.X-1)
  let val (U : Finset (Fin q)):=term (U.card-1) (2*(H U).card)
  have diff (i) (U) (hU : U∈subs L) :
      term U.card (charge (UnaryTipDescent.onlyMap (t i)) 2 (H U))-
        term U.card (charge (UnaryTipDescent.emptyMap : Fin 0 → Fin v) 2 (H U))=
      if i∈U then F*val U else 0 := by
    have iff_ := terminal_mem G ht t hd edge hU i
    change t i∈H U ↔ i∈U at iff_
    by_cases hi : i∈U
    · have inside := iff_.mpr hi
      simp only [charge,UnaryTipDescent.onlyMap,UnaryTipDescent.emptyMap,inside,filter_true_of_mem,
        card_univ,Fintype.card_fin,one_mul,add_zero,hi,if_true]
      simpa [charge,UnaryTipDescent.onlyMap,UnaryTipDescent.emptyMap,inside,F,val] using
        term_perturb U.card (2*(H U).card) (card_pos.mpr (mem_subs.mp hU).1)
    · have out := mt iff_.mp hi
      simp [charge,UnaryTipDescent.onlyMap,UnaryTipDescent.emptyMap,out,hi]
  have each (i) : UnaryTipDescent.branch₂ G t (UnaryTipDescent.onlyMap (t i)) c p-UnaryTipDescent.branch₂ G t UnaryTipDescent.emptyMap c p=
      ∑ U∈subs L,if i∈U then F*val U else 0 := by
    unfold UnaryTipDescent.branch₂ TerminalPaint.branchCode PlantedSpan.code poly
    rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
    exact sum_congr rfl (diff i)
  simp_rw [each,mul_sum]
  rw [sum_comm]
  change _=F*∑ U∈subs L,liftQ (∑ i∈U,b i)*val U
  rw [mul_sum]
  apply sum_congr rfl
  intro U hu
  have sub := (mem_subs.mp hu).2
  have eq : L.filter (fun i => i∈U)=U := by ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)
  simp only [mul_ite,mul_zero,←sum_filter,L] at *
  change (∑ i∈L.filter (fun i => i∈U),liftQ (b i)*(F*val U))=_
  rw [eq,←sum_mul]
  simp only [liftQ,map_sum]
  ring

private noncomputable def double : ℚ[X] →+* ℚ[X] := eval₂RingHom Polynomial.C (X^2)
private theorem scale_term (n d : ℕ) : (term n d).map double=term n (2*d) := by
  simp [term,double,pow_mul]
private theorem scale_marked {I : Type*} [DecidableEq I] (L : Finset I) (f : Finset I → ℕ) (b : I → ℚ) :
    (marked L f b).map double=marked L (fun U => 2*f U) b := by
  simp only [marked,Polynomial.map_sum,Polynomial.map_mul,scale_term]
  have lift (r : ℚ) : (liftQ r).map double=liftQ r := by simp [liftQ,double]
  simp only [lift]
end AllTipIncidence

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint TipIncidence AllTipIncidence in
theorem arbitrary_core_planted_tip_incidence_rank {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (c p : Fin v) (edge : G.Adj c p) (b : Fin q → ℚ)
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : marked (labels t (side G c p)) (fun U => (rootHull G p (U.image t)).card) b=0) :
    ∀ i∈labels t (side G c p),b i=0 := by
  apply UnaryTipDescent.perturbed_rank G ht t hd c p edge b invariant
  change (∑ i∈_,liftQ (b i)*_)=0
  rw [AllTipIncidence.response G ht t hd edge b,←AllTipIncidence.scale_marked,zero_,Polynomial.map_zero,mul_zero]
