import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# reduced_core_planted_marked_tip_orbit_rank

Topic: graphs   Node: f0a99fe40691

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For any oriented edge on a known reduced tree, the differences in the planted polynomial obtained by adding one unit at one tip separate all invariant signed rational tip weights on the edge side.
-/

open Finset Polynomial SaturatedSide
namespace RootMarkedDescent

private theorem primes_eq {a b : Code} (pa : Prime a) (pb : Prime b) (ha : a.eval 1=1)
    (hb : b.eval 1=1) (dvd : a∣b) : a=b := by
  obtain ⟨u,hu⟩ := (pa.irreducible.dvd_irreducible_iff_associated pb.irreducible).mp dvd
  have h0 := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have he := congrArg (fun F : Code => F.eval 1) hu
  simp only [eval_mul,ha,hb,one_mul] at he
  rw [h0,eval_C] at he
  have one : (u : Code)=1 := h0.trans (by rw [he,C_1])
  rwa [one,mul_one] at hu

theorem classes {I : Type*} [DecidableEq I] (s : Finset I) (q d f : I → Code) (K : Code)
    (non : K≠0) (p : ∀ i∈s,Prime (q i)) (norm : ∀ i∈s,(q i).eval 1=1)
    (ev : ∀ i∈s,(d i).eval 1=0) (deg : ∀ i∈s,(d i).natDegree≤(q i).natDegree)
    (rec : ∀ i∈s,f i*q i=K*d i) (h : ∑ i∈s,f i=0) (Q : Code) :
    ∑ i∈s.filter (fun i => q i=Q),d i=0 := by
  classical
  let qs:=s.image q
  let group (x : Code):=∑ i∈s.filter (fun i => q i=x),d i
  let rest (x : Code):=∏ y∈qs.erase x,y
  have ps (x) (hx : x∈qs) : Prime x ∧ x.eval 1=1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨p i hi,norm i hi⟩
  by_cases mem : Q∈qs
  · have mult (i) (hi : i∈s) : f i*(∏ x∈qs,x)=K*(d i*rest (q i)) := by
      have pick := mul_prod_erase qs id (mem_image_of_mem q hi)
      change q i*rest (q i)=∏ x∈qs,x at pick
      rw [←pick,←mul_assoc,rec i hi,mul_assoc]
    have total : (∑ i∈s,d i*rest (q i))=0 := by
      apply (mul_eq_zero.mp (show K*_=0 by
        rw [mul_sum,←sum_congr rfl mult,←sum_mul,h,zero_mul])).resolve_left non
    have bins : ∑ x∈qs,group x*rest x=0 := by
      rw [←total]
      have eq (x) : group x*rest x=∑ i∈s.filter (fun i => q i=x),d i*rest (q i) := by
        dsimp only [group]
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      rw [sum_congr rfl (fun x _ => eq x)]
      exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem q hi) _
    have restDvd : Q ∣ ∑ x∈qs.erase Q,group x*rest x := by
      apply Finset.dvd_sum
      intro x hx
      apply dvd_mul_of_dvd_right
      exact dvd_prod_of_mem id (mem_erase.mpr ⟨(ne_of_mem_erase hx).symm,mem⟩)
    have divmul : Q∣group Q*rest Q := by
      have dv : Q ∣ ∑ x∈qs,group x*rest x := bins ▸ dvd_zero _
      rw [←add_sum_erase _ _ mem] at dv
      exact (dvd_add_left restDvd).mp dv
    have nd : ¬Q∣rest Q := by
      intro hh
      obtain ⟨x,hx,hdiv⟩ := (ps Q mem).1.exists_mem_finset_dvd hh
      have px:=ps x (mem_of_mem_erase hx)
      exact (ne_of_mem_erase hx) (primes_eq (ps Q mem).1 px.1 (ps Q mem).2 px.2 hdiv).symm
    obtain ⟨z,hz⟩ := ((ps Q mem).1.dvd_mul.mp divmul).resolve_right nd
    change group Q=0
    by_contra nz
    have zn : z≠0 := fun z0 => nz (by rw [hz,z0,mul_zero])
    have dg : (group Q).natDegree≤Q.natDegree := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [←(mem_filter.mp hi).2]
      exact deg i (mem_filter.mp hi).1
    rw [hz,natDegree_mul (ps Q mem).1.ne_zero zn] at dg
    have zc := eq_C_of_natDegree_eq_zero (p:=z) (by omega)
    have val : (group Q).eval 1=0 := by
      dsimp only [group]
      rw [eval_finsetSum]
      exact sum_eq_zero (fun i hi => ev i (mem_filter.mp hi).1)
    rw [hz,eval_mul,(ps Q mem).2,one_mul,zc,eval_C] at val
    exact zn (by rw [zc,val,map_zero])
  · have ee : s.filter (fun i => q i=Q)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi eq
      exact mem (eq ▸ mem_image_of_mem q hi)
    rw [ee,sum_empty]

/-- Compare singly marked planted polynomials by descending to the one child containing the mark. -/
theorem descent {I W : Type*} [DecidableEq I] (s : Finset I) (b : I → ℚ[X])
    (q d : W → Code) (step : W → W) (ht : W → ℕ) (terminal : Code → Prop)
    (K : Code → Code) (p : ∀ w,Prime (q w)) (norm : ∀ w,(q w).eval 1=1)
    (ev : ∀ w,(d w).eval 1=0) (deg : ∀ w,(d w).natDegree≤(q w).natDegree)
    (base : ∀ w,terminal (q w) → d w≠0 ∧ ∀ v,q v=q w → d v=d w)
    (down : ∀ w,¬terminal (q w) → ht (step w)<ht w)
    (rec : ∀ w,¬terminal (q w) → d w*q (step w)=K (q w)*d (step w))
    (nz : ∀ w,¬terminal (q w) → K (q w)≠0)
    (w : I → W) (Q : Code) (n : ℕ) (bound : ∀ i∈s,ht (w i)≤n) (same : ∀ i∈s,q (w i)=Q)
    (zero_ : ∑ i∈s,Polynomial.C (b i)*d (w i)=0) :
    ∀ y,∑ i∈s.filter (fun i => d (w i)=y),b i=0 := by
  classical
  intro y
  by_cases inhabited : s.Nonempty
  · obtain ⟨i₀,hi₀⟩ := inhabited
    by_cases t : terminal Q
    · obtain ⟨non,eq⟩ := base (w i₀) ((same _ hi₀) ▸ t)
      have all_ (i) (hi : i∈s) := eq (w i) ((same i hi).trans (same _ hi₀).symm)
      have wt : Polynomial.C (∑ i∈s,b i)*d (w i₀)=0 := by
        rw [map_sum,sum_mul,←zero_]
        exact sum_congr rfl (fun i hi => by rw [all_ i hi])
      have no := Polynomial.C_eq_zero.mp ((mul_eq_zero.mp wt).resolve_right non)
      by_cases v : d (w i₀)=y
      · rw [filter_eq_self.mpr (fun i hi => (all_ i hi).trans v),no]
      · rw [filter_eq_empty_iff.mpr (fun i hi eq' => v ((all_ i hi).symm.trans eq')),sum_empty]
    · let kids (i : I):=q (step (w i))
      let allQ:=s.image kids
      have nt (i) (hi : i∈s) : ¬terminal (q (w i)) := by rwa [same i hi]
      have next0 (z : Code) : ∑ i∈s.filter (fun i => kids i=z),Polynomial.C (b i)*d (step (w i))=0 := by
        apply classes s kids _ (fun i => Polynomial.C (b i)*d (w i)) (K Q)
        · exact same i₀ hi₀ ▸ nz (w i₀) (nt _ hi₀)
        · exact fun i _ => p _
        · exact fun i _ => norm _
        · intro i _; simp [ev]
        · intro i _; exact (natDegree_C_mul_le ..).trans (deg _)
        · intro i hi
          simp only [kids,mul_assoc,rec _ (nt i hi),same i hi]
          ring
        · exact zero_
      let chosen:=s.filter (fun i => d (w i)=y)
      have sum0 (z) (hz : z∈allQ) : ∑ i∈chosen.filter (fun i => kids i=z),b i=0 := by
        let child:=s.filter (fun i => kids i=z)
        let selected:=chosen.filter (fun i => kids i=z)
        by_cases ne : selected.Nonempty
        · obtain ⟨j,hj⟩ := ne
          obtain ⟨hjS,hjY⟩ := mem_filter.mp (mem_filter.mp hj).1
          have hjZ := (mem_filter.mp hj).2
          have inc (i) (hi : i∈child) := (mem_filter.mp hi).2
          have depth : n-1<n := by
            have hd := down (w j) (nt j hjS)
            have hb := bound j hjS
            omega
          have smaller (i) (hi : i∈child) : ht (step (w i))≤n-1 := by
            have hiS := (mem_filter.mp hi).1
            have hd := down (w i) (nt i hiS)
            have hb := bound i hiS
            omega
          have eqset : selected=child.filter (fun i => d (step (w i))=d (step (w j))) := by
            ext i
            simp only [selected,chosen,child,mem_filter]
            by_cases hi : i∈s
            · by_cases hZ : kids i=z
              · simp only [hi,hZ,true_and,and_true]
                have eI := rec (w i) (nt i hi)
                have eJ := rec (w j) (nt j hjS)
                change d (w i)*kids i=K (q (w i))*d (step (w i)) at eI
                change d (w j)*kids j=K (q (w j))*d (step (w j)) at eJ
                rw [hZ,same i hi] at eI
                rw [hjZ,same j hjS,hjY] at eJ
                have Kn : K Q≠0 := same j hjS ▸ nz _ (nt j hjS)
                have zn : z≠0 := hjZ ▸ (p (step (w j))).ne_zero
                exact ⟨fun eq => mul_left_cancel₀ Kn (eI.symm.trans (eq ▸ eJ)),
                  fun eq => mul_right_cancel₀ zn (eI.trans ((eq ▸ eJ).symm))⟩
              · simp [hi,hZ]
            · simp [hi]
          change ∑ i∈selected,b i=0
          rw [eqset]
          exact descent child b q d step ht terminal K p norm ev deg base down rec nz
            (fun i => step (w i)) z (n-1) smaller inc (next0 z) _
        · change ∑ i∈selected,b i=0
          rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      have sums := sum_fiberwise_of_maps_to (s:=chosen) (t:=allQ)
        (fun i hi => mem_image_of_mem kids (mem_filter.mp hi).1) b
      rw [←sums]
      exact sum_eq_zero sum0
  · rw [not_nonempty_iff_eq_empty.mp inhabited,filter_empty,sum_empty]
termination_by n

end RootMarkedDescent
open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace SingleTipPlanted
variable {v q : ℕ}
structure State (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) where
  parent : Fin v
  hub : Fin v
  edge : G.Adj parent hub
  mark : Fin q
  inside : t mark∈side G parent hub

def emptyMap : Fin 0 → Fin v := Fin.elim0
def onlyMap (x : Fin v) : Fin 1 → Fin v := fun _ => x

noncomputable def plain (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (s : State G t) :=
  branch G t emptyMap s.parent s.hub

noncomputable def changed (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (s : State G t) :=
  branch G t (onlyMap (t s.mark)) s.parent s.hub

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
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (red : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (s : State G t) : G.degree s.hub=1 ↔ (plain G t s).natDegree=1 := by
  change _ ↔ (PlantedSpan.code ..).natDegree=1
  rw [PlantedSpan.degree]
  constructor
  · intro h
    have hit := s.inside
    rw [tip_side' G ht s.edge h,mem_singleton] at hit
    have eq : labels t (side G s.parent s.hub)={s.mark} := by
      ext i; simp only [labels,mem_filter,mem_univ,true_and,tip_side' G ht s.edge h,mem_singleton]; rw [←hit,t.injective.eq_iff]
    rw [eq,card_singleton]
  · intro hs
    obtain ⟨i,hi⟩ := card_eq_one.mp hs
    have hp := top_mem G s.edge
    rw [←hull_side G ht red t hd s.edge,hi,image_singleton] at hp
    obtain ⟨x,hx,y,hy,eq⟩ := tree_metric_hull_mem.mp hp
    simp only [mem_singleton] at hx hy
    rw [hx,hy,SimpleGraph.dist_self] at eq
    exact (hd _).mpr ⟨i,ht.connected.dist_eq_zero_iff.mp (by omega)⟩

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
    branch G t (onlyMap x) p u=branch G t emptyMap p u := by
  unfold branch PlantedSpan.code poly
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
    changed G t s-plain G t s=term 1 2-term 1 1 := by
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
  simp only [changed,plain,branch,PlantedSpan.code,poly,lab,subs_,sum_singleton,card_singleton,rH]
  simp [charge,emptyMap,onlyMap,site]

theorem child_response (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (s : State G t)
    (non : G.degree s.hub≠1) :
    let next:=step G ht t hd s
    (changed G t s-plain G t s)*plain G t next =
      (plain G t s-1+term 0 1)*(changed G t next-plain G t next) := by
  classical
  let N:=(G.neighborFinset s.hub).erase s.parent
  let u:=(pick G ht t hd s non).choose
  have hu : u∈N := (pick G ht t hd s non).choose_spec.1
  have contains : t s.mark∈side G s.hub u := (pick G ht t hd s non).choose_spec.2
  have adj (w) (hw : w∈N) := (G.mem_neighborFinset s.hub w).mp (mem_erase.mp hw).2
  let Q (pnt : Fin 0 → Fin v) (j : Fin v):=branch G t pnt s.hub j
  let H (j : Fin v):=branch G t (onlyMap (t s.mark)) s.hub j
  have common : ∏ j∈N.erase u,H j=∏ j∈N.erase u,Q emptyMap j := by
    apply prod_congr rfl
    intro j hj
    have dj := child_disjoint G ht (adj j (mem_of_mem_erase hj)) (adj u hu) (ne_of_mem_erase hj)
    exact off G ht t (adj j (mem_of_mem_erase hj)) (fun in_ => disjoint_left.mp dj in_ contains)
  have split {m} (a : Fin m → Fin v) : branch G t a s.parent s.hub=
      1+term 0 (charge a 1 {s.hub})*((∏ j∈N,branch G t a s.hub j)-1) := by
    unfold branch PlantedSpan.code
    rw [labels_children G ht t hd s.edge non,rooted_terminal_forest_product G ht t a 1 s.hub N (erase_subset ..)]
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

end SingleTipPlanted
namespace SingleTipPlanted
variable {v q : ℕ}

private theorem delta_one : term 1 2-term 1 1≠0 := by
  intro h
  have e := congrArg (fun p : Code => (p.eval (Polynomial.C 2)).eval 2) h
  norm_num [term] at e

set_option maxHeartbeats 600000 in
theorem class_sums (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (red : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    {I : Type*} [DecidableEq I] (U : Finset I) (w : I → State G t) (b : I → ℚ[X]) (base : Code)
    (same : ∀ i∈U,plain G t (w i)=base)
    (hz : ∑ i∈U,Polynomial.C (b i)*(changed G t (w i)-plain G t (w i))=0) (y : Code) :
    ∑ i∈U.filter (fun i => changed G t (w i)-plain G t (w i)=y),b i=0 := by
  let d (s : State G t):=changed G t s-plain G t s
  have norm (s : State G t) : (plain G t s).eval 1=1 := PlantedSpan.eval_one ..
  have norm' (s : State G t) : (changed G t s).eval 1=1 := PlantedSpan.eval_one ..
  apply RootMarkedDescent.descent U b (plain G t) d (step G ht t hd) (size G t)
    (fun Q => Q.natDegree=1) (fun Q => Q-1+term 0 1) _ norm _ _ _ _ _ _ w base v _ same hz y
  · exact fun s => ReducedPaint.prime G ht t hd red emptyMap s.edge
  · intro s; simp [d,norm,norm']
  · intro s
    have eq : (changed G t s).natDegree=(plain G t s).natDegree := by simp [changed,plain,branch,PlantedSpan.degree]
    exact (natDegree_sub_le ..).trans (max_le eq.le (le_refl _))
  · intro s terminal
    have hs := (leaf_label G ht t hd red s).mpr terminal
    have one : d s=term 1 2-term 1 1 := terminal_value G ht t s hs
    refine ⟨one ▸ delta_one,fun r hh => ?_⟩
    have rt : (plain G t r).natDegree=1 := by rw [hh]; exact terminal
    have hr := (leaf_label G ht t hd red r).mpr rt
    exact (terminal_value G ht t r hr).trans one.symm
  · intro s notip; exact descends G ht t hd s (fun h => notip ((leaf_label G ht t hd red s).mp h))
  · intro s notip; exact child_response G ht t hd s (fun h => notip ((leaf_label G ht t hd red s).mp h))
  · intro s _
    have pos := card_pos.mpr (side_nonempty G ht t hd s.edge)
    have degree : (plain G t s).natDegree=(labels t (side G s.parent s.hub)).card := PlantedSpan.degree ..
    intro z
    have eq : plain G t s=1-term 0 1 := by linear_combination z
    have eqdeg := congrArg natDegree eq
    have zz : (1-term 0 1 : Code).natDegree=0 := by
      have hc : (1-term 0 1 : Code)=Polynomial.C (1-X) := by simp [term]
      rw [hc,natDegree_C]
    omega
  · intro i _; simpa only [size,Fintype.card_fin] using (card_le_univ (side G (w i).parent (w i).hub))
end SingleTipPlanted

set_option maxHeartbeats 550000 in
open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint SingleTipPlanted in
theorem reduced_core_planted_marked_tip_orbit_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (red : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (c p : Fin v) (edge : G.Adj c p) (b : Fin q → ℚ)
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : ∑ i∈labels t (side G c p),Polynomial.C (Polynomial.C (b i))*
        (branch G t (onlyMap (t i)) c p-branch G t emptyMap c p)=0) :
    ∀ i∈labels t (side G c p),b i=0 := by
  classical
  let L:=labels t (side G c p)
  let base:=branch G t emptyMap c p
  let value (i : Fin q):=branch G t (onlyMap (t i)) c p-base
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
    have left' : branch G t (onlyMap (t i)) c p=branch G t (onlyMap (t j)) c p := sub_left_inj.mp eq
    have out (k : Fin q) (inside : k∈L) : t k∉side G p c := by
      rw [←side_compl G ht edge,mem_compl]
      exact not_not.mpr (mem_filter.mp inside).2
    have right' := (off G ht t edge.symm (out i hi)).trans (off G ht t edge.symm (out j hj)).symm
    obtain ⟨e,f,hf⟩ := matched_edge G ht t hd red (onlyMap (t i)) (onlyMap (t j)) p c p c edge edge
      (add_left_cancel left') (add_left_cancel right')
    exact invariant e i j (hf 0).symm
  intro j hj
  let S:=L.filter (fun i => value i=value j)
  have eq : S=L.filter (fun i => changed G t (w i)-plain G t (w i)=value j) := by
    apply filter_congr
    intro i hi; rw [val i hi]
  have sums := class_sums G ht t hd red L w (fun i => Polynomial.C (b i)) base bl h (value j)
  rw [←eq,←map_sum,Polynomial.C_eq_zero] at sums
  have e : (∑ i∈S,b i)=S.card • b j := by
    rw [←sum_const]
    exact sum_congr rfl (fun i hi => invar i j (mem_filter.mp hi).1 hj (mem_filter.mp hi).2)
  have pos : 0<S.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  rw [e,nsmul_eq_mul] at sums
  exact (mul_eq_zero.mp sums).resolve_left (by exact_mod_cast pos.ne')
