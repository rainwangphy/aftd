import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCorePinnedInteriorSiteRank
import AFTD.Kb.Tcs.RootedSpanPolynomialArbitraryStemPrime
import AFTD.Kb.Tcs.FixedCoreCommonHubRootedPolynomial
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.ArbitraryCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.ReducedCorePlantedMarkedTipOrbitRank
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.PlantedTerminalSupersetTokenReconstruction
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# reduced_core_rooted_subtree_mass_incidence_rank

Topic: graphs   Node: 26b8a22559a8

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On a fixed reduced tree rooted at an internal site, the counts of nonempty terminal subsets by size and rooted span, weighted by the sum of a rational site weighting inside the span, identify each automorphism-invariant weight if the root and terminal weights vanish.
-/

namespace MembershipPaint
variable {v : ℕ}
def emptyMap : Fin 0 → Fin v := Fin.elim0
def onlyMap (x : Fin v) : Fin 1 → Fin v := fun _ => x
end MembershipPaint
open Finset Polynomial SaturatedSide StoppedDescent
namespace SensedStop
open Classical in
theorem paths {I W : Type*} [DecidableEq I] (q d : W → Code) (step : W → W) (stop : W → Prop)
    (K C : Code → Code) (prime : ∀ w,Prime (q w)) (norm : ∀ w,(q w).eval 1=1)
    (ev : ∀ w,(d w).eval 1=0) (dg : ∀ w,(d w).natDegree≤(q w).natDegree)
    (stopMass : ∀ (s : Finset I) (w : I → W) (b : I → ℚ), (∑ i∈s,constQ (b i)*d (w i))=0 →
      (∑ i∈s.filter (fun i => stop (w i)),b i)=0)
    (root : ∀ w,stop w → d w=C (q w)) (rec : ∀ w,¬stop w → d w*q (step w)=K (q w)*d (step w))
    (nz : ∀ w,K (q w)≠0) (s : Finset I) (w : I → W) (b : I → ℚ) (B : Code)
    (same : ∀ i∈s,q (w i)=B) (zero_ : ∑ i∈s,constQ (b i)*d (w i)=0)
    (L : List Code) : ∑ i∈s.filter (fun i => follows stop q step (w i) L),b i=0 := by
  let T:=s.filter (fun i => ¬stop (w i))
  let Z:=s.filter (fun i => stop (w i))
  have stop0 : ∑ i∈Z,b i=0:=stopMass s w b zero_
  have gone : ∑ i∈Z,constQ (b i)*d (w i)=0 := by
    have v (i) (hi : i∈Z) : d (w i)=C B:=(root _ (mem_filter.mp hi).2).trans (congrArg C (same i (mem_filter.mp hi).1))
    rw [sum_congr rfl (fun i hi => congrArg (fun D => constQ (b i)*D) (v i hi)),←sum_mul]
    simp only [constQ,←map_sum,stop0,map_zero,zero_mul]
  have inner : ∑ i∈T,constQ (b i)*d (w i)=0 := by
    have both:=sum_filter_add_sum_filter_not s (fun i => stop (w i)) (fun i => constQ (b i)*d (w i))
    change (∑ i∈Z,_)+(∑ i∈T,_)=_ at both
    rwa [gone,zero_add,zero_] at both
  have child (x : Code) : (∑ i∈T.filter (fun i => q (step (w i))=x),constQ (b i)*d (step (w i)))=0 := by
    by_cases ne:T.Nonempty
    · obtain ⟨j,hj⟩:=ne
      apply RootMarkedDescent.classes T (fun i => q (step (w i))) _ (fun i => constQ (b i)*d (w i)) (K B)
      · exact same j (mem_filter.mp hj).1 ▸ nz (w j)
      · exact fun _ _ => prime _
      · exact fun _ _ => norm _
      · intro i _; simp [ev]
      · intro i _; exact (natDegree_C_mul_le ..).trans (dg _)
      · intro i hi; rw [mul_assoc,rec _ (mem_filter.mp hi).2,same i (mem_filter.mp hi).1]; ring
      · exact inner
    · rw [not_nonempty_iff_eq_empty.mp ne,filter_empty,sum_empty]
  cases L with
  | nil => exact stop0
  | cons y ys =>
    let U:=T.filter (fun i => q (step (w i))=y)
    have ee : s.filter (fun i => follows stop q step (w i) (y::ys))=
        U.filter (fun i => follows stop q step (step (w i)) ys) := by
      ext i
      rw [mem_filter,mem_filter]
      change _ ↔ (i∈T.filter (fun j => q (step (w j))=y)) ∧ _
      rw [mem_filter]
      change _ ↔ ((i∈s.filter (fun j => ¬stop (w j))) ∧ _) ∧ _
      rw [mem_filter]
      change _ ∧ (¬stop (w i) ∧ _ ∧ _) ↔ _
      tauto
    rw [ee]
    exact paths q d step stop K C prime norm ev dg stopMass root rec nz U (fun i => step (w i)) b y
      (fun i hi => (mem_filter.mp hi).2) (child y) ys
termination_by L.length
end SensedStop

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
namespace MembershipState
variable {v q : ℕ}
noncomputable abbrev branch {m} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (c p : Fin v) :=
  PlantedSpan.code G t a 1 p (labels t (side G c p))
noncomputable def base (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v) (s : MarkedSites.Located G) :=
  branch G t MembershipPaint.emptyMap s.c s.p
noncomputable def delta (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v) (s : MarkedSites.Located G) :=
  branch G t (MembershipPaint.onlyMap s.x) s.c s.p-base G t s
noncomputable abbrev z : Code:=term 0 1

private theorem off (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {p u x : Fin v} (e : G.Adj p u) (away : x∉side G p u) :
    branch G t (MembershipPaint.onlyMap x) p u=branch G t MembershipPaint.emptyMap p u := by
  unfold branch PlantedSpan.code poly
  congr 1; apply sum_congr rfl; intro T h
  have inc : insert u (T.image t)⊆side G p u := by
    apply insert_subset (top_mem G e)
    rintro _ hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact (mem_filter.mp ((mem_subs.mp h).2 hi)).2
  have miss : x∉rootHull G u (T.image t) := fun hx => away (ReducedSide.hull_inside G ht e inc hx)
  simp [charge,MembershipPaint.onlyMap,MembershipPaint.emptyMap,miss]

theorem stop_value (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (s : MarkedSites.Located G) (stop : MarkedSites.stopped G s) : delta G t s=(z-1)*(base G t s-1) := by
  classical
  let L:=labels t (side G s.c s.p)
  let val (a : Finset (Fin q)):=term a.card (rootHull G s.p (a.image t)).card
  have item (U : Finset (Fin q)) : term U.card (charge (MembershipPaint.onlyMap s.x) 1 (rootHull G s.p (U.image t)))=z*val U := by
    have yes : s.x∈rootHull G s.p (U.image t):= (show s.x=s.p from stop) ▸ tree_metric_hull_extensive G _ (mem_insert_self ..)
    simp [val,z,charge,MembershipPaint.onlyMap,yes,term,pow_succ]; ring
  have empty (U : Finset (Fin q)) : term U.card (charge (MembershipPaint.emptyMap : Fin 0 → Fin v) 1 (rootHull G s.p (U.image t)))=val U := by simp [val,charge,MembershipPaint.emptyMap]
  unfold delta base branch PlantedSpan.code poly
  simp only [item,empty,←mul_sum]
  ring

theorem running (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (s : MarkedSites.Located G) (run : ¬MarkedSites.stopped G s) :
    delta G t s*base G t (MarkedSites.next G ht s)=(base G t s-1+z)*delta G t (MarkedSites.next G ht s) := by
  classical
  let N:=(G.neighborFinset s.p).erase s.c
  let u:=(MarkedSites.choiceChild G ht s run).choose
  have hu:u∈N:=(MarkedSites.choiceChild G ht s run).choose_spec.1
  have inside:= (MarkedSites.choiceChild G ht s run).choose_spec.2
  have non : G.degree s.p≠1 := by
    intro leaf
    have sz := card_erase_of_mem ((G.mem_neighborFinset s.p s.c).mpr s.edge.symm)
    rw [card_neighborFinset_eq_degree,leaf] at sz
    have pos:=card_pos.mpr (show N.Nonempty from ⟨u,hu⟩)
    dsimp [N] at pos; omega
  let Q:=branch G t (MembershipPaint.emptyMap : Fin 0 → Fin v) s.p
  let R:=branch G t (MembershipPaint.onlyMap s.x) s.p
  have adj (j) (hj:j∈N):= (G.mem_neighborFinset ..).mp (mem_erase.mp hj).2
  have common : ∏ j∈N.erase u,R j=∏ j∈N.erase u,Q j := by
    apply prod_congr rfl; intro j hj
    have dj:=OrientedTreeSide.child_disjoint G ht (adj j (mem_of_mem_erase hj)) (adj u hu) (ne_of_mem_erase hj)
    exact off G ht t (adj j (mem_of_mem_erase hj)) (fun mem => Finset.disjoint_left.mp dj mem inside)
  have form {m} (a : Fin m → Fin v) : branch G t a s.c s.p=
      1+term 0 (charge a 1 {s.p})*((∏ j∈N,branch G t a s.p j)-1) := by
    unfold branch PlantedSpan.code
    rw [UnaryTipDescent.labels_children G ht t hd s.edge non,rooted_terminal_forest_product G ht t a 1 s.p N (erase_subset ..)]; rfl
  have h0:=form (MembershipPaint.emptyMap : Fin 0 → Fin v)
  have h1:=form (MembershipPaint.onlyMap s.x)
  have ne:s.x≠s.p:=run
  simp only [charge,MembershipPaint.emptyMap,MembershipPaint.onlyMap,mem_singleton,ne,filter_false,card_empty,
    card_singleton,one_mul,Finset.univ_eq_empty,filter_empty,add_zero] at h0 h1
  change _=1+z*((∏ j∈N,R j)-1) at h1
  change _=1+z*((∏ j∈N,Q j)-1) at h0
  rw [←mul_prod_erase N R hu,common] at h1
  rw [←mul_prod_erase N Q hu] at h0
  have nq : base G t (MarkedSites.next G ht s)=Q u := by simp only [base,MarkedSites.next,dif_neg run,u,Q]
  have nd : delta G t (MarkedSites.next G ht s)=R u-Q u := by simp only [delta,base,MarkedSites.next,dif_neg run,u,Q,R]
  change branch G t MembershipPaint.emptyMap s.c s.p=1+z*(Q u*(∏ j∈N.erase u,Q j)-1) at h0
  change branch G t (MembershipPaint.onlyMap s.x) s.c s.p=1+z*(R u*(∏ j∈N.erase u,Q j)-1) at h1
  rw [nq,nd]; unfold delta base; rw [h1,h0]; ring

theorem slope (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (s : MarkedSites.Located G) :
    HubSlope.slope (delta G t s)=if s.x=s.p then -1 else 0 := by
  let L:=labels t (side G s.c s.p)
  have sp : s.p∈tree_metric_hull G (L.image t):=by rw [hull_side G ht reg t hd s.edge]; exact top_mem G s.edge
  have eq {m} (a : Fin m → Fin v) := HubSlope.poly_slope G ht t a 1 s.p L (side_nonempty G ht t hd s.edge) sp
  unfold delta base branch PlantedSpan.code
  rw [add_sub_add_left_eq_sub,map_sub,eq,eq]
  by_cases h:s.x=s.p <;> norm_num [h,charge,MembershipPaint.onlyMap,MembershipPaint.emptyMap]
end MembershipState

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
namespace MembershipState
variable {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
variable (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x)

private theorem scalar (b : ℚ) (D : Code) : HubSlope.slope (StoppedDescent.constQ b*D)=b*HubSlope.slope D := by
  simp [HubSlope.slope,StoppedDescent.constQ,Polynomial.derivative_mul]

include ht hd reg in
private theorem stop_mass {I : Type*} [DecidableEq I] (s : Finset I) (w : I → MarkedSites.Located G) (b : I → ℚ)
    (h : ∑ i∈s,StoppedDescent.constQ (b i)*delta G t (w i)=0) :
    (∑ i∈s.filter (fun i => (w i).x=(w i).p),b i)=0 := by
  classical
  have val:=congrArg HubSlope.slope h
  simp only [map_sum,map_zero,scalar,slope G ht t hd reg,mul_ite,mul_neg,mul_one,mul_zero,←sum_filter,sum_neg_distrib,neg_eq_zero] at val
  exact val

open Classical in
noncomputable def trace (s : MarkedSites.Located G) := StoppedDescent.follows (MarkedSites.stopped G) (base G t) (MarkedSites.next G ht) s

theorem has (s : MarkedSites.Located G) : ∃ L,trace G ht t s L := by
  classical
  by_cases h:MarkedSites.stopped G s
  · exact ⟨[],h⟩
  · obtain ⟨L,hh⟩:=has (MarkedSites.next G ht s)
    exact ⟨base G t (MarkedSites.next G ht s)::L,h,rfl,hh⟩
termination_by (side G s.c s.p).card
decreasing_by exact MarkedSites.shrinking G ht s h

include hd in
theorem same_delta {L : List Code} {s u : MarkedSites.Located G} (qs : base G t s=base G t u)
    (hs : trace G ht t s L) (hu : trace G ht t u L) : delta G t s=delta G t u := by
  induction L generalizing s u with
  | nil => rw [stop_value G t s hs,stop_value G t u hu,qs]
  | cons p L ih =>
    obtain ⟨ns,nq,hs⟩:=hs
    obtain ⟨nu,uq,hu⟩:=hu
    have eq:=ih (nq.trans uq.symm) hs hu
    have a:=running G ht t hd s ns
    have b:=running G ht t hd u nu
    rw [nq,qs,eq] at a
    rw [uq] at b
    have norm:(base G t (MarkedSites.next G ht s)).eval 1=1:=PlantedSpan.eval_one ..
    have nz:p≠0:=by intro h; rw [nq,h,Polynomial.eval_zero] at norm; exact zero_ne_one norm
    exact mul_right_cancel₀ nz (a.trans b.symm)

open Classical in
include hd reg in
theorem trace_mass {I : Type*} [DecidableEq I] (S : Finset I) (w : I → MarkedSites.Located G)
    (b : I → ℚ) (B : Code) (same : ∀ i∈S,base G t (w i)=B) (h : ∑ i∈S,StoppedDescent.constQ (b i)*delta G t (w i)=0)
    (L : List Code) : ∑ i∈S.filter (fun i => trace G ht t (w i) L),b i=0 := by
  classical
  apply SensedStop.paths (base G t) (delta G t) (MarkedSites.next G ht) (MarkedSites.stopped G)
    (fun B => B-1+z) (fun B => (z-1)*(B-1)) _ _ _ _ _ (stop_value G t) (running G ht t hd) _ _ _ _ B same h L
  · intro s; exact rooted_span_polynomial_arbitrary_stem_prime G ht t MembershipPaint.emptyMap 1 (by decide) s.p _ (side_nonempty G ht t hd s.edge)
  · exact fun _ => PlantedSpan.eval_one ..
  · intro s; simp [delta,base,branch,Polynomial.eval_sub,PlantedSpan.eval_one]
  · intro s
    have eq : (branch G t (MembershipPaint.onlyMap s.x) s.c s.p).natDegree=(base G t s).natDegree := by simp [branch,base,PlantedSpan.degree]
    exact (Polynomial.natDegree_sub_le ..).trans (by rw [eq,max_self])
  · intro s w b hh
    convert stop_mass G ht t hd reg s w b hh using 2
    exact Finset.filter_congr_decidable s (fun i => (w i).x=(w i).p) _
  · intro s eq
    have hh:=congrArg (fun P : Code => P.eval 1) eq
    have n:(base G t s).eval 1=1:=PlantedSpan.eval_one ..
    simpa [n,z,term] using hh
end MembershipState

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
open MembershipPaint (onlyMap emptyMap)
namespace MembershipRoot
theorem whole_tips {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (p : Fin v) (internal : G.degree p≠1) :
    (G.neighborFinset p).biUnion (fun u => labels t (side G p u))=univ := by
  apply eq_univ_of_forall
  intro i
  have ne : t i≠p := fun h => internal ((henum p).mpr ⟨i,h⟩)
  obtain ⟨u,e,du⟩ := lower_neighbor ht (t i) ne
  exact mem_biUnion.mpr ⟨u,(G.mem_neighborFinset p u).mpr e,mem_filter.mpr ⟨mem_univ _,(mem_side ..).mpr du.symm⟩⟩



open MembershipState
variable {v q : ℕ}

noncomputable def full {m} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (c : Fin v) :=
  ∏ u∈G.neighborFinset c,branch G t a c u

private theorem off (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {p u x : Fin v} (e : G.Adj p u) (away : x∉side G p u) :
    branch G t (MembershipPaint.onlyMap x) p u=branch G t MembershipPaint.emptyMap p u := by
  unfold branch PlantedSpan.code poly
  congr 1; apply sum_congr rfl; intro T h
  have inc : insert u (T.image t)⊆side G p u := by
    apply insert_subset (top_mem G e)
    rintro _ hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact (mem_filter.mp ((mem_subs.mp h).2 hi)).2
  have miss : x∉rootHull G u (T.image t) := fun hx => away (ReducedSide.hull_inside G ht e inc hx)
  simp [charge,MembershipPaint.onlyMap,MembershipPaint.emptyMap,miss]


theorem ratio (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (s : MarkedSites.Located G) :
    (full G t (onlyMap s.x) s.c-full G t emptyMap s.c)*base G t s=full G t emptyMap s.c*delta G t s := by
  classical
  let Q:=branch G t (emptyMap : Fin 0 → Fin v) s.c
  let R:=branch G t (onlyMap s.x) s.c
  let N:=G.neighborFinset s.c
  have hp:s.p∈N:=(G.mem_neighborFinset ..).mpr s.edge
  have common : ∏ j∈N.erase s.p,R j=∏ j∈N.erase s.p,Q j := by
    apply prod_congr rfl; intro j hj
    have ej:=(G.mem_neighborFinset ..).mp (show j∈G.neighborFinset s.c from (mem_erase.mp hj).2)
    have dj:=child_disjoint G ht ej s.edge (ne_of_mem_erase hj)
    exact off G ht t ej (fun mem => Finset.disjoint_left.mp dj mem s.within)
  change ((∏ j∈N,R j)-(∏ j∈N,Q j))*Q s.p=(∏ j∈N,Q j)*(R s.p-Q s.p)
  rw [←mul_prod_erase N R hp,←mul_prod_erase N Q hp,common]
  ring

theorem form {m} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (np : G.degree c≠1) (a : Fin m → Fin v) (nc : ∀ i,a i≠c) :
    poly G t a 1 c univ=MembershipState.z*(full G t a c-1) := by
  have f:=rooted_terminal_forest_product G ht t a 1 c (G.neighborFinset c) Subset.rfl
  rw [MembershipRoot.whole_tips G ht t hd c np] at f
  simpa [full,branch,MembershipState.z,charge,nc] using f

private theorem same_site (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (c : Fin v) (np : G.degree c≠1) (x y : Fin v) (cx:x≠c) (cy:y≠c)
    (eq : full G t (onlyMap x) c=full G t (onlyMap y) c) : ∃ e : G ≃g G,e x=y := by
  have pe : poly G t (onlyMap x) 1 c univ=poly G t (onlyMap y) 1 c univ := by
    rw [form G ht t hd c np (onlyMap x) (fun _ => cx),form G ht t hd c np (onlyMap y) (fun _ => cy),eq]
  have pc : ReducedPaint.paint (onlyMap x) c=ReducedPaint.paint (onlyMap y) c:=by simp [ReducedPaint.paint,onlyMap,charge,cx,cy]
  obtain ⟨e,f,hf⟩:=reduced_core_rooted_polynomial_reconstruction G ht t hd reg (onlyMap x) (onlyMap y) c c np np pc pe
  exact ⟨e,(hf 0).symm⟩

set_option maxHeartbeats 650000 in
theorem by_states (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (c : Fin v) (np : G.degree c≠1)
    {I : Type*} [DecidableEq I] (S : Finset I) (w : I → MarkedSites.Located G) (a : Fin v → ℚ)
    (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (atc : ∀ i∈S,(w i).c=c)
    (zero_ : ∑ i∈S,StoppedDescent.constQ (a (w i).x)*(full G t (onlyMap (w i).x) c-full G t emptyMap c)=0) :
    ∀ i∈S,a (w i).x=0 := by
  classical
  let Q (i:I):=base G t (w i)
  let D (i:I):=delta G t (w i)
  let b (i:I):=a (w i).x
  let K:=full G t emptyMap c
  let F (i:I):=full G t (onlyMap (w i).x) c-K
  have rel (i) (hi:i∈S) : F i*Q i=K*D i:=by simpa only [atc i hi] using ratio G ht t (w i)
  have prime (i:I) : Prime (Q i):=rooted_span_polynomial_arbitrary_stem_prime G ht t emptyMap 1 (by decide) (w i).p _ (side_nonempty G ht t hd (w i).edge)
  have kn : K≠0 := by
    apply prod_ne_zero_iff.mpr; intro u hu
    exact (rooted_span_polynomial_arbitrary_stem_prime G ht t emptyMap 1 (by decide) u _ (side_nonempty G ht t hd ((G.mem_neighborFinset ..).mp hu))).ne_zero
  have cls (B : Code) : ∑ i∈S.filter (fun i => Q i=B),StoppedDescent.constQ (b i)*D i=0 := by
    apply RootMarkedDescent.classes S Q (fun i => StoppedDescent.constQ (b i)*D i) (fun i => StoppedDescent.constQ (b i)*F i) K kn
      (fun i _ => prime i) (fun i _ => PlantedSpan.eval_one ..)
    · intro i _; simp [D,MembershipState.delta,MembershipState.base,MembershipState.branch,PlantedSpan.eval_one]
    · intro i _
      have eq : (branch G t (onlyMap (w i).x) (w i).c (w i).p).natDegree=(Q i).natDegree := by
        simp [branch,Q,base,PlantedSpan.degree]
      exact (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by rw [eq,max_self]))
    · intro i hi; rw [mul_assoc,rel i hi]; ring
    · exact zero_
  intro j hj
  obtain ⟨L,tracej⟩:=MembershipState.has G ht t (w j)
  let T:=S.filter (fun i => Q i=Q j)
  let U:=T.filter (fun i => trace G ht t (w i) L)
  have vanish : ∑ i∈U,b i=0:=trace_mass G ht t hd reg T w b (Q j) (fun i hi => (mem_filter.mp hi).2) (cls (Q j)) L
  have non (i) (hi:i∈S) : (w i).x≠c := by
    intro h
    have m:=(w i).within
    rw [h,←atc i hi] at m; simpa [mem_side] using m
  have eqb (i) (hi:i∈U) : b i=b j := by
    have qi:Q i=Q j:=(mem_filter.mp (mem_filter.mp hi).1).2
    have inp:i∈S:=(mem_filter.mp (mem_filter.mp hi).1).1
    have di:D i=D j:=same_delta G ht t hd qi (mem_filter.mp hi).2 tracej
    have f:F i=F j:=by
      apply mul_right_cancel₀ (prime j).ne_zero
      calc F i*Q j=K*D i := by rw [←qi,rel i inp]
           _=F j*Q j := by rw [di,rel j hj]
    obtain ⟨e,ex⟩:=same_site G ht t hd reg c np (w i).x (w j).x (non i inp) (non j hj) (sub_left_inj.mp f)
    exact (inv e (w i).x).symm.trans (congrArg a ex)
  rw [sum_congr rfl eqb,sum_const,nsmul_eq_mul] at vanish
  have pos:=card_pos.mpr (show U.Nonempty from ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,rfl⟩,tracej⟩⟩)
  exact (mul_eq_zero.mp vanish).resolve_left (by exact_mod_cast pos.ne')
end MembershipRoot

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
open MembershipPaint (onlyMap emptyMap)
namespace MembershipRoot
variable {v q : ℕ}

noncomputable def inclusion (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) (a : Fin v → ℚ) : Code :=
  ∑ U∈subs (univ : Finset (Fin q)),StoppedDescent.constQ (∑ x∈rootHull G c (U.image t),a x)*
    term U.card (rootHull G c (U.image t)).card

theorem perturb_sum (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) (a : Fin v → ℚ) :
    (∑ x,StoppedDescent.constQ (a x)*(poly G t (onlyMap x) 1 c univ-poly G t emptyMap 1 c univ))=
      (MembershipState.z-1)*inclusion G t c a := by
  classical
  let H (U : Finset (Fin q)):=rootHull G c (U.image t)
  let val (U : Finset (Fin q)):=term U.card (H U).card
  have one (x : Fin v) (U : Finset (Fin q)) :
      term U.card (charge (onlyMap x) 1 (H U))-term U.card (charge (emptyMap : Fin 0 → Fin v) 1 (H U))=
      if x∈H U then (MembershipState.z-1)*val U else 0 := by
    by_cases h:x∈H U <;> simp [h,charge,onlyMap,emptyMap,val,MembershipState.z,term,pow_succ] <;> ring
  have each (x : Fin v) : poly G t (onlyMap x) 1 c univ-poly G t emptyMap 1 c univ=
      ∑ U∈subs univ,if x∈H U then (MembershipState.z-1)*val U else 0 := by
    unfold poly; rw [←sum_sub_distrib]; exact sum_congr rfl (fun U _ => one x U)
  simp_rw [each,mul_sum]
  rw [sum_comm]; unfold inclusion; rw [mul_sum]; apply sum_congr rfl; intro U _
  simp only [mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter,←sum_mul,StoppedDescent.constQ,map_sum]
  ring

end MembershipRoot

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry MembershipRoot MembershipPaint in
theorem reduced_core_rooted_subtree_mass_incidence_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (c : Fin v) (np : G.degree c≠1)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x) (zeroC : a c=0) (zeroT : ∀ i,a (t i)=0)
    (measure : MembershipRoot.inclusion G t c a=0) : ∀ x,a x=0 := by
  classical
  let S:=univ.filter (fun x : Fin v => a x≠0)
  have dis (x) (hx:x∈S) : x≠c:=fun eq => (mem_filter.mp hx).2 (eq ▸ zeroC)
  have interior (x) (hx:x∈S) : x∉MarkedSites.tips G := by
    intro m; obtain ⟨i,hi⟩:=(hd _).mp (mem_filter.mp m).2
    exact (mem_filter.mp hx).2 (hi ▸ zeroT i)
  let p (x : ↥S):=(lower_neighbor ht x.val (dis x.val x.property)).choose
  have fact (x : ↥S):= (lower_neighbor ht x.val (dis x.val x.property)).choose_spec
  let w (x : ↥S) : MarkedSites.Located G:=⟨c,p x,(fact x).1,x.val,(mem_side ..).mpr (fact x).2.symm,interior _ x.property⟩
  let f (x:Fin v):=StoppedDescent.constQ (a x)*(poly G t (onlyMap x) 1 c univ-poly G t emptyMap 1 c univ)
  have sum : ∑ x:↥S,f x.val=0 := by
    rw [sum_coe_sort]
    calc _=∑ x : Fin v,f x := by
            apply sum_subset (subset_univ _); intro x _ hx
            have az : a x=0:=by simpa [S] using hx
            simp [f,az,StoppedDescent.constQ]
         _=0 := by rw [show (∑ x,f x)=(MembershipState.z-1)*MembershipRoot.inclusion G t c a from MembershipRoot.perturb_sum G t c a,measure,mul_zero]
  have wsum : ∑ i:↥S,StoppedDescent.constQ (a (w i).x)*(MembershipRoot.full G t (onlyMap (w i).x) c-MembershipRoot.full G t emptyMap c)=0 := by
    have nz : MembershipState.z≠0:=by simp [MembershipState.z,term]
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    rw [mul_sum,←sum]; apply sum_congr rfl; intro i _
    change MembershipState.z*(StoppedDescent.constQ (a i.val)*(_-_))=f i.val
    dsimp only [f]
    rw [MembershipRoot.form G ht t hd c np (onlyMap i.val) (fun _ => dis _ i.property),MembershipRoot.form G ht t hd c np (emptyMap : Fin 0 → Fin v) (fun j => Fin.elim0 j)]
    ring
  have zeros:=MembershipRoot.by_states G ht t hd reg c np univ w a inv (fun _ _ => rfl) wsum
  intro x; by_contra h
  have hx:x∈S:=mem_filter.mpr ⟨mem_univ _,h⟩
  exact h (zeros ⟨x,hx⟩ (mem_univ _))
