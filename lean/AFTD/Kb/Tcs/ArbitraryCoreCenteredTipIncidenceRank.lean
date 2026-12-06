import AFTD.Prelude
import AFTD.Kb.Tcs.ArbitraryCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.ArbitraryCoreTerminalPaintRootedReconstruction
import AFTD.Kb.Tcs.RootedSpanPolynomialArbitraryStemPrime
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.ReducedCorePlantedMarkedTipOrbitRank
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# arbitrary_core_centered_tip_incidence_rank

Topic: graphs   Node: 7d242114f66a

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

At any specified internal vertex of an arbitrary finite unit tree, rooted terminal-subset span counts weighted by the sum of the terminal marks in each subset determine every automorphism-invariant rational terminal weight. The root may have degree two.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint UnaryTipDescent
namespace WholePorts
variable {v q : ℕ}
private theorem whole_region {v} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (p : Fin v) :
    region G p (G.neighborFinset p)=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases eq : x=p
  · exact mem_insert.mpr (Or.inl eq)
  · obtain ⟨u,e,du⟩ := lower_neighbor ht x eq
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,(G.mem_neighborFinset p u).mpr e,(mem_side ..).mpr du.symm⟩)

theorem whole_tips {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (p : Fin v) (internal : G.degree p≠1) :
    (G.neighborFinset p).biUnion (fun u => labels t (side G p u))=univ := by
  apply eq_univ_of_forall
  intro i
  have ne : t i≠p := fun h => internal ((henum p).mpr ⟨i,h⟩)
  obtain ⟨u,e,du⟩ := lower_neighbor ht (t i) ne
  exact mem_biUnion.mpr ⟨u,(G.mem_neighborFinset p u).mpr e,mem_filter.mpr ⟨mem_univ _,(mem_side ..).mpr du.symm⟩⟩


noncomputable def product {v q m} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (c : Fin v) :=
  ∏ u∈G.neighborFinset c,branch₂ G t a c u

theorem match_root {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (internal : G.degree c≠1) (i j : Fin q)
    (eq : product G t (onlyMap (t i)) c=product G t (onlyMap (t j)) c) : ∃ e : G ≃g G,e (t i)=t j := by
  classical
  let N:=G.neighborFinset c
  let A:=onlyMap (t i)
  let B:=onlyMap (t j)
  have non (k : Fin q) : t k≠c:=fun h => internal ((hd c).mpr ⟨k,h⟩)
  have ce : charge A 2 {c}=charge B 2 {c}:=by simp [A,B,onlyMap,charge,non]
  obtain ⟨E,mem,Ec⟩:=normalized_planted_factors_match N N (branch₂ G t A c) (branch₂ G t B c)
    (fun u hu => rooted_span_polynomial_arbitrary_stem_prime G ht t A 2 (by decide) u _ (side_nonempty G ht t hd ((G.mem_neighborFinset ..).mp hu)))
    (fun u hu => rooted_span_polynomial_arbitrary_stem_prime G ht t B 2 (by decide) u _ (side_nonempty G ht t hd ((G.mem_neighborFinset ..).mp hu)))
    (fun u _ => PlantedSpan.eval_one ..) (fun u _ => PlantedSpan.eval_one ..) eq
  obtain ⟨M⟩:=ReducedPaint.glue G ht (fun x => charge A 2 {x}) (fun x => charge B 2 {x}) c c N N
    Subset.rfl Subset.rfl E mem ce (fun u hu => TerminalPaint.match_side G ht t hd A B
      (fun _ => (hd _).mpr ⟨i,rfl⟩) (fun _ => (hd _).mpr ⟨j,rfl⟩) 2 (by decide) c u c (E u)
      ((G.mem_neighborFinset ..).mp hu) ((G.mem_neighborFinset ..).mp ((mem u).mp hu)) (Ec u hu))
  change ReducedPaint.Match G _ _ (ReducedPaint.region G c (G.neighborFinset c)) (ReducedPaint.region G c (G.neighborFinset c)) c c at M
  rw [whole_region G ht c] at M
  obtain ⟨e,h⟩:=ReducedPaint.global G _ _ M
  refine ⟨e,?_⟩
  have v := h (t i)
  by_contra ne
  simp [A,B,charge,onlyMap,ne,Ne.symm ne] at v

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


theorem ratio {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (c : Fin v) (s : State G t) (atRoot : s.parent=c) :
    (product G t (onlyMap (t s.mark)) c-product G t emptyMap c)*plain G t s =
      product G t emptyMap c*(changed G t s-plain G t s) := by
  classical
  subst c
  let Q:=branch₂ G t (emptyMap : Fin 0 → Fin v) s.parent
  let H:=branch₂ G t (onlyMap (t s.mark)) s.parent
  let N:=G.neighborFinset s.parent
  have hp:s.hub∈N:=(G.mem_neighborFinset ..).mpr s.edge
  have common : ∏ j∈N.erase s.hub,H j=∏ j∈N.erase s.hub,Q j := by
    apply prod_congr rfl; intro j hj
    have ej:=(G.mem_neighborFinset ..).mp (show j∈G.neighborFinset s.parent from (mem_erase.mp hj).2)
    have dj:=child_disjoint G ht ej s.edge (ne_of_mem_erase hj)
    exact WholePorts.off G ht t ej (fun mem => Finset.disjoint_left.mp dj mem s.inside)
  change ((∏ j∈N,H j)-(∏ j∈N,Q j))*Q s.hub=(∏ j∈N,Q j)*(H s.hub-Q s.hub)
  rw [←mul_prod_erase N H hp,←mul_prod_erase N Q hp,common]
  ring
end WholePorts

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry UnaryTipDescent WholePorts TipIncidence
namespace WholeTipRank
variable {v q : ℕ}

set_option maxHeartbeats 650000 in
theorem perturbed (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (np : G.degree c≠1) (b : Fin q → ℚ)
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : ∑ i,liftQ (b i)*(product G t (onlyMap (t i)) c-product G t emptyMap c)=0) : ∀ i,b i=0 := by
  classical
  have non (i : Fin q) : t i≠c := fun h => np ((hd c).mpr ⟨i,h⟩)
  choose p edge dp using fun i => lower_neighbor ht (t i) (non i)
  let w (i : Fin q) : State G t:=⟨c,p i,edge i,i,(mem_side ..).mpr (dp i).symm⟩
  let Q (i : Fin q):=plain G t (w i)
  let D (i : Fin q):=changed G t (w i)-Q i
  let K:=product G t emptyMap c
  let F (i : Fin q):=product G t (onlyMap (t i)) c-K
  have ratio_ (i : Fin q) : F i*Q i=K*D i:=ratio G ht t c (w i) rfl
  have prime (i : Fin q) : Prime (Q i) := rooted_span_polynomial_arbitrary_stem_prime G ht t emptyMap 2 (by decide) (p i) _ (side_nonempty G ht t hd (edge i))
  have kn : K≠0 := by
    apply prod_ne_zero_iff.mpr; intro u hu
    exact (rooted_span_polynomial_arbitrary_stem_prime G ht t emptyMap 2 (by decide) u _ (side_nonempty G ht t hd ((G.mem_neighborFinset ..).mp hu))).ne_zero
  have de (i : Fin q) : (D i).eval 1=0 := by
    simp only [D,Q,changed,plain,branch₂,TerminalPaint.branchCode,Polynomial.eval_sub,PlantedSpan.eval_one,sub_self]
  have deg (i : Fin q) : (D i).natDegree≤(Q i).natDegree := by
    have eq : (changed G t (w i)).natDegree=(Q i).natDegree := by simp [changed,Q,plain,branch₂,TerminalPaint.branchCode,PlantedSpan.degree]
    exact (Polynomial.natDegree_sub_le ..).trans (by rw [eq,max_self])
  have cls (B : Code) : ∑ i∈univ.filter (fun i => Q i=B),liftQ (b i)*D i=0 := by
    apply RootMarkedDescent.classes univ Q (fun i => liftQ (b i)*D i) (fun i => liftQ (b i)*F i) K kn
      (fun i _ => prime i) (fun i _ => PlantedSpan.eval_one ..)
    · intro i _; simp [Polynomial.eval_mul,de]
    · intro i _; exact (Polynomial.natDegree_C_mul_le ..).trans (deg i)
    · intro i _; rw [mul_assoc,ratio_]; ring
    · exact zero_
  intro j
  let L:=univ.filter (fun i => Q i=Q j)
  let S:=L.filter (fun i => D i=D j)
  have l (i) (h : i∈L) : plain G t (w i)=Q j := (mem_filter.mp h).2
  have sum:=UnaryTipDescent.class_sums G ht t hd L w (fun i => Polynomial.C (b i)) (Q j) l (cls (Q j)) (D j)
  change (∑ i∈S,Polynomial.C (b i))=0 at sum
  rw [←map_sum,Polynomial.C_eq_zero] at sum
  have same (i) (h : i∈S) : b i=b j := by
    have qi : Q i=Q j := (mem_filter.mp (mem_filter.mp h).1).2
    have di : D i=D j := (mem_filter.mp h).2
    have f : F i=F j := by
      apply mul_right_cancel₀ (prime j).ne_zero
      calc F i*Q j=K*D i := by rw [←qi,ratio_]
           _=F j*Q j := by rw [di,ratio_]
    have eq : product G t (onlyMap (t i)) c=product G t (onlyMap (t j)) c:=sub_left_inj.mp f
    obtain ⟨e,he⟩:=match_root G ht t hd c np i j eq
    exact invariant e i j he
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at sum
  have pos:S.Nonempty:=⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  exact (mul_eq_zero.mp sum).resolve_left (by exact_mod_cast (card_pos.mpr pos).ne')
end WholeTipRank

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry UnaryTipDescent WholePorts TipIncidence
namespace WholeTipRank
private theorem term_perturb (n d : ℕ) (h : 0<n) :
    term n (d+1)-term n d=(Polynomial.X-1)*Polynomial.C (Polynomial.X-1)*(term (n-1) d) := by
  conv_lhs => rw [show n=n-1+1 by omega]
  simp only [term,pow_succ,Polynomial.C_mul,map_sub,map_one]
  ring

theorem response {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (p : Fin v) (internal : G.degree p≠1)
    (b : Fin q → ℚ) :
    (∑ i∈(univ : Finset (Fin q)),liftQ (b i)*
      (poly G t (onlyMap (t i)) 2 p univ-poly G t emptyMap 2 p univ))=
     ((Polynomial.X-1)*Polynomial.C (Polynomial.X-1))*
       marked ((univ : Finset (Fin q))) (fun U => 2*(rootHull G p (U.image t)).card) b := by
  classical
  let L:=(univ : Finset (Fin q))
  let H (U : Finset (Fin q)):=rootHull G p (U.image t)
  let F : Code := (Polynomial.X-1)*Polynomial.C (Polynomial.X-1)
  let val (U : Finset (Fin q)):=term (U.card-1) (2*(H U).card)
  have diff (i) (U) (hU : U∈subs L) :
      term U.card (charge (UnaryTipDescent.onlyMap (t i)) 2 (H U))-
        term U.card (charge (UnaryTipDescent.emptyMap : Fin 0 → Fin v) 2 (H U))=
      if i∈U then F*val U else 0 := by
    have ne : t i≠p:=fun e => internal ((hd p).mpr ⟨i,e⟩)
    have iff_ : t i∈rootHull G p (U.image t) ↔ i∈U := by
      rw [rootHull,tree_metric_hull_terminal_iff ht _ ((hd _).mpr ⟨i,rfl⟩),mem_insert]
      simp [ne,t.injective.mem_finset_image]
    change t i∈H U ↔ i∈U at iff_
    by_cases hi : i∈U
    · have inside := iff_.mpr hi
      simp only [charge,UnaryTipDescent.onlyMap,UnaryTipDescent.emptyMap,inside,filter_true_of_mem,
        card_univ,Fintype.card_fin,one_mul,add_zero,hi,if_true]
      simpa [charge,UnaryTipDescent.onlyMap,UnaryTipDescent.emptyMap,inside,F,val] using
        term_perturb U.card (2*(H U).card) (card_pos.mpr (mem_subs.mp hU).1)
    · have out := mt iff_.mp hi
      simp [charge,UnaryTipDescent.onlyMap,UnaryTipDescent.emptyMap,out,hi]
  have each (i) : poly G t (onlyMap (t i)) 2 p univ-poly G t emptyMap 2 p univ=
      ∑ U∈subs L,if i∈U then F*val U else 0 := by
    unfold poly
    rw [←sum_sub_distrib]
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
end WholeTipRank

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct TerminalHubGeometry UnaryTipDescent WholePorts TipIncidence WholeTipRank in
theorem arbitrary_core_centered_tip_incidence_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (np : G.degree c≠1) (b : Fin q → ℚ)
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : TipIncidence.marked univ (fun U => (rootHull G c (U.image t)).card) b=0) : ∀ i,b i=0 := by
  apply WholeTipRank.perturbed G ht t hd c np b invariant
  have eq:=WholeTipRank.response G ht t hd c np b
  rw [←WholeTipRank.scale_marked,zero_,Polynomial.map_zero,mul_zero] at eq
  let z : Code:=term 0 2
  have nz:z≠0:=by simp [z,term]
  have form {m} (a : Fin m → Fin v) (nc : ∀ j,a j≠c) :
      poly G t a 2 c univ=z*(product G t a c-1) := by
    have h:=rooted_terminal_forest_product G ht t a 2 c (G.neighborFinset c) Subset.rfl
    rw [WholePorts.whole_tips G ht t hd c np] at h
    simpa [z,product,branch₂,TerminalPaint.branchCode,charge,nc] using h
  have cert (i : Fin q) : liftQ (b i)*(poly G t (onlyMap (t i)) 2 c univ-poly G t emptyMap 2 c univ)=
      z*(liftQ (b i)*(product G t (onlyMap (t i)) c-product G t emptyMap c)) := by
    rw [form (onlyMap (t i)) (fun _ => fun h => np ((hd _).mpr ⟨i,h⟩)),form (emptyMap : Fin 0 → Fin v) (fun j => Fin.elim0 j)]
    ring
  rw [sum_congr rfl (fun i _ => cert i),←mul_sum] at eq
  exact (mul_eq_zero.mp eq).resolve_left nz
