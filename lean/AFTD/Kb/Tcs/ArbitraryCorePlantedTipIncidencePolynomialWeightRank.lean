import AFTD.Prelude
import AFTD.Kb.Tcs.ArbitraryCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.ArbitraryCoreTerminalPaintRootedReconstruction
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# arbitrary_core_planted_tip_incidence_polynomial_weight_rank

Topic: graphs   Node: 754599c567c6

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

Invariant terminal weights that are polynomials in the edge variable vanish if their signed planted terminal-incidence polynomial vanishes on a known edge side. Thus planted orbit columns remain independent over the length-function field after clearing denominators.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint TipIncidence UnaryTipDescent
namespace PlantedVariableWeight
variable {v q : ℕ}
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

set_option maxHeartbeats 550000 in
theorem weighted_rank (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (c p : Fin v) (edge : G.Adj c p) (b : Fin q → ℚ[X])
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : ∑ i∈labels t (side G c p),Polynomial.C (b i)*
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
  have h : ∑ i∈L,Polynomial.C (b i)*(changed G t (w i)-plain G t (w i))=0 := by
    calc
      _=∑ i∈L,Polynomial.C (b i)*value i := sum_congr rfl (fun i hi => by rw [val i hi])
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
  have sums := class_sums G ht t hd L w b base bl h (value j)
  rw [←eq] at sums
  have e : (∑ i∈S,b i)=S.card • b j := by
    rw [←sum_const]
    exact sum_congr rfl (fun i hi => invar i j (mem_filter.mp hi).1 hj (mem_filter.mp hi).2)
  have pos : 0<S.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  rw [e,nsmul_eq_mul] at sums
  exact (mul_eq_zero.mp sums).resolve_left (by simp [Nat.ne_of_gt pos])

private noncomputable def double : ℚ[X] →+* ℚ[X] := eval₂RingHom Polynomial.C (X^2)
private theorem scale_term (n d : ℕ) : (term n d).map double=term n (2*d) := by
  simp [term,double,pow_mul]
private theorem scale_marked {I : Type*} [DecidableEq I] (L : Finset I) (f : Finset I → ℕ) (b : I → ℚ) :
    (marked L f b).map double=marked L (fun U => 2*f U) b := by
  simp only [marked,Polynomial.map_sum,Polynomial.map_mul,scale_term]
  have lift (r : ℚ) : (liftQ r).map double=liftQ r := by simp [liftQ,double]
  simp only [lift]

private theorem double_injective : Function.Injective double := by
  intro A B h
  have z : double (A-B)=0 := by rw [map_sub,h,sub_self]
  change (A-B).comp (X^2)=0 at z
  have deg:=congrArg natDegree z
  rw [natDegree_comp,natDegree_X_pow,natDegree_zero] at deg
  have e:=eq_C_of_natDegree_eq_zero (show (A-B).natDegree=0 by omega)
  rw [e,C_comp] at z
  exact sub_eq_zero.mp (e.trans z)
end PlantedVariableWeight

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint TipIncidence UnaryTipDescent in
open PlantedVariableWeight in
theorem arbitrary_core_planted_tip_incidence_polynomial_weight_rank {v q}
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c p : Fin v) (edge : G.Adj c p)
    (b : Fin q → ℚ[X]) (inv : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : ∑ i∈labels t (side G c p),C (b i)*
      marked (labels t (side G c p)) (fun U => (rootHull G p (U.image t)).card)
        (fun j => if j=i then 1 else 0)=0) :
    ∀ i∈labels t (side G c p),b i=0 := by
  classical
  let L:=labels t (side G c p)
  let size (U : Finset (Fin q)):=(rootHull G p (U.image t)).card
  let paint (i : Fin q) (j : Fin q) : ℚ:=if j=i then 1 else 0
  let diff (i : Fin q):=branch₂ G t (onlyMap (t i)) c p-branch₂ G t emptyMap c p
  let F : Code := (X-1)*C (X-1)
  have one (i : Fin q) (hi : i∈L) :
      diff i = F*(marked L size (paint i)).map double := by
    rw [scale_marked]
    have eq:=AllTipIncidence.response G ht t hd edge (paint i)
    change (∑ j∈L,liftQ (paint i j)*diff j)=_ at eq
    have same : (∑ j∈L,liftQ (paint i j)*diff j)=diff i := by
      simp [paint,liftQ,ite_mul,hi]
    exact same.symm.trans eq
  have z:=congrArg (fun P : Code => P.map double) zero_
  change (∑ i∈L,C (b i)*marked L size (paint i)).map double=(0 : Code).map double at z
  simp only [Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_zero] at z
  have obs : ∑ i∈L,C (double (b i))*diff i=0 := by
    calc
      _ = F*(∑ i∈L,C (double (b i))*(marked L size (paint i)).map double) := by
        rw [mul_sum]; apply sum_congr rfl; intro i hi; rw [one i hi]; ring
      _ = 0 := by rw [z,mul_zero]
  have result:=weighted_rank G ht t hd c p edge (fun i => double (b i))
    (fun e i j eq => congrArg double (inv e i j eq)) obs
  intro i hi
  exact double_injective (by simpa using result i hi : double (b i)=double 0)
