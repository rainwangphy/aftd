import AFTD.Prelude
import AFTD.Kb.Tcs.ReducedCorePlantedMarkedTipOrbitRank
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.F

/-!
# reduced_core_planted_tip_incidence_rank

Topic: graphs   Node: 9f6a82922298

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On an oriented edge side of a known reduced core, the ordinary terminal subset rows graded only by subset cardinality and by hull size to the side root separate every globally invariant signed tip weighting on that side.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace TipIncidence

noncomputable def liftQ (r : ℚ) : Code := Polynomial.C (Polynomial.C r)

noncomputable def marked {I : Type*} [DecidableEq I] (L : Finset I) (length : Finset I → ℕ)
    (b : I → ℚ) : Code :=
  ∑ U∈L.powerset.erase ∅,liftQ (∑ i∈U,b i)*term (U.card-1) (length U)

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
      (branch G t (SingleTipPlanted.onlyMap (t i)) c p-branch G t SingleTipPlanted.emptyMap c p))=
     ((Polynomial.X-1)*Polynomial.C (Polynomial.X-1))*
       marked (labels t (side G c p)) (fun U => (rootHull G p (U.image t)).card) b := by
  classical
  let L:=labels t (side G c p)
  let H (U : Finset (Fin q)):=rootHull G p (U.image t)
  let F : Code := (Polynomial.X-1)*Polynomial.C (Polynomial.X-1)
  let val (U : Finset (Fin q)):=term (U.card-1) (H U).card
  have diff (i) (U) (hU : U∈subs L) :
      term U.card (charge (SingleTipPlanted.onlyMap (t i)) 1 (H U))-
        term U.card (charge (SingleTipPlanted.emptyMap : Fin 0 → Fin v) 1 (H U))=
      if i∈U then F*val U else 0 := by
    have iff_ := terminal_mem G ht t hd edge hU i
    change t i∈H U ↔ i∈U at iff_
    by_cases hi : i∈U
    · have inside := iff_.mpr hi
      simp only [charge,SingleTipPlanted.onlyMap,SingleTipPlanted.emptyMap,inside,filter_true_of_mem,
        card_univ,Fintype.card_fin,one_mul,add_zero,hi,if_true]
      simpa [charge,SingleTipPlanted.onlyMap,SingleTipPlanted.emptyMap,inside,F,val] using
        term_perturb U.card (H U).card (card_pos.mpr (mem_subs.mp hU).1)
    · have out := mt iff_.mp hi
      simp [charge,SingleTipPlanted.onlyMap,SingleTipPlanted.emptyMap,out,hi]
  have each (i) : branch G t (SingleTipPlanted.onlyMap (t i)) c p-branch G t SingleTipPlanted.emptyMap c p=
      ∑ U∈subs L,if i∈U then F*val U else 0 := by
    unfold branch PlantedSpan.code poly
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
end TipIncidence

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint TipIncidence in
theorem reduced_core_planted_tip_incidence_rank {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (red : ∀ x,G.degree x=1 ∨ 3≤G.degree x)
    (c p : Fin v) (edge : G.Adj c p) (b : Fin q → ℚ)
    (invariant : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (zero_ : marked (labels t (side G c p)) (fun U => (rootHull G p (U.image t)).card) b=0) :
    ∀ i∈labels t (side G c p),b i=0 := by
  apply reduced_core_planted_marked_tip_orbit_rank G ht t hd red c p edge b invariant
  change (∑ i∈_,liftQ (b i)*_)=0
  rw [response G ht t hd edge b,zero_,mul_zero]
