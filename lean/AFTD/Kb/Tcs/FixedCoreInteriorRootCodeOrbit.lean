import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreSiblingCountPolynomialMoments
import AFTD.Kb.Tcs.ArbitraryCoreCenteredTipIncidenceRank
import AFTD.Kb.Tcs.ArbitraryCoreTerminalPaintRootedReconstruction
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.RootedSpanPolynomialArbitraryStemPrime
import AFTD.Kb.Tcs.FixedCoreSelectedStarExteriorReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.G

/-!
# fixed_core_interior_root_code_orbit

Topic: graphs   Node: 5fd33d1faa20

Provenance: helper lemma. Fixed-core reconstruction, arXiv:2612.02091v1, Conjecture 4.4 (OP-2803). Auxiliary result for the nearest-one two-time rank question.

On an arbitrary finite known tree, two nonterminal vertices have equal rooted terminal-subset span polynomials if and only if an automorphism sends one vertex to the other. Vertices of degree two are allowed.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint TerminalPaint
namespace HubMoments
variable {v q : ℕ}

theorem whole_region {v} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (p : Fin v) :
    region G p (G.neighborFinset p)=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases eq : x=p
  · exact mem_insert.mpr (Or.inl eq)
  · obtain ⟨u,e,du⟩ := lower_neighbor ht x eq
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,(G.mem_neighborFinset p u).mpr e,(mem_side ..).mpr du.symm⟩)

theorem root_global {v} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (a b : Fin v → ℕ)
    {p t : Fin v} (M : Match G a b univ univ p t) :
    ∃ e : G ≃g G,e p=t := by
  classical
  have sur (y : Fin v) : ∃ x,M.run x=y := by
    have h : y∈univ.image M.run := by rw [M.image]; exact mem_univ y
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    exact ⟨x,eq⟩
  let e := Equiv.ofBijective M.run ((Finite.surjective_iff_bijective).mp sur)
  let E := (univ : Finset (Fin v×Fin v)).filter (fun z => G.Adj z.1 z.2)
  let f : (Fin v×Fin v) → (Fin v×Fin v) := Prod.map e e
  have inj : Function.Injective f := e.injective.prodMap e.injective
  have inc : E.image f⊆E := by
    rintro z hz; obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,M.edges x (mem_univ _) y (mem_univ _) (mem_filter.mp xy).2⟩
  have eq := eq_of_subset_of_card_le inc (card_image_of_injective E inj).ge
  let iso : G ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        have hit : f (x,y)∈E := mem_filter.mpr ⟨mem_univ _,h⟩
        rw [←eq] at hit
        obtain ⟨z,hz,zz⟩ := mem_image.mp hit
        have eqz := inj zz
        subst z
        exact (mem_filter.mp hz).2
      · exact M.edges x (mem_univ _) y (mem_univ _) }
  exact ⟨iso,M.root⟩

theorem forest_pair {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (M : ℕ) (positive : 0<M)
    (p w : Fin v) (N T : Finset (Fin v)) (inN : N⊆G.neighborFinset p) (inT : T⊆G.neighborFinset w)
    (hp : charge a M {p}=charge b M {w})
    (poly_ : poly G t a M p (N.biUnion (fun u => labels t (side G p u)))=
      poly G t b M w (T.biUnion (fun u => labels t (side G w u)))) :
    ∃ E : Equiv.Perm (Fin v),(∀ u,u∈N ↔ E u∈T) ∧ ∀ u∈N,branchCode G t a M p u=branchCode G t b M w (E u) := by
  rw [rooted_terminal_forest_product G ht t a M p N inN,rooted_terminal_forest_product G ht t b M w T inT] at poly_
  change charge a M {p}=charge b M {w} at hp
  rw [hp] at poly_
  have nz : term 0 (charge b M {w})≠0 := by simp [term]
  have eq := sub_left_inj.mp (mul_left_cancel₀ nz poly_)
  apply normalized_planted_factors_match N T _ _ _ _ (fun u _ => PlantedSpan.eval_one ..) (fun u _ => PlantedSpan.eval_one ..) eq
  · intro u hu; exact rooted_span_polynomial_arbitrary_stem_prime G ht t a M positive u _ (side_nonempty G ht t henum ((G.mem_neighborFinset p u).mp (inN hu)))
  · intro u hu; exact rooted_span_polynomial_arbitrary_stem_prime G ht t b M positive u _ (side_nonempty G ht t henum ((G.mem_neighborFinset w u).mp (inT hu)))


theorem transport (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (e : G ≃g G) (c : Fin v) :
    full G t (e c)=full G t c := by
  classical
  have per (i : Fin q) : ∃ j,t j=e (t i) := (hd _).mp
    ((e.degree_eq _).trans ((hd _).mpr ⟨i,rfl⟩))
  choose p hp using per
  have inj : Function.Injective p := by
    intro i j h
    exact t.injective (e.injective (by rw [←hp,←hp,h]))
  have bij := Finite.injective_iff_bijective.mp (image_injective inj)
  unfold full
  symm
  refine sum_bij (fun S _ => S.image p) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => bij.1 h) ?_ ?_
  · intro S _
    obtain ⟨U,h⟩:=bij.2 S
    exact ⟨U,mem_univ _,h⟩
  · intro S _
    have im : (S.image p).image t=(S.image t).image e := by
      rw [image_image,image_image]
      exact image_congr (fun i _ => hp i)
    have eq:=(AnchorOrbit.transport G ht e c c (S.image t))
    simp only [AnchorOrbit.measure,insert_idem] at eq
    rw [im,card_image_of_injective _ inj]
    unfold rootHull
    rw [eq]

theorem as_poly (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin 0 → Fin v) (p : Fin v) :
    full G t p=poly G t a 1 p univ + term 0 1 := by
  classical
  unfold full poly subs
  rw [powerset_univ,←sum_erase_add _ _ (mem_univ (∅ : Finset (Fin q)))]
  simp [charge,rootHull,PeripheralStar.oneHull G ht p]

end HubMoments

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint TerminalPaint HubMoments in
theorem fixed_core_interior_root_code_orbit {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (p w : Fin v) (pi : G.degree p≠1) (wi : G.degree w≠1) :
    full G t p=full G t w ↔ ∃ e : G ≃g G,e p=w := by
  classical
  constructor
  · intro eq
    let a : Fin 0 → Fin v:=Fin.elim0
    rw [as_poly G ht t a p,as_poly G ht t a w,add_left_inj] at eq
    have polyEq : poly G t a 1 p ((G.neighborFinset p).biUnion (fun u => labels t (side G p u)))=
      poly G t a 1 w ((G.neighborFinset w).biUnion (fun u => labels t (side G w u))) := by
      rwa [WholePorts.whole_tips G ht t hd p pi,WholePorts.whole_tips G ht t hd w wi]
    have root : charge a 1 {p}=charge a 1 {w}:=by simp [charge]
    obtain ⟨E,mem,Ec⟩:=HubMoments.forest_pair G ht t hd a a 1 (by decide) p w _ _ Subset.rfl Subset.rfl root polyEq
    obtain ⟨M⟩:=glue G ht (fun x => charge a 1 {x}) (fun x => charge a 1 {x}) p w _ _
      Subset.rfl Subset.rfl E mem root (fun u hu => TerminalPaint.match_side G ht t hd a a
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) 1 (by decide) p u w (E u)
      ((G.mem_neighborFinset ..).mp hu) ((G.mem_neighborFinset ..).mp ((mem u).mp hu)) (Ec u hu))
    rw [HubMoments.whole_region G ht p,HubMoments.whole_region G ht w] at M
    exact root_global G _ _ M
  · rintro ⟨e,rfl⟩
    exact (HubMoments.transport G ht t hd e p).symm
