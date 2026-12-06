import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreBalancedRelativelyPrimeNearestOneRank
import AFTD.Kb.Tcs.FixedCoreBalancedCutCrossingSubsetObservation
import AFTD.Kb.Tcs.ArbitraryCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.Code

/-!
# fixed_core_terminal_transitive_balanced_half_nearest_one_rank

Topic: graphs   Node: 3b577d036594

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For a balanced terminal cut with a terminal-transitive half, a single rational substitution for length can certify the original nearest-one rank even when the two half polynomials share factors. At that length the normalized code of the transitive half must be coprime to its uniform weighted response and must not divide the opposite normalized code.
-/

open Finset Polynomial SaturatedSide TipIncidence BalancedBezout
namespace TransitiveResponse
variable {q : ℕ}
noncomputable def specialize (z : ℚ) : Code →+* ℚ[X] := Polynomial.mapRingHom (evalRingHom z)
noncomputable def uniform (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) := marked L f (fun _ => 1)

theorem factor (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) (b : Fin q → ℚ) (r : ℚ) (same : ∀ i∈L,b i=r) :
    marked L f b=TipIncidence.liftQ r*uniform L f := by
  classical
  unfold uniform marked; rw [mul_sum]
  apply sum_congr rfl; intro U hu
  have inner : (∑ i∈U,b i)=r*(∑ _i∈U,(1:ℚ)):=by
    rw [sum_congr rfl (fun i hi => same i (mem_powerset.mp (mem_erase.mp hu).2 hi)),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm]
  rw [inner]; simp only [TipIncidence.liftQ,map_mul,mul_assoc]

theorem recover (L R : Finset (Fin q)) (f g : Finset (Fin q) → ℕ) (b : Fin q → ℚ)
    (many : 2≤L.card) (r : ℚ) (same : ∀ i∈L,b i=r) (z : ℚ)
    (cop : IsCoprime (specialize z (normal L f)) (specialize z (uniform L f)))
    (distinct : ¬ specialize z (normal L f) ∣ specialize z (normal R g))
    (cross : marked L f b*normal R g+marked R g b*normal L f=0) : marked L f b=0 ∧ marked R g b=0 := by
  have flat:=factor L f b r same
  have eq:=congrArg (specialize z) cross
  rw [flat] at eq
  simp only [map_add,map_mul,map_zero] at eq
  have scalar:specialize z (TipIncidence.liftQ r)=Polynomial.C r:=by simp [specialize,TipIncidence.liftQ]
  rw [scalar] at eq
  have rz:r=0:=by
    by_contra nz
    have div:specialize z (normal L f) ∣ specialize z (uniform L f)*specialize z (normal R g):=by
      use -Polynomial.C r⁻¹ * specialize z (marked R g b)
      have move := congrArg (fun p : ℚ[X] => Polynomial.C r⁻¹*p) eq
      simp only [mul_add,←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul,mul_zero] at move
      simp only [map_mul] at move
      linear_combination move
    exact distinct (cop.dvd_of_dvd_mul_left div)
  have left:marked L f b=0:=by simp [flat,rz,TipIncidence.liftQ]
  rw [left,zero_mul,zero_add] at cross
  have nz:normal L f≠0:=by intro h; have s:=normal_degree L f many;rw [h,natDegree_zero] at s;omega
  exact ⟨left,(mul_eq_zero.mp cross).resolve_right nz⟩
end TransitiveResponse

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace UniformHalf
end UniformHalf

set_option maxHeartbeats 650000 in
open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint in
theorem fixed_core_terminal_transitive_balanced_half_nearest_one_rank {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (c p : Fin v) (edge : G.Adj c p)
    (size : (labels t (side G c p)).card=(labels t (side G p c)).card) (many : 2≤(labels t (side G c p)).card)
    (trans : ∀ i∈labels t (side G c p),∀ j∈labels t (side G c p),∃ e : G ≃g G,e (t i)=t j)
    (z₀ : ℚ)
    (cop : IsCoprime (TransitiveResponse.specialize z₀ (BalancedBezout.normal (labels t (side G c p)) (fun T => (rootHull G p (T.image t)).card)))
      (TransitiveResponse.specialize z₀ (TransitiveResponse.uniform (labels t (side G c p)) (fun T => (rootHull G p (T.image t)).card))))
    (unequal : ¬TransitiveResponse.specialize z₀ (BalancedBezout.normal (labels t (side G c p)) (fun T => (rootHull G p (T.image t)).card)) ∣
      TransitiveResponse.specialize z₀ (BalancedBezout.normal (labels t (side G p c)) (fun T => (rootHull G c (T.image t)).card)))
    (a : Fin v → ℚ) (invariant : ∀ (e : G ≃g G) x,a (e x)=a x)
    (support : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) :
    ∀ x,a x=0 := by
  classical
  let L:=labels t (side G c p); let R:=labels t (side G p c)
  have cmp : Lᶜ=R := labels_compl G ht t edge
  have ln := side_nonempty G ht t hd edge; have rn := side_nonempty G ht t hd edge.symm
  have dj : Disjoint L R := cmp ▸ disjoint_compl_right
  have cov : L∪R=univ := cmp ▸ sup_compl_eq_top
  have inside {c p : Fin v} (e : G.Adj c p) (U : Finset (Fin q)) (hu : U⊆labels t (side G c p)) :
      rootHull G p (U.image t)⊆side G c p := by
    apply ReducedSide.hull_inside G ht e
    apply insert_subset (top_mem G e)
    rintro _ hx; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx; exact (mem_filter.mp (hu hi)).2
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht edge (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hl (i : Fin q) := (hd (t i)).mpr ⟨i,rfl⟩
  have ex (i : Fin q) := (degree_eq_one_iff_existsUnique_adj.mp (hl i)).exists
  choose N hN using ex
  have hn (i) (x : Fin v) : G.dist x (t i)=1 ↔ x=N i := by
    rw [G.dist_comm,dist_eq_one_iff_adj]
    exact ⟨fun e => leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ e,fun e => e ▸ hN i⟩
  let b:=fun i => a (N i)
  have inv (e : G ≃g G) (i j) (he : e (t i)=t j) : b i=b j := by
    have hadj := e.map_rel_iff.mpr (hN i)
    rw [he] at hadj
    have n := leaf_first_step_distance_unique_neighbor G _ _ (hl j) (hN j) _ hadj
    exact (invariant e (N i)).symm.trans (congrArg a n)
  let len:=NearestOneWord.observed G t
  let f (U : Finset (Fin q)):=(rootHull G p (U.image t)).card
  let g (W : Finset (Fin q)):=(rootHull G c (W.image t)).card
  have split_ (U) (hu : U∈subs L) (W) (hw : W∈subs R) : len (U∪W)=f U+g W := by
    have sz := card_union_of_disjoint (dj.mono (mem_subs.mp hu).2 (mem_subs.mp hw).2)
    have up := card_pos.mpr (mem_subs.mp hu).1; have wp := card_pos.mpr (mem_subs.mp hw).1
    have nn : (U∪W).card≠1 := by omega
    have es : Disjoint (side G c p) (side G p c):=by rw [←side_compl G ht edge]; exact disjoint_compl_right
    have hsplit:=SaturatedCutMetric.split G ht p c edge.symm (U.image t) (W.image t)
      ((mem_subs.mp hu).1.image _) ((mem_subs.mp hw).1.image _) (by
        rintro _ hx _ hy; obtain ⟨i,hi,rfl⟩:=mem_image.mp hx; obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
        exact sep i ((mem_subs.mp hu).2 hi) j ((mem_subs.mp hw).2 hj))
    simpa only [len,NearestOneWord.observed,if_neg nn,PuncturedTerminal.span,image_union,hsplit,
      card_union_of_disjoint (es.mono (inside edge U (mem_subs.mp hu).2) (inside edge.symm W (mem_subs.mp hw).2)),f,g]
  have obs : (∑ T : Finset (Fin q),TipIncidence.liftQ ((∑ i∈T,b i)*BalancedHistory.mixed L R T)*term (T.card-2) (len T))=0 := by
    ext i j
    have cell:=BalancedTransfer.weighted G ht t L R hl N hn a (fixed_core_balanced_cut_crossing_subset_observation G ht t hl edge size many a zero_)
      (fun k u => ((term (k-1) u).coeff i).coeff j)
    simp only [Polynomial.finsetSum_coeff,TipIncidence.liftQ,Polynomial.coeff_C_mul,Polynomial.coeff_zero]
    simpa only [b,len,Nat.sub_sub,one_add_one_eq_two,mul_assoc] using cell
  have z:=BalancedCross.combine L R dj cov f g len b split_ obs
  obtain ⟨i0,hi0⟩:=ln
  have same (i) (hi:i∈L) : b i=b i0 := by
    obtain ⟨e,eq⟩:=trans i hi i0 hi0
    exact inv e i i0 eq
  obtain ⟨m,n⟩:=TransitiveResponse.recover L R f g b many (b i0) same z₀ cop unequal z
  have left := arbitrary_core_planted_tip_incidence_rank G ht t hd c p edge b inv m
  have right_ := arbitrary_core_planted_tip_incidence_rank G ht t hd p c edge.symm b inv n
  intro x
  by_contra non
  obtain ⟨i,hi⟩ := support x non
  have mem : i∈L∪R := cov ▸ mem_univ i
  have z : b i=0 := (mem_union.mp mem).elim (left i) (right_ i)
  exact non ((congrArg a ((hn i x).mp hi)).trans z)
