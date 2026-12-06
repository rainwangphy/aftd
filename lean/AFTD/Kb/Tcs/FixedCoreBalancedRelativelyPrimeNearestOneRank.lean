import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreBalancedCutCrossingSubsetObservation
import AFTD.Kb.Tcs.ArbitraryCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.UnequalCutSignedTipIncidenceSeparation
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.TerminalNeighborPathContainedInOtherTerminalPath
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_balanced_relatively_prime_nearest_one_rank

Topic: graphs   Node: 63ee1de6b858

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On any fixed core with a balanced terminal split, the distance-one opening rank holds if the nonempty rooted span polynomials of its two sides, divided by one terminal activity, are relatively prime over the rational length-function field. A nonzero length-only Bezout combination expresses the criterion directly on the known unweighted tree.
-/

open Finset Polynomial SaturatedSide TipIncidence MarkedPairSplit
namespace BalancedBezout
variable {q : ℕ}
noncomputable def normal (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) : Code :=
  ∑ U∈subs L,term (U.card-1) (f U)

private theorem deg_term (k d : ℕ) : (term k d).natDegree=k := by
  have h:((X : Code)-1).natDegree=1:=by simpa using natDegree_X_sub_C (1 : ℚ[X])
  simp only [term,natDegree_mul_C (pow_ne_zero d X_ne_zero),natDegree_pow,h,mul_one]

private theorem top_term (k d : ℕ) : (term k d).coeff k=(X : ℚ[X])^d := by
  conv_lhs => arg 2; rw [←deg_term k d]
  rw [coeff_natDegree]
  simp only [term,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C]
  have h:(((X : Code)-1)).Monic:=by simpa using monic_X_sub_C (1 : ℚ[X])
  rw [h,one_pow,one_mul]

theorem normal_degree (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) (h : 2≤L.card) :
    (normal L f).natDegree=L.card-1 := by
  have top : (normal L f).coeff (L.card-1)=(X : ℚ[X])^(f L) := by
    rw [normal,finsetSum_coeff,sum_eq_single L,top_term]
    · intro U hu ne; apply coeff_eq_zero_of_natDegree_lt; rw [deg_term]
      have less:=card_lt_card (ssubset_of_subset_of_ne (mem_subs.mp hu).2 ne); omega
    · exact fun no => (no (mem_subs.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩)).elim
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (top ▸ pow_ne_zero _ X_ne_zero)
  exact natDegree_sum_le_of_forall_le _ _ (fun U hu => by
    rw [deg_term]; exact Nat.sub_le_sub_right (card_le_card (mem_subs.mp hu).2) 1)

private theorem centered_degree (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) (b : Fin q → ℚ) (h : 2≤L.card) :
    (marked L f b-TipIncidence.liftQ (∑ i∈L,b i)*normal L f).natDegree < L.card-1 := by
  classical
  let C:=TipIncidence.liftQ (∑ i∈L,b i)
  have val : marked L f b-C*normal L f=∑ U∈(subs L).erase L,(TipIncidence.liftQ (∑ i∈U,b i)-C)*term (U.card-1) (f U) := by
    rw [marked,normal,mul_sum]
    change (∑ U∈subs L,TipIncidence.liftQ (∑ i∈U,b i)*term (U.card-1) (f U))-(∑ U∈subs L,C*term (U.card-1) (f U))=_
    rw [←sum_sub_distrib]
    change (∑ U∈subs L,_)=_
    have z:=sum_erase_add (subs L) (fun U => (TipIncidence.liftQ (∑ i∈U,b i)-C)*term (U.card-1) (f U))
      (mem_subs.mpr ⟨card_pos.mp (by omega),Subset.rfl⟩)
    simp only [C,sub_self,zero_mul,add_zero] at z
    rw [z]; apply sum_congr rfl; intro U _; ring
  change (marked L f b-C*normal L f).natDegree<_
  rw [val]
  have le_ : (∑ U∈(subs L).erase L,(TipIncidence.liftQ (∑ i∈U,b i)-C)*term (U.card-1) (f U)).natDegree≤L.card-2 := by
    apply natDegree_sum_le_of_forall_le; intro U hu
    have less:=card_lt_card (ssubset_of_subset_of_ne (mem_subs.mp (mem_erase.mp hu).2).2 (mem_erase.mp hu).1)
    have eq : TipIncidence.liftQ (∑ i∈U,b i)-C=Polynomial.C (Polynomial.C ((∑ i∈U,b i)-(∑ i∈L,b i))) := by simp [TipIncidence.liftQ,C]
    rw [eq]; apply (natDegree_C_mul_le ..).trans; rw [deg_term]; omega
  omega

noncomputable def atOne : Code →+* ℚ := (evalRingHom (1 : ℚ)).comp (evalRingHom (1 : ℚ[X]))

private theorem eval_term (k d : ℕ) : atOne (term k d)=if k=0 then 1 else 0 := by
  by_cases h:k=0 <;> simp [atOne,term,h]

theorem eval_normal (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) :
    atOne (normal L f)=L.card := by
  classical
  rw [normal,map_sum]
  have eq (U) (h:U∈subs L) : atOne (term (U.card-1) (f U))=if U.card=1 then (1:ℚ) else 0 := by
    have pos:=card_pos.mpr (mem_subs.mp h).1
    by_cases one:U.card=1
    · simp [eval_term,one]
    · simp [eval_term,one,show U.card-1≠0 by omega]
  rw [sum_congr rfl eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  have same : (subs L).filter (fun U => U.card=1)=L.image (fun i => {i}) := by
    ext U; simp only [mem_filter,mem_subs,mem_image]
    constructor
    · rintro ⟨⟨_,su⟩,one⟩; obtain ⟨i,rfl⟩:=card_eq_one.mp one; exact ⟨i,su (mem_singleton_self _),rfl⟩
    · rintro ⟨i,hi,rfl⟩; simp [hi]
  rw [same,card_image_of_injective _ singleton_injective]

theorem eval_marked (L : Finset (Fin q)) (f : Finset (Fin q) → ℕ) (b : Fin q → ℚ) :
    atOne (marked L f b)=∑ i∈L,b i := by
  classical
  rw [marked,map_sum]
  have eq (U) (h:U∈subs L) : atOne (TipIncidence.liftQ (∑ i∈U,b i)*term (U.card-1) (f U))=
      if U.card=1 then ∑ i∈U,b i else 0 := by
    have pos:=card_pos.mpr (mem_subs.mp h).1
    rw [map_mul,eval_term]; by_cases one:U.card=1
    · simp [one,TipIncidence.liftQ,atOne]
    · simp [one,show U.card-1≠0 by omega]
  change (∑ U∈subs L,_)=_
  rw [sum_congr rfl eq,←sum_filter]
  symm; apply sum_bij (fun i _ => {i})
  · intro i hi; exact mem_filter.mpr ⟨mem_subs.mpr ⟨singleton_nonempty _,singleton_subset_iff.mpr hi⟩,card_singleton _⟩
  · intro i _ j _ h; exact singleton_injective h
  · intro U h; obtain ⟨i,rfl⟩:=card_eq_one.mp (mem_filter.mp h).2
    exact ⟨i,(mem_subs.mp (mem_filter.mp h).1).2 (mem_singleton_self _),rfl⟩
  · intro i _; simp

theorem recover {q : ℕ} (L R : Finset (Fin q)) (f g : Finset (Fin q) → ℕ) (b : Fin q → ℚ)
    (h : 2≤L.card) (cop : ∃ U V : Code,∃ D : ℚ[X],D≠0 ∧ U*normal L f+V*normal R g=Polynomial.C D)
    (cross : marked L f b*normal R g+marked R g b*normal L f=0) : marked L f b=0 ∧ marked R g b=0 := by
  obtain ⟨U,V,D,dnz,bez⟩:=cop
  let B:=TipIncidence.liftQ (∑ i∈L,b i)
  let C:=marked L f b-B*normal L f
  have divides : normal L f ∣ Polynomial.C D*C:=by
    use U*C-V*(marked R g b+B*normal R g)
    rw [←bez]; dsimp only [C]; linear_combination V*cross
  have small : C.natDegree<(normal L f).natDegree:=by rw [normal_degree L f h];exact centered_degree L f b h
  have z : C=0:=by
    by_contra non
    have nz:Polynomial.C D*C≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr dnz) non
    exact (not_le_of_gt small) ((natDegree_le_of_dvd divides nz).trans (natDegree_C_mul_le ..))
  have left : marked L f b=B*normal L f:=sub_eq_zero.mp z
  have eval:=congrArg atOne left
  rw [eval_marked,map_mul,eval_normal] at eval
  have same:atOne B=(∑ i∈L,b i):=by simp [atOne,B,TipIncidence.liftQ]
  rw [same] at eval
  have wt:(∑ i∈L,b i)=0:=by
    have nz:(L.card:ℚ)≠1:=by exact_mod_cast (show L.card≠1 by omega)
    exact (mul_eq_zero.mp (show (∑ i∈L,b i)*((L.card:ℚ)-1)=0 by linear_combination -eval)).resolve_right (sub_ne_zero.mpr nz)
  have lz:marked L f b=0:=by simp [left,B,wt,TipIncidence.liftQ]
  rw [lz,zero_mul,zero_add] at cross
  have ne : normal L f≠0:=by intro e; have d:=normal_degree L f h; rw [e,natDegree_zero] at d;omega
  exact ⟨lz,(mul_eq_zero.mp cross).resolve_right ne⟩
end BalancedBezout

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck SaturatedCutMetric NearestOneWord BalancedHistory
namespace BalancedTransfer
variable {v q : ℕ}
private theorem rooted_hull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : G.IsTree) (S : Finset V) (r : V) (hr : r ∈ S) :
    tree_metric_hull G S = S.biUnion (coreMetricInterval G r) := by
  classical
  let T := S.biUnion (coreMetricInterval G r)
  have hsub : S ⊆ T := fun x hx => mem_biUnion.mpr ⟨x,hx,(core_interval_mem ..).mpr (by simp)⟩
  have hconn : (G.induce (T : Set V)).Connected := by
    apply G.induce_connected_of_patches r (hsub hr)
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
    refine ⟨{w | w ∈ p.support},fun w hw =>
      mem_biUnion.mpr ⟨z,hz,(core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hw)⟩,
      p.start_mem_support, (tree_metric_path_support ht hp).mpr ((core_interval_mem ..).mp hzy),?_⟩
    exact p.connected_induce_support _ _
  apply Finset.Subset.antisymm (tree_metric_hull_le_connected ht hconn hsub)
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp hy
  exact tree_metric_hull_mem.mpr ⟨r,hr,z,hz,(core_interval_mem ..).mp hzy⟩

private theorem anchored_nonempty {v q : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v) (hl : G.degree (t i)=1)
    (hx : G.Adj (t i) x) (S : Finset (Fin q)) (hi : i ∉ S) (hS : S.Nonempty) :
    TerminalCutDeck.anchoredHull G t x i S = PuncturedTerminal.span G t (insert i S) := by
  classical
  unfold TerminalCutDeck.anchoredHull PuncturedTerminal.span
  rw [rooted_hull G ht _ (t i) (mem_image_of_mem _ (mem_insert_self ..))]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_image,exists_exists_and_eq_and,
    core_interval_mem]
  constructor
  · intro h
    obtain ⟨j,hj,hz⟩ := h.elim
      (terminal_neighbor_path_contained_in_other_terminal_path G ht t i x hl hx S hi hS z) id
    exact ⟨j,mem_insert_of_mem hj,hz⟩
  · rintro ⟨j,hj,hz⟩
    rcases mem_insert.mp hj with rfl|hj
    · left
      rw [dist_self] at hz
      have h0 : G.dist (t j) z = 0 := by omega
      have he := ht.connected.dist_eq_zero_iff.mp h0
      rw [← he]; simp
    · exact Or.inr ⟨j,hj,hz⟩

private theorem anchored_empty {v q : ℕ} {G : SimpleGraph (Fin v)} [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (i : Fin q) (x : Fin v) (hx : G.Adj (t i) x) :
    TerminalCutDeck.anchoredHull G t x i ∅ = 2 := by
  classical
  have he : ((univ : Finset (Fin v)).filter fun z =>
       G.dist (t i) z + G.dist z x = G.dist (t i) x ∨
       ∃ j ∈ (∅ : Finset (Fin q)), G.dist (t i) z + G.dist z (t j) = G.dist (t i) (t j)) =
      coreMetricInterval G (t i) x := by ext z; simp [coreMetricInterval]
  unfold TerminalCutDeck.anchoredHull
  rw [he,core_interval_card G ht,dist_eq_one_iff_adj.mpr hx]


private theorem size_eq {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (i : Fin q) (hl : G.degree (t i)=1) {x : Fin v} (e : G.Adj (t i) x)
    (U : Finset (Fin q)) (hi : i∉U) : anchoredHull G t x i U=observed G t (insert i U) := by
  by_cases ne : U=∅
  · subst U; simp [observed,anchored_empty ht t i x e]
  · rw [anchored_nonempty ht t i x hl e U hi (nonempty_iff_ne_empty.mpr ne)]
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    simp [observed,card_insert_of_notMem hi,ne]

private theorem insert_sum {K R : Type*} [DecidableEq K] [AddCommMonoid R] (s : Finset K) (i : K)
    (hi : i∈s) (f : Finset K → R) :
    (∑ U∈(s.erase i).powerset,f (insert i U))=∑ T∈s.powerset.filter (fun T => i∈T),f T := by
  classical
  apply sum_bij (fun U _ => insert i U)
  · intro U h
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi ((mem_powerset.mp h).trans (erase_subset _ _))),mem_insert_self ..⟩
  · intro U hU W hW eq
    have au : i∉U := fun hu => notMem_erase i s (mem_powerset.mp hU hu)
    have aw : i∉W := fun hw => notMem_erase i s (mem_powerset.mp hW hw)
    simpa [au,aw] using congrArg (fun T : Finset K => T.erase i) eq
  · intro T h
    obtain ⟨sub,mem⟩ := mem_filter.mp h
    exact ⟨T.erase i,mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp sub)),insert_erase mem⟩
  · simp

theorem weighted (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (L R : Finset (Fin q))
    (hl : ∀ i,G.degree (t i)=1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ)
    (obs : ∀ k u,
      ∑ z∈earlyHistories G t 1 k u,a z.1.1*mixed L R (insert z.1.2 z.2)=0)
    (F : ℕ → ℕ → ℚ) :
    ∑ U : Finset (Fin q),(∑ i∈U,a (N i))*(mixed L R U*F (U.card-1) (observed G t U))=0 := by
  classical
  let J:=(univ : Finset (History v q)).filter (fun z => G.dist z.1.1 (t z.1.2)=1 ∧ z.2⊆univ.erase z.1.2)
  let key (z : History v q):=(z.2.card,(hullSet G t z.1.1 z.1.2 z.2).card)
  let W (z : History v q):=a z.1.1*(mixed L R (insert z.1.2 z.2)*F (key z).1 (key z).2)
  have bin (k u : ℕ) : J.filter (fun z => key z=(k,u))=earlyHistories G t 1 k u := by
    ext z; simp only [J,key,earlyHistories,mem_filter,mem_univ,true_and,Prod.mk.injEq,mem_powersetCard]; tauto
  have zero : ∑ z∈J,W z=0 := by
    rw [←sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem key hz) W]
    apply sum_eq_zero; rintro ⟨k,u⟩ _
    change (∑ z∈J.filter (fun z => key z=(k,u)),W z)=0
    have zero : (∑ z∈J.filter (fun z => key z=(k,u)),a z.1.1*mixed L R (insert z.1.2 z.2))=0 := by rw [bin];exact obs k u
    calc _ = (∑ z∈J.filter (fun z => key z=(k,u)),a z.1.1*mixed L R (insert z.1.2 z.2))*F k u := by
              rw [sum_mul]; apply sum_congr rfl; intro z hz
              simp only [W,(mem_filter.mp hz).2,mul_assoc]
         _=0 := by rw [zero,zero_mul]
  let B (U : Finset (Fin q)):=(mixed L R U*F (U.card-1) (observed G t U))
  have entry (i : Fin q) (S : Finset (Fin q)) (hs : S⊆univ.erase i) :
      W ((N i,i),S)=a (N i)*B (insert i S) := by
    have ni:i∉S:=fun h => notMem_erase i univ (hs h)
    have edge := (dist_eq_one_iff_adj.mp ((hn i (N i)).mpr rfl)).symm
    have hh : anchoredHull G t (N i) i S=(hullSet G t (N i) i S).card := by
      unfold anchoredHull; congr 1; ext z; simp [hullSet,pathSet]
    simp only [W,key,B,card_insert_of_notMem ni,Nat.add_sub_cancel,←hh,size_eq G ht t i (hl i) edge S ni]
  dsimp only [J] at zero
  rw [sum_filter] at zero
  simp only [Fintype.sum_prod_type] at zero
  rw [sum_comm] at zero
  have onlyN (i : Fin q) : (∑ x : Fin v,∑ S : Finset (Fin q),if G.dist x (t i)=1 ∧ S⊆univ.erase i then W ((x,i),S) else 0)=
      ∑ S∈(univ.erase i).powerset,a (N i)*B (insert i S) := by
    rw [sum_eq_single (N i)]
    · simp only [(hn i _).mpr rfl,true_and,←sum_filter]
      have ff : univ.filter (fun S : Finset (Fin q) => S⊆univ.erase i)=(univ.erase i).powerset := by ext; simp
      rw [ff]; exact sum_congr rfl (fun S hs => entry i S (mem_powerset.mp hs))
    · intro x _ neq; simp [hn,neq]
    · simp
  change (∑ i : Fin q,∑ x : Fin v,∑ S : Finset (Fin q),if G.dist x (t i)=1 ∧ S⊆univ.erase i then W ((x,i),S) else 0)=0 at zero
  have move (i : Fin q) : (∑ S∈(univ.erase i).powerset,a (N i)*B (insert i S))=∑ U : Finset (Fin q),if i∈U then a (N i)*B U else 0 := by
    simpa only [powerset_univ,sum_filter] using insert_sum univ i (mem_univ _) (fun U => a (N i)*B U)
  simp_rw [onlyN,move] at zero
  rw [sum_comm] at zero
  rw [←zero]
  apply sum_congr rfl; intro U _
  change (∑ i∈U,a (N i))*B U=_
  rw [sum_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
end BalancedTransfer

open Finset Polynomial SaturatedSide RecoverableCut MarkedPairSplit TipIncidence BalancedHistory BalancedBezout
namespace BalancedCross
variable {q : ℕ}
private theorem mono_zero (L R T : Finset (Fin q)) (h : T⊆L ∨ T⊆R) : mixed L R T=0:=if_pos h

private theorem one (L R : Finset (Fin q)) (dj : Disjoint L R) (f g len : Finset (Fin q) → ℕ) (b : Fin q → ℚ)
    (sp : ∀ U∈subs L,∀ W∈subs R,len (U∪W)=f U+g W) :
    (∑ T∈subs (L∪R),TipIncidence.liftQ ((∑ i∈T∩L,b i)*mixed L R T)*term (T.card-2) (len T))=
      marked L f b*normal R g := by
  classical
  let F (T : Finset (Fin q)):=TipIncidence.liftQ ((∑ i∈T∩L,b i)*mixed L R T)*term (T.card-2) (len T)
  have cross_ (U) (hu:U∈subs L) (W) (hw:W∈subs R) :
      F (U∪W)=(TipIncidence.liftQ (∑ i∈U,b i)*term (U.card-1) (f U))*term (W.card-1) (g W) := by
    have u:U⊆L:=(mem_subs.mp hu).2
    have w:W⊆R:=(mem_subs.mp hw).2
    obtain ⟨i,hi⟩:=(mem_subs.mp hu).1; obtain ⟨j,hj⟩:=(mem_subs.mp hw).1
    have iu:=card_pos.mpr (show U.Nonempty from ⟨i,hi⟩); have jw:=card_pos.mpr (show W.Nonempty from ⟨j,hj⟩)
    have no:¬(U∪W⊆L ∨ U∪W⊆R):=by
      rintro (s|s)
      · exact Finset.disjoint_left.mp dj (s (mem_union_right _ hj)) (w hj)
      · exact Finset.disjoint_left.mp dj (u hi) (s (mem_union_left _ hi))
    have inter:(U∪W)∩L=U:=by
      rw [union_inter_distrib_right,inter_eq_left.mpr u,Finset.disjoint_iff_inter_eq_empty.mp (dj.symm.mono_left w),union_empty]
    dsimp only [F]
    rw [inter,mixed,if_neg no,mul_one,sp U hu W hw,card_union_of_disjoint (dj.mono u w),
      show U.card+W.card-2=(U.card-1)+(W.card-1) by omega,term_add,mul_assoc]
  have eq:=cross_sum L R dj F _ _ cross_
  have l0 : (∑ T∈subs L,F T)=0:=by
    apply sum_eq_zero; intro T ht; simp [F,mono_zero L R T (Or.inl (mem_subs.mp ht).2),TipIncidence.liftQ]
  have r0 : (∑ T∈subs R,F T)=0:=by
    apply sum_eq_zero; intro T ht; simp [F,mono_zero L R T (Or.inr (mem_subs.mp ht).2),TipIncidence.liftQ]
  rw [l0,r0,zero_add,zero_add] at eq
  exact eq

theorem combine (L R : Finset (Fin q)) (dj : Disjoint L R) (cv:L∪R=univ)
    (f g len : Finset (Fin q) → ℕ) (b : Fin q → ℚ)
    (sp : ∀ U∈subs L,∀ W∈subs R,len (U∪W)=f U+g W)
    (obs : (∑ T : Finset (Fin q),TipIncidence.liftQ ((∑ i∈T,b i)*mixed L R T)*term (T.card-2) (len T))=0) :
    marked L f b*normal R g+marked R g b*normal L f=0 := by
  classical
  have sr (W) (hw:W∈subs R) (U) (hu:U∈subs L) : len (W∪U)=g W+f U:=by rw [union_comm,sp U hu W hw,add_comm]
  rw [←one L R dj f g len b sp,←one R L dj.symm g f len b sr,union_comm R L,←sum_add_distrib]
  let F (T : Finset (Fin q)):=TipIncidence.liftQ ((∑ i∈T,b i)*mixed L R T)*term (T.card-2) (len T)
  have all_ : (∑ T∈subs (L∪R),F T)=0 := by
    have eq:=sum_erase_add ((L∪R).powerset) F (mem_powerset.mpr (empty_subset _))
    have nil:F ∅=0:=by simp [F,TipIncidence.liftQ]
    rw [nil,add_zero] at eq
    calc _=∑ T∈(L∪R).powerset,F T := eq
         _=0 := by rw [cv,powerset_univ]; exact obs
  rw [←all_]
  apply sum_congr rfl; intro T ht
  have partition : T∩L ∪ (T∩R)=T:=by rw [←inter_union_distrib_left,cv,inter_univ]
  have dis : Disjoint (T∩L) (T∩R):=dj.mono inter_subset_right inter_subset_right
  have z:=sum_union (f:=b) dis
  rw [partition] at z
  have sym : mixed R L T=mixed L R T:=by unfold mixed; by_cases h:T⊆L ∨ T⊆R <;> simp [h,or_comm (a:=T⊆R) (b:=T⊆L)]
  dsimp only [F]; rw [sym,z,add_mul]; simp only [TipIncidence.liftQ,map_add,add_mul]
end BalancedCross

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace BalancedNearest
end BalancedNearest

set_option maxHeartbeats 650000 in
open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint in
theorem fixed_core_balanced_relatively_prime_nearest_one_rank {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (c p : Fin v) (edge : G.Adj c p)
    (size : (labels t (side G c p)).card=(labels t (side G p c)).card) (many : 2≤(labels t (side G c p)).card)
    (cop : ∃ U V : SaturatedSide.Code,∃ D : ℚ[X],D≠0 ∧
      U*BalancedBezout.normal (labels t (side G c p)) (fun T => (rootHull G p (T.image t)).card)+
      V*BalancedBezout.normal (labels t (side G p c)) (fun T => (rootHull G c (T.image t)).card)=Polynomial.C D)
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
  obtain ⟨m,n⟩:=BalancedBezout.recover L R f g b many cop z
  have left := arbitrary_core_planted_tip_incidence_rank G ht t hd c p edge b inv m
  have right_ := arbitrary_core_planted_tip_incidence_rank G ht t hd p c edge.symm b inv n
  intro x
  by_contra non
  obtain ⟨i,hi⟩ := support x non
  have mem : i∈L∪R := cov ▸ mem_univ i
  have z : b i=0 := (mem_union.mp mem).elim (left i) (right_ i)
  exact non ((congrArg a ((hn i x).mp hi)).trans z)
