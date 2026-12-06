import AFTD.Prelude
import AFTD.Kb.Tcs.ArbitraryCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt

/-!
# fixed_core_pinnable_tip_orbit_nearest_one_rank

Topic: graphs   Node: 56690ea484be

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

At distance one on any known unit tree, the two-time nearest-terminal histogram has full invariant rank whenever coefficients on nested unweighted size-span cells recover the intersection count of the early set with a single terminal orbit. The coefficients depend only on the known core.
-/

open Finset SimpleGraph Polynomial SaturatedSide NearestOneWord
namespace TerminalSelector
variable {v q : ℕ}
noncomputable def test (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (b : Fin q → ℚ)
    (F : ℕ → ℕ → Code) (i : Fin q) : Code :=
  ∑ S : Finset (Fin q),if i∈S then liftQ (weight b S)*F (S.card-1) (observed G t S) else 0
noncomputable def isSelector (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (O : Finset (Fin q))
    (C : Key → ℚ) := ∀ S : Finset (Fin q),S.Nonempty →
      (∑ T : Finset (Fin q),if S⊆T then C (key G t T S) else 0)=((O∩S).card : ℚ)

theorem extract (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (b : Fin q → ℚ)
    (raw : ∀ f : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S)=0)
    (O : Finset (Fin q)) (C : Key → ℚ) (sel : isSelector G t O C) (F : ℕ → ℕ → Code) :
    ∑ i∈O,test G t b F i=0 := by
  classical
  let f (z : Key):=liftQ (C z)*F z.1 z.2.2.1
  let val (S : Finset (Fin q)):=liftQ (weight b S)*F (S.card-1) (observed G t S)
  have swap (T : Finset (Fin q)) : (∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S))=
      ∑ S : Finset (Fin q),if S⊆T then liftQ (C (key G t T S))*val S else 0 := by
    have ee : (univ.filter (fun S : Finset (Fin q) => S⊆T))=T.powerset := by ext; simp
    rw [←sum_filter,ee]
    apply sum_congr rfl; intro S _
    simp only [f,val,key]
    ring
  have raw_:=raw f
  rw [sum_congr rfl (fun T _ => swap T),sum_comm] at raw_
  have one (S : Finset (Fin q)) :
      (∑ T : Finset (Fin q),if S⊆T then liftQ (C (key G t T S))*val S else 0)=
      ∑ i∈O,if i∈S then val S else 0 := by
    by_cases ne:S.Nonempty
    · have eq:=congrArg (fun y : ℚ => liftQ y*val S) (sel S ne)
      simp only [liftQ,map_sum,apply_ite,map_zero,sum_mul,ite_mul,zero_mul] at eq
      unfold liftQ
      rw [eq,←sum_filter]
      have h : O.filter (fun i => i∈S)=O∩S := filter_mem_eq_inter ..
      rw [h,sum_const,nsmul_eq_mul]
      simp [liftQ]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [val,NearestOneWord.weight,liftQ]
  simp_rw [one] at raw_
  rw [sum_comm] at raw_
  exact raw_
end TerminalSelector

open Finset SimpleGraph Polynomial SaturatedSide NearestOneWord
namespace TerminalSelector
variable {v q : ℕ}

private theorem relabel (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (e : G ≃g G) :
    ∃ p : Equiv.Perm (Fin q),∀ i,t (p i)=e (t i) := by
  have exists_ (i : Fin q) : ∃ j,t j=e (t i) := (hd _).mp (by rw [e.degree_eq]; exact (hd _).mpr ⟨i,rfl⟩)
  choose f hf using exists_
  have inj : Function.Injective f := by
    intro i j eq
    apply t.injective; apply e.injective
    rw [←hf,←hf,eq]
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj),hf⟩

private theorem relabeled_span (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (p : Equiv.Perm (Fin q)) (e : G ≃g G) (he : ∀ i,t (p i)=e (t i)) (S : Finset (Fin q)) :
    observed G t (S.image p)=observed G t S := by
  classical
  unfold observed
  rw [card_image_of_injective S p.injective]
  by_cases k : S.card=1
  · simp [k]
  · rw [if_neg k,if_neg k]
    unfold PuncturedTerminal.span
    have im : (S.image p).image t=(S.image t).image e := by
      rw [image_image,image_image]; exact image_congr (fun i _ => he i)
    rw [im]
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi⟩:=ne
      have mem := mem_image_of_mem t hi
      have out:=AnchorOrbit.transport G ht e (t i) (t i) (S.image t)
      simpa only [AnchorOrbit.measure,insert_eq_of_mem mem,insert_eq_of_mem (mem_image_of_mem e mem)] using out
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem permuted (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (b : Fin q → ℚ)
    (inv : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    {r j : Fin q} (e : G ≃g G) (er : e (t r)=t j) (F : ℕ → ℕ → Code) :
    test G t b F j=test G t b F r := by
  classical
  obtain ⟨f,hf⟩:=relabel G t hd e
  have fj : f r=j:=t.injective ((hf r).trans er)
  have wt (S : Finset (Fin q)) : NearestOneWord.weight b (S.image f)=NearestOneWord.weight b S := by
    unfold NearestOneWord.weight
    rw [sum_image (fun _ _ _ _ h => f.injective h)]
    exact sum_congr rfl (fun i _ => (inv e i (f i) (hf i).symm).symm)
  unfold test
  rw [←f.finsetCongr.sum_comp (fun S => if j∈S then liftQ (NearestOneWord.weight b S)*F (S.card-1) (observed G t S) else 0)]
  apply sum_congr rfl; intro S _
  change (if j∈S.map f.toEmbedding then _ else _)=_
  rw [map_eq_image]
  change (if j∈S.image f then liftQ (NearestOneWord.weight b (S.map f.toEmbedding))*F _ _ else 0)=_
  simp only [Equiv.finsetCongr_apply,map_eq_image,Equiv.coe_toEmbedding,←fj,f.injective.mem_finset_image,wt,card_image_of_injective _ f.injective,relabeled_span G ht t f e hf]
  
theorem pin (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (b : Fin q → ℚ)
    (inv : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (raw : ∀ f : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (NearestOneWord.weight b S)*f (key G t T S)=0)
    (O : Finset (Fin q)) (r : Fin q) (hr : r∈O) (orbit : ∀ j∈O,∃ e : G ≃g G,e (t r)=t j)
    (C : Key → ℚ) (sel : isSelector G t O C) (F : ℕ → ℕ → Code) : test G t b F r=0 := by
  have z:=extract G t b raw O C sel F
  have same (j) (hj : j∈O) : test G t b F j=test G t b F r := by
    obtain ⟨e,he⟩:=orbit j hj; exact permuted G ht t hd b inv e he F
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast (card_pos.mpr (show O.Nonempty from ⟨r,hr⟩)).ne')
end TerminalSelector

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord
namespace TerminalSelector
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


theorem pinned_tip {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (r : Fin q) (b : Fin q → ℚ)
    (inv : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j) (zero_ : ∀ F,test G t b F r=0) :
    ∀ i,b i=0 := by
  classical
  let L:=(univ : Finset (Fin q)).erase r
  have expand (F : ℕ → ℕ → SaturatedSide.Code) : (∑ U∈L.powerset,liftQ (NearestOneWord.weight b (insert r U))*
      F ((insert r U).card-1) (observed G t (insert r U)))=0 := by
    rw [←zero_ F]
    unfold test
    rw [←sum_filter,←powerset_univ,←insert_sum univ r (mem_univ _)]
  have small:=expand (fun k _ => if k=0 then 1 else 0)
  have sr : b r=0 := by
    rw [sum_eq_single ∅] at small
    · simpa [liftQ,NearestOneWord.weight] using small
    · intro U hu nu
      have out:r∉U:=fun h => notMem_erase r univ (mem_powerset.mp hu h)
      have cc:U.card≠0:=card_ne_zero.mpr (nonempty_iff_ne_empty.mpr nu)
      simp [card_insert_of_notMem out,cc]
    · simp [L]
  have tip := (hd (t r)).mpr ⟨r,rfl⟩
  obtain ⟨p,ep,_⟩:=degree_eq_one_iff_existsUnique_adj.mp tip
  let f (U : Finset (Fin q)):=(rootHull G p (U.image t)).card
  let F (k w : ℕ) : Code:=if k=0 then 0 else term (k-1) (w-1)
  have z:=expand F
  have m0 : TipIncidence.marked L f b=0 := by
    unfold TipIncidence.marked
    have extra := sum_erase_add L.powerset (fun U => liftQ (NearestOneWord.weight b (insert r U))*F ((insert r U).card-1) (observed G t (insert r U))) (mem_powerset.mpr (empty_subset L))
    have empty : liftQ (NearestOneWord.weight b (insert r ∅))*F ((insert r (∅ : Finset (Fin q))).card-1) (observed G t (insert r ∅))=0 := by simp [F]
    simp only [empty,add_zero] at extra
    rw [←z,←extra]
    apply sum_congr rfl
    intro U hu
    have out:r∉U:=fun h => notMem_erase r univ (mem_powerset.mp (mem_erase.mp hu).2 h)
    have ne:=nonempty_iff_ne_empty.mpr (ne_of_mem_erase hu)
    have hu1:U.card≠0:=card_ne_zero.mpr ne
    have n1:(insert r U).card≠1:=by rw [card_insert_of_notMem out]; omega
    have geo : observed G t (insert r U)=f U+1 := by
      rw [observed,if_neg n1,PuncturedTerminal.span,image_insert]
      exact PendantGeometry.add_tip G ht ep tip _ (ne.image t) (fun hi => out (t.injective.mem_finset_image.mp hi))
    simp [F,card_insert_of_notMem out,hu1,geo,NearestOneWord.weight,sr,out,TipIncidence.liftQ,liftQ]
  have eq:=PendantGeometry.labels_eq G ht t ep tip
  have vanish:=arbitrary_core_planted_tip_incidence_rank G ht t hd (t r) p ep b inv (eq ▸ m0)
  intro i
  by_cases ir:i=r
  · exact ir ▸ sr
  · exact vanish i (eq ▸ mem_erase.mpr ⟨ir,mem_univ _⟩)
end TerminalSelector

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord TerminalSelector in
theorem fixed_core_pinnable_tip_orbit_nearest_one_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (O : Finset (Fin q)) (r : Fin q) (hr : r∈O) (orbit : ∀ j∈O,∃ e : G ≃g G,e (t r)=t j)
    (C : Key → ℚ) (sel : isSelector G t O C)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x)
    (supp : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) : ∀ x,a x=0 := by
  have hl (i : Fin q) := (hd (t i)).mpr ⟨i,rfl⟩
  have ex (i : Fin q) := (degree_eq_one_iff_existsUnique_adj.mp (hl i)).exists
  choose N hN using ex
  have hn (i) (x : Fin v) : G.dist x (t i)=1 ↔ x=N i := by
    rw [G.dist_comm,dist_eq_one_iff_adj]
    exact ⟨fun e => leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ e,fun e => e ▸ hN i⟩
  let b:=fun i => a (N i)
  have bi (e : G ≃g G) (i j) (he : e (t i)=t j) : b i=b j := by
    have ha:=e.map_rel_iff.mpr (hN i)
    rw [he] at ha
    exact (inv e (N i)).symm.trans (congrArg a (leaf_first_step_distance_unique_neighbor G _ _ (hl j) (hN j) _ ha))
  have raw:=fixed_core_nearest_one_terminal_incidence_tests G ht t hl N hn a zero_
  have z:=pinned_tip G ht t hd r b bi (pin G ht t hd b bi raw O r hr orbit C sel)
  intro x; by_contra h
  obtain ⟨i,hi⟩:=supp x h
  exact h ((congrArg a ((hn i x).mp hi)).trans (z i))
