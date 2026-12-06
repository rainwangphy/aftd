import AFTD.Prelude
import AFTD.Kb.Tcs.ArbitraryCoreCenteredTipIncidenceRank
import AFTD.Kb.Tcs.FixedCorePinnableTipOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank

/-!
# fixed_core_recognizable_sibling_orbit_nearest_one_rank

Topic: graphs   Node: bb1c982fab1b

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

On any known finite unit-edge core, suppose late cardinality and span identify one automorphism orbit of complements of sibling-tip groups at an interior hub. The original nearest-one two-time observations then determine every invariant nearest-one site weighting. The identifying group may have several indistinguishable tips and several indistinguishable copies.
-/

open Finset SimpleGraph Polynomial SaturatedSide
namespace RecognizableTipGroup
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem splitSum {R : Type*} [AddCommMonoid R] (B : Finset I) (f : Finset I → R) :
    (∑ S,f S)=∑ A∈B.powerset,∑ U∈Bᶜ.powerset,f (A∪U) := by
  classical
  rw [←sum_product']
  symm
  apply sum_bij (fun pair _ => pair.1∪pair.2)
  · intro _ _; exact mem_univ _
  · intro x hx y hy eq
    obtain ⟨h1,h2⟩:=mem_product.mp hx
    obtain ⟨h3,h4⟩:=mem_product.mp hy
    have a:=mem_powerset.mp h1; have b:=mem_powerset.mp h2
    have c:=mem_powerset.mp h3; have d:=mem_powerset.mp h4
    apply Prod.ext <;> ext i
    all_goals have e:=Finset.ext_iff.mp eq i; simp only [mem_union] at e
    · by_cases m:i∈B
      · have j : i∉x.2:=fun hj => (mem_compl.mp (b hj)) m
        have k : i∉y.2:=fun hk => (mem_compl.mp (d hk)) m
        simpa [j,k] using e
      · exact iff_of_false (fun hx => m (a hx)) (fun hy => m (c hy))
    · by_cases m:i∈B
      · exact iff_of_false (fun hx => (mem_compl.mp (b hx)) m) (fun hy => (mem_compl.mp (d hy)) m)
      · have j : i∉x.1:=fun hj => m (a hj)
        have k : i∉y.1:=fun hk => m (c hk)
        simpa [j,k] using e
  · intro S _
    refine ⟨(S∩B,S∩Bᶜ),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,?_⟩
    ext i; by_cases h:i∈B <;> simp [h]
  · simp

noncomputable def lifted (v : ℚ) : Code := Polynomial.C (Polynomial.C v)
noncomputable def total (b : I → ℚ) (S : Finset I) := ∑ i∈S,b i

theorem factor (B : Finset I) (b : I → ℚ) (f : Finset I → ℕ)
    (wb : ∀ i∈B,b i=0) (geo : ∀ A∈B.powerset,∀ U∈Bᶜ.powerset,f (A∪U)=f U+A.card)
    (D : Finset I → Prop) [DecidablePred D]
    (classify : ∀ A∈B.powerset,∀ U∈Bᶜ.powerset,D (A∪U) ↔ D A) :
    (∑ S : Finset I,if D S then lifted (total b S)*term S.card (f S) else 0)=
      (∑ A∈B.powerset,if D A then term A.card A.card else 0)*
      (∑ U∈Bᶜ.powerset,lifted (total b U)*term U.card (f U)) := by
  classical
  rw [splitSum B,sum_mul]
  apply sum_congr rfl; intro A hA
  rw [mul_sum]; apply sum_congr rfl; intro U hU
  have dis : Disjoint A U := disjoint_left.mpr (fun i hi hu => (mem_compl.mp (mem_powerset.mp hU hu)) (mem_powerset.mp hA hi))
  have wA : total b A=0:=sum_eq_zero (fun i hi => wb i (mem_powerset.mp hA hi))
  have w : total b (A∪U)=total b U:=by unfold total at *; rw [sum_union dis,wA,zero_add]
  simp only [classify A hA U hU]
  rw [w,geo A hA U hU,card_union_of_disjoint dis,Nat.add_comm A.card U.card,term_add]
  split_ifs <;> ring

private theorem nonzero (B : Finset I) (ne : B.Nonempty) :
    (∑ A∈B.powerset,if A.Nonempty then term A.card A.card else 0)≠0 := by
  intro eq
  have val:=congrArg (fun P : Code => (P.eval 2).eval 1) eq
  simp only [eval_finsetSum,apply_ite,eval_zero] at val
  have each (A : Finset I) : ((term A.card A.card).eval 2).eval 1=1 := by simp [term] <;> norm_num
  simp_rw [each] at val
  obtain ⟨i,hi⟩:=ne
  have hpos : 0<(∑ A∈B.powerset,if A.Nonempty then (1:ℚ) else 0) := by
    apply sum_pos' (fun _ _ => by split_ifs <;> norm_num)
    exact ⟨{i},mem_powerset.mpr (singleton_subset_iff.mpr hi),by simp⟩
  linarith

theorem complete (B : Finset I) (ne : B.Nonempty) (b : I → ℚ) (f : Finset I → ℕ)
    (wb : ∀ i∈B,b i=0) (geo : ∀ A∈B.powerset,∀ U∈Bᶜ.powerset,f (A∪U)=f U+A.card)
    (hit : (∑ S : Finset I,if (S∩B).Nonempty then lifted (total b S)*term S.card (f S) else 0)=0) :
    (∑ S : Finset I,lifted (total b S)*term S.card (f S))=0 := by
  classical
  have disj (A U : Finset I) (hA:A⊆B) (hU:U⊆Bᶜ) : (A∪U)∩B=A := by
    ext i
    by_cases h:i∈B
    · have n:i∉U:=fun hi => (mem_compl.mp (hU hi)) h
      simp [h,n]
    · have n:i∉A:=fun hi => h (hA hi)
      simp [h,n]
  have hf:=factor B b f wb geo (fun S => (S∩B).Nonempty)
    (fun A hA U hU => by rw [disj A U (mem_powerset.mp hA) (mem_powerset.mp hU),inter_eq_left.mpr (mem_powerset.mp hA)])
  rw [hf] at hit
  have hfac : (∑ A∈B.powerset,if (A∩B).Nonempty then term A.card A.card else 0)≠0 := by
    intro bad
    apply nonzero B ne
    calc
      _ = ∑ A∈B.powerset,if (A∩B).Nonempty then term A.card A.card else 0 := by
        apply sum_congr rfl; intro A hA; rw [inter_eq_left.mpr (mem_powerset.mp hA)]
      _ = 0 := bad
  have z:=(mul_eq_zero.mp hit).resolve_left hfac
  have full:=factor B b f wb geo (fun _ => True) (fun _ _ _ _ => Iff.rfl)
  simpa [z] using full
end RecognizableTipGroup

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord
namespace RecognizableTipGroup
variable {v q : ℕ}
private theorem relspan (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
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

theorem orbit_late (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (b : Fin q → ℚ)
    (bi : ∀ (e : G ≃g G) i j,e (t i)=t j → b i=b j)
    (raw : ∀ f : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S)=0)
    (T0 : Finset (Fin q))
    (pick : ∀ T : Finset (Fin q),T.card-1=T0.card-1 → observed G t T=observed G t T0 →
      ∃ (p : Equiv.Perm (Fin q)) (e : G ≃g G), (∀ i,t (p i)=e (t i)) ∧ T=T0.image p)
    (F : ℕ → ℕ → Code) :
    (∑ S∈T0.powerset,lifted (total b S)*F S.card (observed G t S))=0 := by
  classical
  let L:=univ.filter (fun T : Finset (Fin q) => T.card-1=T0.card-1 ∧ observed G t T=observed G t T0)
  let val (S : Finset (Fin q)):=lifted (total b S)*F S.card (observed G t S)
  let f (z : Key):=if z.2.1=T0.card-1 ∧ z.2.2.2=observed G t T0 then F (z.1+1) z.2.2.1 else 0
  have each (T : Finset (Fin q)) :
      (∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S))=
      if T∈L then ∑ S∈T.powerset,val S else 0 := by
    by_cases h:T.card-1=T0.card-1 ∧ observed G t T=observed G t T0
    · have inside:T∈L:=mem_filter.mpr ⟨mem_univ _,h⟩
      simp only [f,key,if_pos h,if_pos inside]
      apply sum_congr rfl; intro S _
      by_cases ne:S=∅
      · simp [ne,NearestOneWord.weight,NearestOneWord.liftQ,total,lifted,val]
      · have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
        rw [Nat.sub_add_cancel (by omega : 1≤S.card)]
        rfl
    · simp [f,key,L,h]
  have z:=raw f
  simp_rw [each] at z
  rw [←sum_filter] at z
  have sel : univ.filter (fun T => T∈L)=L:=by ext; simp
  rw [sel] at z
  have same (T : Finset (Fin q)) (hT:T∈L) : (∑ S∈T.powerset,val S)=∑ S∈T0.powerset,val S := by
    obtain ⟨p,e,he,rfl⟩:=pick T (mem_filter.mp hT).2.1 (mem_filter.mp hT).2.2
    have mapit (S : Finset (Fin q)) : val (S.image p)=val S := by
      unfold val total
      rw [sum_image (fun _ _ _ _ h => p.injective h),card_image_of_injective S p.injective,relspan G ht t p e he]
      have rep (i : Fin q) : b (p i)=b i := (bi e i (p i) (he i).symm).symm
      simp_rw [rep]
    symm
    apply sum_bij (fun S _ => S.image p)
    · intro S hS; exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hS))
    · intro S hS T hT eq; exact (image_injective p.injective) eq
    · intro S hS
      refine ⟨S.image p.symm,mem_powerset.mpr ?_,?_⟩
      · rintro i hi; obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
        obtain ⟨k,hk,rfl⟩:=mem_image.mp ((mem_powerset.mp hS) hj)
        simpa using hk
      · simp [image_image]
    · intro S _; exact (mapit S).symm
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at z
  have positive : 0<L.card:=card_pos.mpr ⟨T0,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast positive.ne')
end RecognizableTipGroup

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord
namespace RecognizableTipGroup
variable {v q : ℕ}
private theorem at_late (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (b : Fin q → ℚ)
    (raw : ∀ f : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S)=0)
    (T0 : Finset (Fin q)) (pick : ∀ T : Finset (Fin q),
      T.card-1=T0.card-1 ∧ observed G t T=observed G t T0 ↔ T=T0) (F : ℕ → ℕ → Code) :
    (∑ S∈T0.powerset,lifted (total b S)*F S.card (observed G t S))=0 := by
  classical
  let f (z : Key) := if z.2.1=T0.card-1 ∧ z.2.2.2=observed G t T0 then F (z.1+1) z.2.2.1 else 0
  have h:=raw f
  have inner (T : Finset (Fin q)) :
      (∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S))=
        if T=T0 then ∑ S∈T.powerset,lifted (total b S)*F S.card (observed G t S) else 0 := by
    simp only [f,key,pick]
    split_ifs with e
    · apply sum_congr rfl; intro S _
      by_cases ne:S=∅
      · simp [ne,NearestOneWord.weight,NearestOneWord.liftQ,total,lifted]
      · have cc:=card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
        rw [Nat.sub_add_cancel (by omega : 1≤S.card)]
        rfl
    · simp
  simp_rw [inner] at h
  simpa using h

private theorem hit_rows (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (b : Fin q → ℚ)
    (raw : ∀ f : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (weight b S)*f (key G t T S)=0)
    (B : Finset (Fin q)) (hq : 2≤q)
    (exterior : ∀ F : ℕ → ℕ → Code,(∑ S∈Bᶜ.powerset,lifted (total b S)*F S.card (observed G t S))=0)
    (F : ℕ → ℕ → Code) :
    (∑ S : Finset (Fin q),if (S∩B).Nonempty then lifted (total b S)*F S.card (observed G t S) else 0)=0 := by
  classical
  have sel (T : Finset (Fin q)) :
      T.card-1=(univ : Finset (Fin q)).card-1 ∧ observed G t T=observed G t univ ↔ T=univ := by
    constructor
    · rintro ⟨h,_⟩; apply eq_univ_of_card
      simp only [card_univ,Fintype.card_fin] at h ⊢; omega
    · rintro rfl; simp
  have all_:=at_late G t b raw univ sel F
  rw [powerset_univ] at all_
  have no:=exterior F
  let V (S : Finset (Fin q)):=lifted (total b S)*F S.card (observed G t S)
  have hh (S : Finset (Fin q)) : ¬(S∩B).Nonempty ↔ S⊆Bᶜ := by
    simp [Finset.Nonempty,Finset.subset_iff]
  have set : univ.filter (fun S : Finset (Fin q) => ¬(S∩B).Nonempty)=Bᶜ.powerset := by ext; simp [hh]
  have eq:=sum_filter_add_sum_filter_not (s:=(univ : Finset (Finset (Fin q)))) (fun S => (S∩B).Nonempty) V
  rw [set] at eq
  rw [←sum_filter]
  change ∑ x∈_,V x=0
  change ∑ x,V x=0 at all_
  change ∑ x∈Bᶜ.powerset,V x=0 at no
  rwa [no,add_zero,all_] at eq

private theorem sibling_geometry (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (c : Fin v) (B : Finset (Fin q))
    (own : ∀ i∈B,G.Adj (t i) c) :
    let f := fun S : Finset (Fin q) => (rootHull G c (S.image t)).card
    (∀ A∈B.powerset,∀ U∈Bᶜ.powerset,f (A∪U)=f U+A.card) ∧
    (∀ S : Finset (Fin q),(S∩B).Nonempty → observed G t S=f S) := by
  classical
  let f (S : Finset (Fin q)):=(rootHull G c (S.image t)).card
  have add (i : Fin q) (hi:i∈B) (U : Finset (Fin q)) (out:i∉U) : f (insert i U)=f U+1 := by
    have hne: t i≠c:=G.ne_of_adj (own i hi)
    have z:=PendantGeometry.add_tip G ht (own i hi) (hl i) (insert c (U.image t)) (insert_nonempty ..)
      (by simp [hne,t.injective.mem_finset_image,out])
    simpa only [f,rootHull,image_insert,insert_comm (a:=c) (b:=t i),insert_idem] using z
  change (∀ A∈B.powerset,∀ U∈Bᶜ.powerset,f (A∪U)=f U+A.card) ∧ (∀ S : Finset (Fin q),(S∩B).Nonempty → observed G t S=f S)
  constructor
  · intro A hA U hU
    have h:A⊆B:=mem_powerset.mp hA
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A out ih =>
      obtain ⟨hi,sub⟩:=insert_subset_iff.mp h
      have nu:i∉U:=fun e => (mem_compl.mp (mem_powerset.mp hU e)) hi
      rw [insert_union,add i hi _ (by simp [out,nu]),ih (mem_powerset.mpr sub) sub,card_insert_of_notMem out]
      omega
  · intro S mem
    obtain ⟨i,hi⟩:=mem
    obtain ⟨hin,hb⟩:=mem_inter.mp hi
    let U:=S.erase i
    have eq:S=insert i U:=(insert_erase hin).symm
    have no:i∉U:=notMem_erase i S
    rw [eq,add i hb U no]
    by_cases empty:U=∅
    · simp [empty,observed,f,rootHull,tree_metric_hull,ht.connected.dist_eq_zero_iff,G.dist_comm]
      have one : (univ.filter fun x : Fin v => c=x)={c}:=by ext x; simp [eq_comm]
      simp [one]
    · have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      have sz:(insert i U).card≠1:=by rw [card_insert_of_notMem no]; omega
      rw [observed,if_neg sz,PuncturedTerminal.span,image_insert]
      exact PendantGeometry.add_tip G ht (own i hb) (hl i) _ ((nonempty_iff_ne_empty.mpr empty).image t)
        (fun h => no (t.injective.mem_finset_image.mp h))
end RecognizableTipGroup

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord
namespace RecognizableTipGroup
private theorem zero_inside {I : Type*} [Fintype I] [DecidableEq I] (B : Finset I) (b : I → ℚ)
    (same : ∀ i∈B,∀ j∈B,b i=b j)
    (z : (∑ S : Finset I,if (S∩B).Nonempty then lifted (total b S)*(if S.card=1 then 1 else 0) else 0)=0) :
    ∀ i∈B,b i=0 := by
  classical
  have val (S : Finset I) :
      (if (S∩B).Nonempty then lifted (total b S)*(if S.card=1 then 1 else 0) else 0)=
      if S.card=1 then (if (S∩B).Nonempty then lifted (total b S) else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [val] at z
  rw [←sum_filter] at z
  have sets : (univ.filter (fun S : Finset I => S.card=1))=(univ : Finset I).powersetCard 1 := by ext; simp
  rw [sets,powersetCard_one] at z
  simp [total] at z
  intro i hi
  have mask (j : I) : (if j∈B then lifted (b j) else 0)=if j∈B then lifted (b i) else 0 := by
    split_ifs with h; exact congrArg lifted (same j h i hi); rfl
  have one (j : I) : ({j}∩B).Nonempty ↔ j∈B := by simp [Finset.Nonempty]
  simp_rw [one] at z
  have reduced : (∑ j,if j∈B then lifted (b j) else 0)=0 := by exact z
  simp_rw [mask] at reduced
  rw [←sum_filter] at reduced
  have inB : univ.filter (fun j => j∈B)=B := by ext; simp
  rw [inB,sum_const,nsmul_eq_mul,mul_eq_zero] at reduced
  have hpos := card_pos.mpr (show B.Nonempty from ⟨i,hi⟩)
  have h : lifted (b i)=0:=reduced.resolve_left (by exact_mod_cast hpos.ne')
  simpa [lifted] using h

private theorem to_marked {I : Type*} [Fintype I] [DecidableEq I] (f : Finset I → ℕ) (b : I → ℚ)
    (zero_ : (∑ S : Finset I,lifted (total b S)*term S.card (f S))=0) :
    TipIncidence.marked univ f b=0 := by
  have e : (X-1 : Code)*TipIncidence.marked univ f b =
      ∑ S : Finset I,lifted (total b S)*term S.card (f S) := by
    unfold TipIncidence.marked
    rw [powerset_univ,mul_sum,←sum_erase_add _ _ (mem_univ (∅ : Finset I))]
    simp only [total,sum_empty,lifted,map_zero,zero_mul,add_zero]
    apply sum_congr rfl; intro S hS
    have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS))
    have eq : (X-1 : Code)*term (S.card-1) (f S)=term S.card (f S) := by
      unfold term
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤S.card)]
    rw [mul_left_comm,eq]
    rfl
  have non : (X-1 : Code)≠0 := by intro h; have eq:=congrArg (fun P : Code => P.eval 0) h; simp at eq
  exact (mul_eq_zero.mp (e.trans zero_)).resolve_left non
end RecognizableTipGroup

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord in
open RecognizableTipGroup in
theorem fixed_core_recognizable_sibling_orbit_nearest_one_rank {v q : ℕ}
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (hq : 2≤q) (B : Finset (Fin q)) (ne : B.Nonempty)
    (c : Fin v) (interior : G.degree c≠1) (own : ∀ i∈B,G.Adj (t i) c)
    (pick : ∀ T : Finset (Fin q),T.card-1=Bᶜ.card-1 → observed G t T=observed G t Bᶜ →
      ∃ (p : Equiv.Perm (Fin q)) (e : G ≃g G), (∀ i,t (p i)=e (t i)) ∧ T=Bᶜ.image p)
    (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x)
    (supp : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) : ∀ x,a x=0 := by
  classical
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
  have hrow:=hit_rows G t b raw B hq (orbit_late G ht t b bi raw Bᶜ pick)
  have hub (i) (hi:i∈B) : c=N i:=leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ (own i hi)
  have wb:=zero_inside B b (fun i hi j hj => congrArg a ((hub i hi).symm.trans (hub j hj)))
    (hrow (fun k _ => if k=1 then 1 else 0))
  let f (S : Finset (Fin q)):=(rootHull G c (S.image t)).card
  obtain ⟨geo,hitspan⟩:=sibling_geometry G ht t hl c B own
  have h:=hrow term
  have equal (S : Finset (Fin q)) :
      (if (S∩B).Nonempty then lifted (total b S)*term S.card (observed G t S) else 0)=
      if (S∩B).Nonempty then lifted (total b S)*term S.card (f S) else 0 := by
    by_cases h:(S∩B).Nonempty
    · rw [if_pos h,if_pos h,hitspan S h]
    · rw [if_neg h,if_neg h]
  simp_rw [equal] at h
  have zs:=arbitrary_core_centered_tip_incidence_rank G ht t hd c interior b bi
    (to_marked f b (complete B ne b f wb geo h))
  intro x; by_contra hx
  obtain ⟨i,hi⟩:=supp x hx
  exact hx ((congrArg a ((hn i x).mp hi)).trans (zs i))
