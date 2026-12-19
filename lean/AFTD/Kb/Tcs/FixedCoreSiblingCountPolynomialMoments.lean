import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.SingleHubBinomialRowsSeparateTwoRootCodes
import AFTD.Kb.Tcs.FixedCoreRecognizableSiblingOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreSelectedStarExteriorReconstruction
import AFTD.Kb.Tcs.LeafFirstStepDistance
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.FixedCoreSingleNearestAnchorOrbitRank
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_sibling_count_polynomial_moments

Topic: graphs   Node: e69fe3c52c88

Provenance: helper lemma. Fixed-core reconstruction, arXiv:2612.02091v1, Conjecture 4.4 (OP-2803). Auxiliary result for the nearest-one two-time rank question.

For any tree with at least three sites, vanishing nearest-one two-time rows force the signed sum of the full rooted terminal polynomials to vanish separately in every positive terminal-neighbor count class. This step needs no invariance of the weights or orbit restriction.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric OrientedTreeSide CubicReconstruct NearestOneWord
namespace HubMoments
variable {v q : ℕ}

theorem sibling_geometry (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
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

def group (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (c : Fin v) := univ.filter (fun i : Fin q => G.Adj (t i) c)

theorem inside (hv : 3≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {u c : Fin v} (hu : G.degree u=1) (h : G.Adj u c) : G.degree c≠1 := by
  intro hc
  have sub : univ ⊆ ({u,c} : Finset (Fin v)) := by
    intro y _
    by_contra no
    simp only [mem_insert,mem_singleton,not_or] at no
    have f:=leaf_first_step_distance G ht.connected u c y hu h (Ne.symm no.1)
    have g:=leaf_first_step_distance G ht.connected c u y hc h.symm (Ne.symm no.2)
    omega
  have le:=card_le_card sub
  simp [G.ne_of_adj h] at le
  omega

theorem same_parent (hv : 3≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1)
    (N : Fin q → Fin v) (hN : ∀ i,G.Adj (t i) (N i))
    (S : Finset (Fin q)) (hs : S.Nonempty) (h : observed G t S=S.card+1) :
    ∃ c,S ⊆ group G t c := by
  by_cases single:S.card=1
  · obtain ⟨i,rfl⟩:=card_eq_one.mp single
    exact ⟨N i, singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hN i⟩)⟩
  rw [observed, if_neg single, PuncturedTerminal.span] at h
  have uniq : (tree_metric_hull G (S.image t) \ S.image t).card=1 := by
    rw [card_sdiff_of_subset (tree_metric_hull_extensive ..),h,card_image_of_injective _ t.injective]
    omega
  obtain ⟨c,hc⟩:=card_eq_one.mp uniq
  refine ⟨c,?_⟩
  intro i hi
  have pair : 1 < S.card := by have:=card_pos.mpr hs; omega
  obtain ⟨j,hj,ne⟩:=exists_mem_ne pair i
  have eq:N i=c := by
    rw [← mem_singleton, ←hc]
    refine mem_sdiff.mpr ⟨tree_metric_hull_mem.mpr ⟨t i,mem_image_of_mem t hi,t j,mem_image_of_mem t hj,?_⟩,?_⟩
    · rw [dist_eq_one_iff_adj.mpr (hN i)]
      exact (leaf_first_step_distance G ht.connected (t i) (N i) (t j) (hl i) (hN i) (t.injective.ne ne.symm)).symm
    · intro hm
      obtain ⟨z,_,hz⟩:=mem_image.mp hm
      exact inside hv G ht (hl i) (hN i) (hz ▸ hl z)
  exact mem_filter.mpr ⟨mem_univ _,eq ▸ hN i⟩

noncomputable def full (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) : Code :=
  ∑ T : Finset (Fin q),term T.card (rootHull G c (T.image t)).card

noncomputable def late (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (S : Finset (Fin q)) : Code :=
  ∑ T : Finset (Fin q),if S⊆T then term T.card (observed G t T) else 0

noncomputable def multiplier (k : ℕ) : Code := ∑ j∈range (k+1), k.choose j • term j j

theorem proportional (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (c : Fin v)
    (S : Finset (Fin q)) (hs : S.Nonempty) (h : S ⊆ group G t c) :
    observed G t S=S.card+1 ∧ multiplier S.card * late G t S = term S.card S.card * full G t c := by
  classical
  let f (U : Finset (Fin q)) := (rootHull G c (U.image t)).card
  have own (i) (hi:i∈S) : G.Adj (t i) c := (mem_filter.mp (h hi)).2
  obtain ⟨geo,hit⟩:=sibling_geometry G ht t hl c S own
  change ∀ A∈S.powerset,∀ U∈Sᶜ.powerset,f (A∪U)=f U+A.card at geo
  change ∀ T : Finset (Fin q),(T∩S).Nonempty → observed G t T=f T at hit
  have sS : S∈S.powerset:=mem_powerset.mpr Subset.rfl
  constructor
  · rw [hit S (by simpa using hs)]
    have one : f ∅=1 :=by simp [f,rootHull,PeripheralStar.oneHull G ht c]
    simpa [one,add_comm] using geo S sS ∅ (by simp)
  let R:=∑ U∈Sᶜ.powerset,term U.card (f U)
  have dis (A) (ha:A∈S.powerset) (U) (hu:U∈Sᶜ.powerset) : Disjoint A U :=
    disjoint_left.mpr (fun i hi hj => (mem_compl.mp (mem_powerset.mp hu hj)) (mem_powerset.mp ha hi))
  have pi : full G t c = multiplier S.card * R := by
    have eq : multiplier S.card = ∑ A∈S.powerset,term A.card A.card :=
      (sum_powerset_apply_card (fun n => term n n)).symm
    unfold full
    rw [RecognizableTipGroup.splitSum S,eq,sum_mul]
    apply sum_congr rfl; intro A ha
    unfold R
    rw [mul_sum]
    apply sum_congr rfl; intro U hu
    change term _ (f (A∪U))=_
    rw [geo A ha U hu,card_union_of_disjoint (dis A ha U hu),add_comm (f U),term_add]
  have la : late G t S = term S.card S.card * R := by
    unfold late
    rw [RecognizableTipGroup.splitSum S,sum_eq_single_of_mem S sS]
    · unfold R
      rw [mul_sum]
      apply sum_congr rfl; intro U hu
      rw [if_pos subset_union_left,hit _ (by obtain ⟨i,hi⟩:=hs; exact ⟨i,mem_inter.mpr ⟨mem_union_left _ hi,hi⟩⟩),
        geo S sS U hu,card_union_of_disjoint (dis S sS U hu),add_comm (f U),term_add]
    · intro A ha ne
      apply sum_eq_zero; intro U hu
      apply if_neg
      intro sub
      exact ne (Subset.antisymm (mem_powerset.mp ha) (fun i hi => (mem_union.mp (sub hi)).resolve_right
        (fun hj => (mem_compl.mp (mem_powerset.mp hu hj)) hi)))
  rw [pi,la,mul_left_comm]

theorem row (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (b : Fin q → ℚ)
    (raw : ∀ F : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (NearestOneWord.weight b S)*F (key G t T S)=0)
    (k : ℕ) (hk : 0<k) :
    (∑ S : Finset (Fin q),if S.card=k ∧ observed G t S=k+1 then liftQ (NearestOneWord.weight b S)*late G t S else 0)=0 := by
  classical
  let F (z : Key) := if z.1=k-1 ∧ z.2.2.1=k+1 then term (z.2.1+1) z.2.2.2 else 0
  have e:=raw F
  have allsub (T : Finset (Fin q)) : T.powerset=univ.filter (fun S => S⊆T) := by ext; simp
  simp_rw [allsub,sum_filter] at e
  rw [sum_comm] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl; intro S _
  by_cases empty : S=∅
  · simp [empty,Ne.symm (ne_of_gt hk),NearestOneWord.weight,liftQ]
  have pos:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  by_cases good : S.card=k ∧ observed G t S=k+1
  · rw [if_pos good,late,mul_sum]
    apply sum_congr rfl; intro T _
    by_cases sub:S⊆T
    · have le:=card_le_card sub
      simp [F,key,good.1,good.2,sub,Nat.sub_add_cancel (show 1≤T.card by omega)]
    · simp [sub]
  · rw [if_neg good]
    have no:¬(S.card-1=k-1 ∧ observed G t S=k+1):=by omega
    simp [F,key,no]

theorem contribution (hv : 3≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1)
    (N : Fin q → Fin v) (hN : ∀ i,G.Adj (t i) (N i))
    (a : Fin v → ℚ) (k : ℕ) (hk : 0<k) (S : Finset (Fin q)) :
    multiplier k * (if S.card=k ∧ observed G t S=k+1 then
      liftQ (NearestOneWord.weight (fun i => a (N i)) S)*late G t S else 0) =
    ((k : Code)*term k k) * ∑ c : Fin v,if S∈(group G t c).powersetCard k then
      liftQ (a c)*full G t c else 0 := by
  classical
  by_cases good : S.card=k ∧ observed G t S=k+1
  · have ne:=card_pos.mp (show 0<S.card by omega)
    obtain ⟨c,hc⟩:=same_parent hv G ht t hl N hN S ne (by rw [good.1,good.2])
    have parent (x : Fin v) (hx:S⊆group G t x) (i) (hi:i∈S) : N i=x :=
      (leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) x (mem_filter.mp (hx hi)).2).symm
    have val : NearestOneWord.weight (fun i => a (N i)) S = (k : ℚ) * a c := by
      unfold NearestOneWord.weight
      rw [sum_congr rfl (g:=fun _ => a c) (fun i hi => congrArg a (parent c hc i hi)),sum_const,
        nsmul_eq_mul,good.1]
    have prop := (proportional G ht t hl c S ne hc).2
    rw [good.1] at prop
    rw [if_pos good,val,sum_eq_single_of_mem c (mem_univ c)]
    · rw [if_pos (mem_powersetCard.mpr ⟨hc,good.1⟩),mul_left_comm,prop]
      simp only [liftQ,map_mul,map_natCast]
      ring
    · intro x _ nx
      apply if_neg
      intro hm
      obtain ⟨i,hi⟩:=ne
      exact nx ((parent x (mem_powersetCard.mp hm).1 i hi).symm.trans (parent c hc i hi))
  · have miss (c : Fin v) : S∉(group G t c).powersetCard k := by
      intro hm
      obtain ⟨sub,eq⟩:=mem_powersetCard.mp hm
      have ne:=card_pos.mp (show 0<S.card by omega)
      exact good ⟨eq,by rw [(proportional G ht t hl c S ne sub).1,eq]⟩
    simp [good,miss]

theorem binomial (hv : 3≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1)
    (N : Fin q → Fin v) (hN : ∀ i,G.Adj (t i) (N i)) (a : Fin v → ℚ)
    (raw : ∀ F : Key → Code,∑ T : Finset (Fin q),∑ S∈T.powerset,liftQ (NearestOneWord.weight (fun i => a (N i)) S)*F (key G t T S)=0)
    (k : ℕ) (hk : 0<k) :
    ∑ c,((group G t c).card.choose k : Code)*(liftQ (a c)*full G t c)=0 := by
  classical
  have e:=congrArg (fun z => multiplier k * z) (row G t _ raw k hk)
  rw [mul_zero,mul_sum] at e
  simp_rw [contribution hv G ht t hl N hN a k hk] at e
  rw [←mul_sum,sum_comm] at e
  have non : (X-1 : Code)≠0 := by intro h; have eq:=congrArg (fun P : Code => P.eval 0) h; simp at eq
  have nz : (k : Code)*term k k≠0 := by
    exact mul_ne_zero (by exact_mod_cast hk.ne') (mul_ne_zero (pow_ne_zero _ non) (by simp))
  have eq:=(mul_eq_zero.mp e).resolve_left nz
  refine Eq.trans ?_ eq
  apply sum_congr rfl; intro c _
  have allS (A : Finset (Finset (Fin q))) : univ.filter (fun S => S∈A)=A := by ext; simp
  rw [←sum_filter,allS,sum_const,nsmul_eq_mul,card_powersetCard]

theorem separate (n : Fin v → ℕ) (b : Fin v → Code)
    (rows : ∀ k : ℕ,0<k → ∑ c, ((n c).choose k : Code)*b c=0)
    (m : ℕ) (hm : 0 < m) : ∑ c∈univ.filter (fun c => n c=m),b c=0 := by
  classical
  let D := (univ.image n).erase 0
  let W (i : ℕ) := ∑ c∈univ.filter (fun c => n c=i),b c
  by_cases h : m∈univ.image n
  · refine SiblingClassResponse.invert D 1 W ?_ m (mem_erase.mpr ⟨hm.ne',h⟩)
    intro k hk
    have pos:=Nat.pos_of_ne_zero (mem_erase.mp hk).1
    simp only [one_pow,mul_one]
    calc
      _ = ∑ i∈univ.image n,(i.choose k : Code)*W i := by
        apply sum_subset (erase_subset ..)
        intro i hi no
        have ei : i=0 := by by_contra ne; exact no (mem_erase.mpr ⟨ne,hi⟩)
        simp [ei,Nat.choose_eq_zero_of_lt pos]
      _ = ∑ c,((n c).choose k : Code)*b c := by
        rw [← sum_fiberwise_of_maps_to (g:=n) (t:=univ.image n) (fun i hi => mem_image_of_mem n hi)
          (fun c => ((n c).choose k : Code)*b c)]
        apply sum_congr rfl; intro i _
        unfold W
        rw [mul_sum]
        apply sum_congr rfl; intro c hc
        rw [(mem_filter.mp hc).2]
      _ = 0 := rows k pos
  · apply sum_eq_zero
    intro c hc
    exact False.elim (h (mem_image.mpr ⟨c,mem_univ _,(mem_filter.mp hc).2⟩))
end HubMoments

open Finset SimpleGraph SaturatedSide NearestOneWord HubMoments in
theorem fixed_core_sibling_count_polynomial_moments {v q : ℕ} (hv : 3≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a : Fin v → ℚ)
    (zeroRows : ∀ k l u w,∑ z,a z*(TerminalCutDeck.count G t z 1 k l u w : ℚ)=0)
    (m : ℕ) (hm : 0 < m) :
    ∑ c∈univ.filter (fun c => (group G t c).card=m),liftQ (a c)*full G t c=0 := by
  classical
  have hl (i : Fin q) := (hd (t i)).mpr ⟨i,rfl⟩
  have ex (i : Fin q) := (degree_eq_one_iff_existsUnique_adj.mp (hl i)).exists
  choose N hN using ex
  have hn (i) (x : Fin v) : G.dist x (t i)=1 ↔ x=N i := by
    rw [G.dist_comm,dist_eq_one_iff_adj]
    exact ⟨fun e => leaf_first_step_distance_unique_neighbor G _ _ (hl i) (hN i) _ e,fun e => e ▸ hN i⟩
  exact separate (fun c => (group G t c).card) (fun c => liftQ (a c)*full G t c)
    (binomial hv G ht t hl N hN a (fixed_core_nearest_one_terminal_incidence_tests G ht t hl N hn a zeroRows)) m hm
