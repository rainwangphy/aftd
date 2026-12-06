import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.ReducedCorePlantedTipIncidenceRank
import AFTD.Kb.Tcs.FixedCorePunctureOrbitNearestOneRank
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Weight

/-!
# fixed_core_nearest_one_crossing_incidence_observations

Topic: graphs   Node: 696e58a3afc2

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On the distance-one layer, zero signed two-time nearest-terminal records imply both a zero ordinary marked response and a zero response weighted by the opposite-side partner count when distance recognizes crossing pairs.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide
  CubicReconstruct TerminalHubGeometry ReducedPaint
namespace NearestOneTables
variable {v q : ℕ}

private theorem diagonal (T : Finset (Fin q)) (b : Fin q → ℚ) (G : SimpleGraph (Fin v))
    (t : Fin q ↪ Fin v) :
    (∑ S∈T.powerset,NearestOneWord.liftQ (NearestOneWord.weight b S)*
      (if S.card-1=T.card-1 then term (T.card-1) (NearestOneWord.observed G t T) else 0))=
    NearestOneWord.liftQ (NearestOneWord.weight b T)*term (T.card-1) (NearestOneWord.observed G t T) := by
  rw [sum_eq_single T,if_pos rfl]
  · intro S hs ne
    by_cases sn : S=∅
    · simp [sn,NearestOneWord.liftQ,NearestOneWord.weight]
    · have lt := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hs) ne)
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr sn)
      rw [if_neg (by omega),mul_zero]
  · exact fun h => (h (mem_powerset.mpr (Subset.rfl : T⊆T))).elim

private theorem pair_weights (L R T : Finset (Fin q)) (dj : Disjoint L R) (b : Fin q → ℚ)
    (P : Finset (Fin q) → Prop) [DecidablePred P]
    (tag : ∀ S,P S ↔ ∃ i∈L,∃ j∈R,S={i,j}) :
    (∑ S∈T.powerset.filter P,NearestOneWord.weight b S)=
      (T∩R).card • (∑ i∈T∩L,b i)+(T∩L).card • (∑ j∈T∩R,b j) := by
  classical
  let A:=T∩L; let B:=T∩R
  have paired : (∑ ij∈A×ˢB,(b ij.1+b ij.2))=∑ S∈T.powerset.filter P,NearestOneWord.weight b S := by
    apply sum_bij (fun ij _ => {ij.1,ij.2})
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (Finset.insert_subset (mem_inter.mp hi).1
        (Finset.singleton_subset_iff.mpr (mem_inter.mp hj).1)),
        (tag _).mpr ⟨i,(mem_inter.mp hi).2,j,(mem_inter.mp hj).2,rfl⟩⟩
    · rintro ⟨i,j⟩ hw ⟨k,l⟩ hv eq
      obtain ⟨_,hi⟩ := mem_inter.mp (mem_product.mp hw).1
      obtain ⟨_,hj⟩ := mem_inter.mp (mem_product.mp hw).2
      obtain ⟨_,hk⟩ := mem_inter.mp (mem_product.mp hv).1
      obtain ⟨_,hl⟩ := mem_inter.mp (mem_product.mp hv).2
      have mi : i∈({k,l} : Finset _) := eq ▸ mem_insert_self _ _
      have mj : j∈({k,l} : Finset _) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at mi mj
      exact Prod.ext (mi.resolve_right (fun e => disjoint_left.mp dj hi (e ▸ hl)))
        (mj.resolve_left (fun e => disjoint_left.mp dj hk (e ▸ hj)))
    · intro S hs
      obtain ⟨hT,hP⟩ := mem_filter.mp hs
      obtain ⟨i,hi,j,hj,rfl⟩ := (tag S).mp hP
      have sub := mem_powerset.mp hT
      exact ⟨(i,j),mem_product.mpr ⟨mem_inter.mpr ⟨sub (by simp),hi⟩,mem_inter.mpr ⟨sub (by simp),hj⟩⟩,rfl⟩
    · rintro ⟨i,j⟩ h
      have hi := (mem_inter.mp (mem_product.mp h).1).2
      have hj := (mem_inter.mp (mem_product.mp h).2).2
      have ne : i≠j := fun e => disjoint_left.mp dj hi (e ▸ hj)
      simp [NearestOneWord.weight,ne]
  rw [←paired,sum_product]
  simp [A,B,sum_add_distrib,Finset.smul_sum]
end NearestOneTables

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint NearestOneTables in
theorem fixed_core_nearest_one_crossing_incidence_observations {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1) (N : Fin q → Fin v)
    (hn : ∀ i x,G.dist x (t i)=1 ↔ x=N i) (a : Fin v → ℚ)
    (hw : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0)
    (L R : Finset (Fin q)) (dj : Disjoint L R) (cover : L∪R=univ)
    (P : ℕ → Prop) [DecidablePred P]
    (tag : ∀ S : Finset (Fin q),S.card=2 ∧ P (tree_metric_hull G (S.image t)).card ↔
      ∃ i∈L,∃ j∈R,S={i,j}) :
    let len:=NearestOneWord.observed G t
    let b:=fun i => a (N i)
    let w (A T : Finset (Fin q)):=TipIncidence.liftQ (∑ i∈T∩A,b i)
    (∑ T∈subs (L∪R),(w L T+w R T)*term (T.card-1) (len T))=0 ∧
      (∑ T∈subs (L∪R),((T∩R).card • (w L T*term (T.card-2) (len T))+
        (T∩L).card • (w R T*term (T.card-2) (len T))))=0 := by
  classical
  dsimp only
  let b:=fun i => a (N i)
  let len:=NearestOneWord.observed G t
  have im : subs (L∪R)=(univ : Finset (Finset (Fin q))).erase ∅ := by rw [cover,subs,powerset_univ]
  have pieces (T : Finset (Fin q)) : NearestOneWord.weight b T=(∑ i∈T∩L,b i)+(∑ i∈T∩R,b i) := by
    have d : Disjoint (T∩L) (T∩R) := dj.mono inter_subset_right inter_subset_right
    have eq : T∩L ∪ T∩R=T := by rw [←inter_union_distrib_left,cover,inter_univ]
    rw [←sum_union d,eq]; rfl
  have A := fixed_core_nearest_one_terminal_incidence_tests G ht t hl N hn a hw
    (fun z => if z.1=z.2.1 then term z.2.1 z.2.2.2 else 0)
  change (∑ T : Finset (Fin q),∑ S∈T.powerset,NearestOneWord.liftQ (NearestOneWord.weight b S)*
    (if S.card-1=T.card-1 then term (T.card-1) (NearestOneWord.observed G t T) else 0))=0 at A
  simp_rw [diagonal, pieces] at A
  let cell (S : Finset (Fin q)) := S.card-1=1 ∧ P (len S)
  have tag' (S) : cell S ↔ ∃ i∈L,∃ j∈R,S={i,j} := by
    rw [←tag]
    have ce : S.card-1=1 ↔ S.card=2 := by omega
    dsimp only [cell]; rw [ce]
    by_cases two : S.card=2
    · simp [two,len,NearestOneWord.observed,PuncturedTerminal.span]
    · simp [two]
  have B := fixed_core_nearest_one_terminal_incidence_tests G ht t hl N hn a hw
    (fun z => if z.1=1 ∧ P z.2.2.1 then term (z.2.1-1) z.2.2.2 else 0)
  have eq (T : Finset (Fin q)) :
      (∑ S∈T.powerset,NearestOneWord.liftQ (NearestOneWord.weight b S)*
        (if cell S then term (T.card-1-1) (len T) else 0))=
       (T∩R).card • (TipIncidence.liftQ (∑ i∈T∩L,b i)*term (T.card-2) (len T))+
       (T∩L).card • (TipIncidence.liftQ (∑ i∈T∩R,b i)*term (T.card-2) (len T)) := by
    simp only [mul_ite,mul_zero]
    rw [←sum_filter,←sum_mul]
    simp only [NearestOneWord.liftQ,←map_sum,pair_weights L R T dj b cell tag',TipIncidence.liftQ,
      map_add,nsmul_eq_mul,map_mul,map_natCast]
    rw [show T.card-1-1=T.card-2 by omega]
    ring
  change (∑ T : Finset (Fin q),∑ S∈T.powerset,NearestOneWord.liftQ (NearestOneWord.weight b S)*
        (if cell S then term (T.card-1-1) (len T) else 0))=0 at B
  simp_rw [eq] at B
  rw [im]
  constructor
  · have e := sum_erase_add (univ : Finset (Finset (Fin q)))
      (fun T => (TipIncidence.liftQ (∑ i∈T∩L,b i)+TipIncidence.liftQ (∑ i∈T∩R,b i))*term (T.card-1) (len T))
      (mem_univ ∅)
    simpa [b,len,TipIncidence.liftQ,NearestOneWord.liftQ] using e.trans (by simpa [b,len,TipIncidence.liftQ,NearestOneWord.liftQ] using A)
  · have e := sum_erase_add (univ : Finset (Finset (Fin q)))
      (fun T => (T∩R).card • (TipIncidence.liftQ (∑ i∈T∩L,b i)*term (T.card-2) (len T))+
        (T∩L).card • (TipIncidence.liftQ (∑ i∈T∩R,b i)*term (T.card-2) (len T))) (mem_univ ∅)
    simpa [b,len] using e.trans B
