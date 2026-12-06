import AFTD.Prelude
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge

/-!
# fixed_core_cross_pair_derivative_observation

Topic: graphs   Node: d7635a094a32

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

If the unweighted size of a two-terminal hull identifies whether the pair crosses a given edge split, the original leaf-order law determines the product of the derivatives of the two charged planted polynomials.
-/

open Finset SimpleGraph Polynomial SaturatedSide RecoverableCut CutObservable RecognizedSeed TerminalNestedLaw
namespace CrossPairDecoder

noncomputable def pairCount {q} (L R T : Finset (Fin q)) := (T∩L).card*(T∩R).card

private theorem select_pair {q} (L R T : Finset (Fin q)) (dj : Disjoint L R)
    (U : Finset (Fin q) → Prop) [DecidablePred U]
    (hu : ∀ S,U S ↔ ∃ i∈L,∃ j∈R,S={i,j}) :
    ((subs T).filter U).card=pairCount L R T := by
  classical
  unfold pairCount
  rw [←card_product]
  symm
  apply card_bij (fun p _ => {p.1,p.2})
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hiT,hiL⟩ := mem_inter.mp hi
    obtain ⟨hjT,hjR⟩ := mem_inter.mp hj
    exact mem_filter.mpr ⟨mem_subs.mpr ⟨by simp, Finset.insert_subset hiT (Finset.singleton_subset_iff.mpr hjT)⟩,
      (hu _).mpr ⟨i,hiL,j,hjR,rfl⟩⟩
  · rintro ⟨i,j⟩ hw ⟨k,l⟩ hv eq
    obtain ⟨_,hi⟩ := mem_inter.mp (mem_product.mp hw).1
    obtain ⟨_,hj⟩ := mem_inter.mp (mem_product.mp hw).2
    obtain ⟨_,hk⟩ := mem_inter.mp (mem_product.mp hv).1
    obtain ⟨_,hl⟩ := mem_inter.mp (mem_product.mp hv).2
    have mi : i∈({k,l} : Finset _) := eq ▸ mem_insert_self _ _
    have mj : j∈({k,l} : Finset _) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at mi mj
    apply Prod.ext
    · exact mi.resolve_right (fun e => disjoint_left.mp dj hi (e ▸ hl))
    · exact mj.resolve_left (fun e => disjoint_left.mp dj hk (e ▸ hj))
  · intro S h
    obtain ⟨hS,hU⟩ := mem_filter.mp h
    obtain ⟨i,hi,j,hj,rfl⟩ := (hu S).mp hU
    have h := (mem_subs.mp hS).2
    exact ⟨(i,j),mem_product.mpr ⟨mem_inter.mpr ⟨h (by simp),hi⟩,
      mem_inter.mpr ⟨h (by simp),hj⟩⟩,rfl⟩

private theorem pair_test {q} (O : Finset (Fin q) → ℕ × ℕ) (M : ℕ) (L R : Finset (Fin q))
    (dj : Disjoint L R) (P : ℕ → Prop) [DecidablePred P]
    (hh : ∀ S,S.card=2 ∧ P (O S).1 ↔ ∃ i∈L,∃ j∈R,S={i,j}) :
    (∑ w ∈ chains q, if w.1.card=2 ∧ P (O w.1).1 then term (w.2.card-2) (lengthOf M (O w.2)) else 0) =
      ∑ T∈subs univ,pairCount L R T • term (T.card-2) (lengthOf M (O T)) := by
  classical
  simp only [chains,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  have et : subs (univ : Finset (Fin q)) = univ.filter (fun T : Finset (Fin q) => T.Nonempty) := by
    ext T; simp [mem_subs]
  rw [et,sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases hn : T.Nonempty
  · rw [if_pos hn,←select_pair L R T dj _ hh,←sum_const]
    rw [sum_filter]
    have sub : subs T=univ.filter (fun S : Finset (Fin q) => S.Nonempty ∧ S⊆T) := by
      ext S; simp [mem_subs]
    rw [sub,sum_filter]
  · rw [if_neg hn]
    apply sum_eq_zero
    intro S _
    rw [if_neg (fun h => hn (h.1.mono h.2))]

private theorem derivative_term (n w : ℕ) : derivative (term n w)=n • term (n-1) w := by
  simp [term,derivative_mul,derivative_pow,nsmul_eq_mul]
  ring

private theorem pair_sum {q} (L R : Finset (Fin q)) (hd : Disjoint L R)
    (g h o : Finset (Fin q) → ℕ)
    (split : ∀ U∈subs L,∀ W∈subs R,o (U∪W)=g U+h W) :
    (∑ T∈subs (L∪R),pairCount L R T • term (T.card-2) (o T))=
      derivative (∑ U∈subs L,term U.card (g U))*derivative (∑ W∈subs R,term W.card (h W)) := by
  classical
  let f (T : Finset (Fin q)):=pairCount L R T • term (T.card-2) (o T)
  have spl (U) (hu : U∈subs L) (W) (hw : W∈subs R) :
      f (U∪W)=(U.card • term (U.card-1) (g U))*(W.card • term (W.card-1) (h W)) := by
    obtain ⟨un,ul⟩ := mem_subs.mp hu
    obtain ⟨wn,wr⟩ := mem_subs.mp hw
    have il : (U∪W)∩L=U := by
      rw [union_inter_distrib_right,inter_eq_left.mpr ul,Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left wr),union_empty]
    have ir : (U∪W)∩R=W := by
      rw [union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left ul),inter_eq_left.mpr wr,empty_union]
    have co : (U∪W).card-2=(U.card-1)+(W.card-1) := by
      rw [card_union_of_disjoint (hd.mono ul wr)]
      have _ := card_pos.mpr un
      have _ := card_pos.mpr wn
      omega
    simp only [f,pairCount,il,ir,co,split U hu W hw,term_add,nsmul_eq_mul,Nat.cast_mul]
    ring
  have zz (T) (hh : T⊆L ∨ T⊆R) : f T=0 := by
    rcases hh with h|h
    · simp [f,pairCount,Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left h)]
    · simp [f,pairCount,Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h)]
  have left0 : (∑ U∈subs L,f U)=0 := sum_eq_zero (fun U h => zz _ (Or.inl (mem_subs.mp h).2))
  have right0 : (∑ W∈subs R,f W)=0 := sum_eq_zero (fun W h => zz _ (Or.inr (mem_subs.mp h).2))
  have eq := cross_sum L R hd _ _ _ spl
  rw [left0,right0,zero_add,zero_add] at eq
  simpa only [derivative_sum,derivative_term] using eq
end CrossPairDecoder

open Finset SimpleGraph Polynomial SaturatedSide RecoverableCut CutObservable RecognizedSeed TerminalNestedLaw CrossPairDecoder in
theorem fixed_core_cross_pair_derivative_observation {v m q : ℕ} (hv : 2≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (p h : Fin v) (edge : G.Adj p h) (L R : Finset (Fin q)) (hd : Disjoint L R) (lu : L∪R=univ)
    (hp : p∈tree_metric_hull G (L.image t)) (hh : h∈tree_metric_hull G (R.image t))
    (hs : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist h (t j))
    (P : ℕ → Prop) [DecidablePred P]
    (pair : ∀ S : Finset (Fin q),S.card=2 ∧ P (tree_metric_hull G (S.image t)).card ↔
      ∃ i∈L,∃ j∈R,S={i,j}) (M : ℕ) :
    (poly G t a M p L).derivative*(poly G t a M h R).derivative =
      (poly G t b M p L).derivative*(poly G t b M h R).derivative := by
  classical
  let F (r : ℕ × ℕ) (obs' : (ℕ × ℕ) × (ℕ × ℕ)) : Code :=
    if r.1=2 ∧ P obs'.1.1 then term (r.2-2) (lengthOf M obs'.2) else 0
  have hist := fixed_core_all_nested_terminal_tests hv G ht t henum a b ha hb law F
  have calc' (u : Fin m → Fin v) : (∑ w∈chains q,F (ranks w) (events (obs G t u) w))=
      (poly G t u M p L).derivative*(poly G t u M h R).derivative := by
    dsimp only [F,ranks,events]
    rw [pair_test _ M L R hd P (fun S => pair S),←lu]
    apply pair_sum
    · exact hd
    · intro U hu W hw
      exact split_observation G ht t p h edge L R hp hh hs sep U W hu hw u M
  rwa [calc',calc'] at hist
