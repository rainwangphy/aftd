import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreCommonHubRootedPolynomial
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.WeightedBinaryBranchSpanPolynomialComplete
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# reduced_core_rooted_polynomial_reconstruction

Topic: graphs   Node: cc743399fb3e

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

Take a known finite core tree all of whose sites have degree one or at least three. At a nonterminal root assign every site charge one plus its attachment count. For two placements, possibly using different nonterminal roots, equality of the root charges and of the two rooted nonempty terminal-subset span polynomials implies equivalence of the placements by a core automorphism and label permutation.
-/

open Polynomial Finset SimpleGraph SaturatedSide SaturatedCutMetric RecoverableCut

namespace PlantedSpan

noncomputable def code {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (M : ℕ) (c : Fin v) (S : Finset (Fin q)) := 1+poly G t a M c S

private noncomputable def specialize : ℚ[X] →+* ℚ := evalRingHom 1

private theorem factor_root {F A B : Code} {n : ℕ} (hn : F.natDegree=n)
    (hmap : F.map specialize=X^n) (hone : F.eval 1=1) (heq : F=A*B)
    (hA : ¬ IsUnit A) : (A.eval 0).eval 1=0 := by
  have hprod : A.map specialize * B.map specialize = X^n := by rw [← Polynomial.map_mul,← heq,hmap]
  have hne : A.map specialize * B.map specialize ≠ 0 := hprod ▸ pow_ne_zero _ X_ne_zero
  have hna := left_ne_zero_of_mul hne
  have hnb := right_ne_zero_of_mul hne
  have ha : A ≠ 0 := fun h => hna (by simp [h])
  have hb : B ≠ 0 := fun h => hnb (by simp [h])
  have hdeg := congrArg Polynomial.natDegree hprod
  rw [natDegree_mul hna hnb,natDegree_X_pow] at hdeg
  rw [heq,natDegree_mul ha hb] at hn
  have hda := natDegree_map_le (f := specialize) (p := A)
  have hdb := natDegree_map_le (f := specialize) (p := B)
  have hnz : 0 < (A.map specialize).natDegree := by
    by_contra h
    have h0 : A.natDegree=0 := by omega
    have he := eq_C_of_natDegree_eq_zero h0
    have hunit : IsUnit (A.eval 1) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨B.eval 1,?_⟩
      rwa [←eval_mul,←heq]
    rw [he,eval_C] at hunit
    exact hA (he ▸ hunit.map C)
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow (prime_X (R := ℚ)) n).mp
    (show A.map specialize ∣ X^n from ⟨B.map specialize,hprod.symm⟩)
  have hip : 0 < i := by
    by_contra h
    have : i=0 := by omega
    rw [this,pow_zero,associated_one_iff_isUnit] at hi
    exact (Nat.ne_of_gt hnz) (natDegree_eq_zero_of_isUnit hi)
  have hdvd : X ∣ A.map specialize := (dvd_pow_self X (by omega : i ≠ 0)).trans hi.symm.dvd
  obtain ⟨p,hp⟩ := hdvd
  have zero_ := congrArg (fun f : ℚ[X] => f.eval 0) hp
  have hroot : (A.map specialize).eval 0=0 := by simpa using zero_
  have h := eval_map_apply (f := specialize) (p := A) (0 : ℚ[X])
  rw [map_zero,hroot] at h
  exact h.symm

private theorem prime_of_simple_root (F : Code) (n : ℕ) (hn : 0<n)
    (hdeg : F.natDegree=n) (hmap : F.map specialize=X^n)
    (hone : F.eval 1=1) (hder : (F.eval 0).derivative.eval 1 ≠ 0) : Prime F := by
  apply Irreducible.prime
  constructor
  · intro h
    have h0 := natDegree_eq_zero_of_isUnit h
    omega
  · intro A B h
    by_contra hh
    push_neg at hh
    have h1 := factor_root hdeg hmap hone h hh.1
    have h2 := factor_root hdeg hmap hone (h.trans (mul_comm ..)) hh.2
    apply hder
    rw [h,eval_mul,derivative_mul,eval_add,eval_mul,eval_mul,h1,h2]
    ring


private theorem map_term (i w : ℕ) : (term i w).map specialize=((X : ℚ[X])-1)^i := by
  simp [term,specialize]

private theorem specialize_subset_sum {q} (S : Finset (Fin q)) :
    1+∑ U ∈ subs S,((X : ℚ[X])-1)^U.card=X^S.card := by
  have e := sum_erase_add S.powerset (fun U : Finset (Fin q) => ((X : ℚ[X])-1)^U.card)
    (mem_powerset.mpr (empty_subset S))
  have all_ := Finset.sum_pow_mul_eq_add_pow ((X : ℚ[X])-1) 1 S
  simp only [one_pow,mul_one,sub_add_cancel] at all_
  simpa only [subs,card_empty,pow_zero,add_comm] using e.trans all_

private theorem map_code {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (M : ℕ) (c : Fin v) (S : Finset (Fin q)) : (code G t a M c S).map specialize=X^S.card := by
  simp only [code,poly,Polynomial.map_add,Polynomial.map_one,Polynomial.map_sum,map_term,specialize_subset_sum]

theorem eval_one {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (M : ℕ) (c : Fin v) (S : Finset (Fin q)) : (code G t a M c S).eval 1=1 := by
  simp only [code,poly,eval_add,Polynomial.eval_one,eval_finsetSum]
  have z : (∑ U ∈ subs S,(term U.card (charge a M (rootHull G c (U.image t)))).eval 1)=0 := by
    apply sum_eq_zero
    intro U h
    simp [term,zero_pow (card_pos.mpr (mem_subs.mp h).1).ne']
  rw [z,add_zero]

theorem degree {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (M : ℕ) (c : Fin v) (S : Finset (Fin q)) : (code G t a M c S).natDegree=S.card := by
  apply le_antisymm
  · apply (natDegree_add_le ..).trans
    apply max_le (by simp)
    apply natDegree_sum_le_of_forall_le
    intro U h
    unfold term
    apply (Polynomial.natDegree_mul_le).trans
    have sub := card_le_card (mem_subs.mp h).2
    have degree1 : (((X : Code)-1)).natDegree=1 := by simpa using (natDegree_X_sub_C (1 : ℚ[X]))
    simpa only [natDegree_pow,degree1,natDegree_C,add_zero,mul_one] using sub
  · have h := natDegree_map_le (f := specialize) (p := code G t a M c S)
    rwa [map_code,natDegree_X_pow] at h

theorem prime {v m q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (M : ℕ) (hM : 0<M) (c : Fin v) (S : Finset (Fin q)) (hn : S.Nonempty)
    (hc : c∈tree_metric_hull G (S.image t)) : Prime (code G t a M c S) := by
  apply prime_of_simple_root _ S.card (card_pos.mpr hn) (degree ..) (map_code ..) (eval_one ..)
  have hh := HubSlope.poly_slope G ht t a M c S hn hc
  change ((poly G t a M c S).eval 0).derivative.eval 1=_ at hh
  have pos : 0<charge a M {c} := by simp [charge]; omega
  simp only [code,eval_add,Polynomial.eval_one,derivative_add,derivative_one,zero_add,hh,neg_ne_zero]
  exact_mod_cast pos.ne'

end PlantedSpan

open PlantedSpan in
theorem positive_rooted_terminal_span_prime {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (M : ℕ) (hM : 0<M) (c : Fin v)
    (S : Finset (Fin q)) (hn : S.Nonempty) (hc : c∈tree_metric_hull G (S.image t)) :
    Prime (PlantedSpan.code G t a M c S) := by exact PlantedSpan.prime G ht t a M hM c S hn hc



open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct

namespace PlantedForest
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

private theorem root_cover {v q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (c : Fin v) (U : Finset (Fin q)) (hU : U.Nonempty) :
    rootHull G c (U.image t) = U.biUnion (fun i => coreMetricInterval G c (t i)) := by
  classical
  rw [rootHull,rooted_hull G ht _ c (mem_insert_self ..),biUnion_insert]
  have iso : (U.image t).biUnion (coreMetricInterval G c)=U.biUnion (fun i => coreMetricInterval G c (t i)) := by
    ext x; simp [mem_biUnion]
  rw [iso]
  apply union_eq_right.mpr
  intro x hx
  obtain ⟨i,hi⟩ := hU
  have e := (core_interval_mem ..).mp hx
  have hxc : x=c := ht.connected.dist_eq_zero_iff.mp (by simpa using (show G.dist x c≤G.dist c c by omega))
  subst x
  exact mem_biUnion.mpr ⟨i,hi,(core_interval_mem ..).mpr (by simp)⟩


noncomputable def cap {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p : Fin v) (U : Finset (Fin q)) :=
    U.biUnion (fun i => (coreMetricInterval G p (t i)).erase p)

noncomputable def forest {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (p : Fin v) (S : Finset (Fin q)) : Code :=
  1+∑ U ∈ subs S,term U.card (charge a M (cap G t p U))

theorem fetch {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (p : Fin v) (U : Finset (Fin q)) (n : U.Nonempty) :
    rootHull G p (U.image t)=insert p (cap G t p U) := by
  rw [root_cover G ht t p U n]
  ext x
  simp only [cap,mem_insert,mem_biUnion,mem_erase]
  constructor
  · rintro ⟨i,hi,r⟩
    by_cases xp : x=p
    · exact Or.inl xp
    · exact Or.inr ⟨i,hi,xp,r⟩
  · rintro (rfl|⟨i,hi,_,h⟩)
    · obtain ⟨i,hi⟩ := n
      exact ⟨i,hi,(core_interval_mem ..).mpr (by simp)⟩
    · exact ⟨i,hi,h⟩

theorem term_root {v m q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (p : Fin v) (S : Finset (Fin q)) :
    poly G t a M p S=term 0 (charge a M {p})*(forest G t a M p S-1) := by
  classical
  unfold poly forest
  rw [add_sub_cancel_left,mul_sum]
  apply sum_congr rfl
  intro U hu
  have dis : Disjoint {p} (cap G t p U) := by simp [cap,disjoint_singleton_left]
  rw [fetch G ht t p U (mem_subs.mp hu).1,←singleton_union,charge_union a M _ _ dis,←term_add,zero_add]

private theorem cap_child {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {p u : Fin v} (e : G.Adj p u) (U : Finset (Fin q))
    (inside : U⊆labels t (side G p u)) (n : U.Nonempty) :
    cap G t p U=rootHull G u (U.image t) := by
  have part : U.image t ⊆ side G p u := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (inside hi)).2
  have near : rootHull G u (U.image t)⊆side G p u :=
    ReducedSide.hull_inside G ht e (insert_subset (top_mem G e) part)
  have split := SaturatedCutMetric.split G ht u p e.symm (U.image t) {p} (n.image _) (singleton_nonempty p)
    (fun x hx y hy => by rw [mem_singleton.mp hy,SimpleGraph.dist_self,add_zero]; exact (mem_side ..).mp (part hx))
  have sing : rootHull G p {p}={p} := by
    unfold rootHull
    rw [insert_eq_of_mem (mem_singleton_self _)]
    ext x
    simp only [tree_metric_hull_mem,mem_singleton,exists_eq_left,SimpleGraph.dist_self]
    exact ⟨fun h => (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist p x=0)).symm,fun h => by subst x; simp⟩
  rw [union_singleton,←rootHull,sing,union_singleton,fetch G ht t p U n] at split
  have hp : p∉side G p u := by simp [mem_side]
  have hn : p∉cap G t p U := by simp [cap]
  ext x
  by_cases eq : x=p
  · subst x; exact iff_of_false hn (fun h => hp (near h))
  · have h := Finset.ext_iff.mp split x
    simpa only [mem_insert,eq,false_or] using h

private theorem cap_union {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (p : Fin v) (S T : Finset (Fin q)) :
    cap G t p (S∪T)=cap G t p S∪cap G t p T := by simp [cap,union_biUnion]

theorem cap_mono {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p : Fin v)
    {S T : Finset (Fin q)} (inc : S⊆T) : cap G t p S ⊆ cap G t p T := by
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,inc hi,h⟩

theorem forest_child {v m q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) {p u : Fin v} (e : G.Adj p u) :
    forest G t a M p (labels t (side G p u))=PlantedSpan.code G t a M u (labels t (side G p u)) := by
  unfold forest PlantedSpan.code poly
  congr 1
  apply sum_congr rfl
  intro U h
  rw [cap_child G ht t e U (mem_subs.mp h).2 (mem_subs.mp h).1]

theorem forest_union {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (p : Fin v) (S T : Finset (Fin q))
    (hd : Disjoint S T) (hc : Disjoint (cap G t p S) (cap G t p T)) :
    forest G t a M p (S∪T)=forest G t a M p S*forest G t a M p T := by
  let f (U : Finset (Fin q)) := term U.card (charge a M (cap G t p U))
  have h := cross_sum S T hd f f f (fun U hu W hw => by
    simp only [f,cap_union,card_union_of_disjoint (hd.mono (mem_subs.mp hu).2 (mem_subs.mp hw).2),
      charge_union a M _ _ (hc.mono (cap_mono G t p (mem_subs.mp hu).2) (cap_mono G t p (mem_subs.mp hw).2)),term_add])
  change 1+(∑ U ∈ subs (S∪T),f U)=(1+∑ U ∈ subs S,f U)*(1+∑ U ∈ subs T,f U)
  rw [h]
  ring

private theorem cap_inside {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {p u : Fin v} (e : G.Adj p u) : cap G t p (labels t (side G p u)) ⊆ side G p u := by
  by_cases n : (labels t (side G p u)).Nonempty
  · rw [cap_child G ht t e _ Subset.rfl n]
    apply ReducedSide.hull_inside G ht e
    apply insert_subset (top_mem G e)
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · rw [not_nonempty_iff_eq_empty.mp n]
    simp [cap]

private theorem cap_many {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p : Fin v)
    (N : Finset (Fin v)) (f : Fin v → Finset (Fin q)) :
    cap G t p (N.biUnion f)=N.biUnion (fun u => cap G t p (f u)) := by
  ext x
  simp only [cap,mem_biUnion]
  aesop

theorem many {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (p : Fin v) (N : Finset (Fin v)) (inc : N⊆G.neighborFinset p) :
    forest G t a M p (N.biUnion (fun u => labels t (side G p u))) =
      ∏ u ∈ N,PlantedSpan.code G t a M u (labels t (side G p u)) := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [forest,subs]
  | @insert u N hn ih =>
    have eu := (G.mem_neighborFinset p u).mp (inc (mem_insert_self ..))
    have ins : N⊆G.neighborFinset p := (subset_insert ..).trans inc
    have ds (w) (hw : w∈N) := child_disjoint G ht eu ((G.mem_neighborFinset p w).mp (ins hw)) (fun h => hn (h ▸ hw))
    have ld : Disjoint (labels t (side G p u)) (N.biUnion (fun w => labels t (side G p w))) := by
      apply Finset.disjoint_left.mpr
      rintro i hi hj
      obtain ⟨w,hw,hit⟩ := mem_biUnion.mp hj
      exact Finset.disjoint_left.mp (ds w hw) (mem_filter.mp hi).2 (mem_filter.mp hit).2
    have hd : Disjoint (cap G t p (labels t (side G p u))) (cap G t p (N.biUnion (fun w => labels t (side G p w)))) := by
      rw [cap_many]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨w,hw,hit⟩ := mem_biUnion.mp hy
      exact Finset.disjoint_left.mp (ds w hw) (cap_inside G ht t eu hx)
        (cap_inside G ht t ((G.mem_neighborFinset p w).mp (ins hw)) hit)
    rw [biUnion_insert,prod_insert hn,forest_union G t a M p _ _ ld hd,forest_child G ht t a M eu,ih ins]

end PlantedForest

open PlantedForest in
theorem rooted_terminal_forest_product {v m q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (M : ℕ)
    (p : Fin v) (N : Finset (Fin v)) (hn : N⊆G.neighborFinset p) :
    poly G t a M p (N.biUnion (fun u => labels t (side G p u))) = term 0 (charge a M {p})*
      ((∏ u ∈ N,PlantedSpan.code G t a M u (labels t (side G p u)))-1) := by
  rw [term_root G ht t a M,many G ht t a M p N hn]



open Finset Polynomial SaturatedSide

namespace PlantedMatch

private theorem value_eq {a b : Code} (pa : Prime a) (pb : Prime b) (ha : a.eval 1=1) (hb : b.eval 1=1)
    (dvd : a∣b) : a=b := by
  obtain ⟨u,hu⟩ := (pa.irreducible.dvd_irreducible_iff_associated pb.irreducible).mp dvd
  have h0 := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have he := congrArg (fun F : Code => F.eval 1) hu
  simp only [eval_mul,ha,hb,one_mul] at he
  rw [h0,eval_C] at he
  have hu1 : (u : Code) = 1 := h0.trans (by rw [he,C_1])
  rwa [hu1,mul_one] at hu

private theorem hist {I} [DecidableEq I] (A B : Finset I) (f g : I → Code)
    (pf : ∀ x∈A,Prime (f x)) (pg : ∀ x∈B,Prime (g x)) (ef : ∀ x∈A,(f x).eval 1=1)
    (eg : ∀ x∈B,(g x).eval 1=1) (h : (∏ x ∈ A,f x)=∏ x ∈ B,g x) :
    A.card=B.card ∧ ∀ z,(A.filter (fun x => f x=z)).card=(B.filter (fun x => g x=z)).card := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty =>
    have b0 : B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hd := dvd_prod_of_mem g hy
      rw [←h,prod_empty] at hd
      exact (pg y hy).not_unit (isUnit_of_dvd_one hd)
    simp [b0]
  | @insert x A hx ih =>
    have px := pf x (mem_insert_self ..)
    have dvd := dvd_prod_of_mem f (mem_insert_self x A)
    rw [h] at dvd
    obtain ⟨y,hy,dy⟩ := px.exists_mem_finset_dvd dvd
    have eq := value_eq px (pg y hy) (ef x (mem_insert_self ..)) (eg y hy) dy
    have by_ := prod_erase_mul B g hy
    rw [prod_insert hx,eq,←by_,mul_comm (g y)] at h
    have tail := mul_right_cancel₀ (pg y hy).ne_zero h
    obtain ⟨size,fib⟩ := ih (B.erase y) (fun i hi => pf i (mem_insert_of_mem hi))
      (fun i hi => pg i (mem_erase.mp hi).2) (fun i hi => ef i (mem_insert_of_mem hi))
      (fun i hi => eg i (mem_erase.mp hi).2) tail
    have back := insert_erase hy
    rw [←back]
    refine ⟨by simp [hx,size],fun z => ?_⟩
    by_cases hit : g y=z <;> simp [filter_insert,eq,hit,hx,fib]

theorem match_sets {I} [Fintype I] [DecidableEq I] (A B : Finset I) (f g : I → Code)
    (pf : ∀ x∈A,Prime (f x)) (pg : ∀ x∈B,Prime (g x)) (ef : ∀ x∈A,(f x).eval 1=1)
    (eg : ∀ x∈B,(g x).eval 1=1) (h : (∏ x ∈ A,f x)=∏ x ∈ B,g x) :
    ∃ e : Equiv.Perm I,(∀ i,i∈A ↔ e i∈B) ∧ ∀ i∈A,f i=g (e i) := by
  classical
  obtain ⟨card,fib⟩ := hist A B f g pf pg ef eg h
  let tag (S : Finset I) (F : I → Code) (i : I) := if i∈S then some (F i) else none
  have empty (S : Finset I) (F : I → Code) : univ.filter (fun i => tag S F i=none)=Sᶜ := by
    ext i; by_cases h : i∈S <;> simp [tag,h]
  have full (S : Finset I) (F : I → Code) (z : Code) :
      univ.filter (fun i => tag S F i=some z)=S.filter (fun i => F i=z) := by
    ext i; by_cases h : i∈S <;> simp [tag,h]
  obtain ⟨e,he⟩ := terminal_flag_histogram_relabel (tag A f) (tag B g) (fun z => by
    cases z with
    | none => simp only [empty,card_compl,card]
    | some z => simpa only [full] using fib z)
  have mem (i : I) : i∈A ↔ e i∈B := by
    have hh := he i
    by_cases u : i∈A <;> by_cases w : e i∈B <;> simp [tag,u,w] at hh ⊢
  exact ⟨e,mem,fun i hi => by simpa [tag,hi,(mem i).mp hi] using (he i).symm⟩

end PlantedMatch

open PlantedMatch in
theorem normalized_planted_factors_match {I} [Fintype I] [DecidableEq I] (A B : Finset I)
    (f g : I → Code) (pf : ∀ x∈A,Prime (f x)) (pg : ∀ x∈B,Prime (g x))
    (ef : ∀ x∈A,(f x).eval 1=1) (eg : ∀ x∈B,(g x).eval 1=1)
    (h : (∏ x ∈ A,f x)=∏ x ∈ B,g x) :
    ∃ e : Equiv.Perm I,(∀ i,i∈A ↔ e i∈B) ∧ ∀ i∈A,f i=g (e i) := by exact match_sets A B f g pf pg ef eg h



open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry

namespace ReducedPaint

abbrev V (v : ℕ) := Fin v

structure Match {v} (G : SimpleGraph (V v)) (a b : V v → ℕ) (A B : Finset (V v)) (p t : V v) where
  run : V v → V v
  root : run p=t
  image : A.image run=B
  weights : ∀ x∈A,a x=b (run x)
  edges : ∀ x∈A,∀ y∈A,G.Adj x y → G.Adj (run x) (run y)

noncomputable def region {v} (G : SimpleGraph (V v)) (p : V v) (N : Finset (V v)) :=
    insert p (N.biUnion (fun u => side G p u))

private theorem no_root {v} (G : SimpleGraph (V v)) (p u : V v) : p∉side G p u := by simp [mem_side]

theorem glue {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree) (a b : V v → ℕ)
    (p t : V v) (N T : Finset (V v)) (n : N⊆G.neighborFinset p) (tN : T⊆G.neighborFinset t)
    (e : Equiv.Perm (V v)) (he : ∀ u,u∈N ↔ e u∈T) (hp : a p=b t)
    (subs_ : ∀ u∈N,Nonempty (Match G a b (side G p u) (side G t (e u)) u (e u))) :
    Nonempty (Match G a b (region G p N) (region G t T) p t) := by
  classical
  let M (u : ↥N) := (subs_ u u.property).some
  let pred (x : V v) (u : ↥N) := x∈side G p u
  let F (x : V v) := if h : ∃ u : ↥N,pred x u then (M h.choose).run x else t
  have ep (u : ↥N) := (G.mem_neighborFinset p u).mp (n u.property)
  have et (u : ↥N) := (G.mem_neighborFinset t (e u)).mp (tN ((he u).mp u.property))
  have own (u : ↥N) (x : V v) (hx : x∈side G p u) : F x=(M u).run x := by
    have hit : ∃ w : ↥N,pred x w := ⟨u,hx⟩
    have unique : hit.choose=u := by
      apply Subtype.ext
      by_contra different
      exact Finset.disjoint_left.mp (child_disjoint G ht (ep hit.choose) (ep u) different) hit.choose_spec hx
    rw [show F x=(M hit.choose).run x from dif_pos hit,unique]
  have top : F p=t := dif_neg (by rintro ⟨w,hw⟩; exact no_root G p w hw)
  have root_in (z : V v) (L : Finset (V v)) : z∈region G z L := mem_insert_self ..
  have child_in {z u x : V v} {L : Finset (V v)} (hu : u∈L) (hx : x∈side G z u) : x∈region G z L :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hx⟩)
  have parts {z x : V v} {L : Finset (V v)} (hx : x∈region G z L) : x=z ∨ ∃ u : ↥L,x∈side G z u := by
    rcases mem_insert.mp hx with h|h
    · exact Or.inl h
    · obtain ⟨u,hu,ux⟩ := mem_biUnion.mp h
      exact Or.inr ⟨⟨u,hu⟩,ux⟩
  have img : (region G p N).image F=region G t T := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rcases parts hx with rfl|⟨u,hu⟩
      · exact top ▸ root_in t T
      · rw [own u x hu]
        apply child_in ((he u).mp u.property)
        exact (Finset.ext_iff.mp (M u).image _).mp (mem_image_of_mem (M u).run hu)
    · intro hy
      rcases parts hy with rfl|⟨w,hw⟩
      · exact mem_image.mpr ⟨p,root_in p N,top⟩
      · let i := e.symm w
        have eq : e i=w := e.apply_symm_apply _
        have hi : i∈N := (he i).mpr (eq ▸ w.property)
        let u : ↥N := ⟨i,hi⟩
        have hw' : y∈side G t (e u) := eq ▸ hw
        rw [←(M u).image] at hw'
        obtain ⟨x,hx,hxy⟩ := mem_image.mp hw'
        exact mem_image.mpr ⟨x,child_in hi hx,(own u x hx).trans hxy⟩
  refine ⟨⟨F,top,img,?_,?_⟩⟩
  · intro x hx
    rcases parts hx with rfl|⟨u,hu⟩
    · simpa [top] using hp
    · rw [own u x hu]
      exact (M u).weights x hu
  · intro x hx y hy xy
    have bridge {z : V v} (u : ↥N) (hz : z∈side G p u) (ez : G.Adj z p) : G.Adj (F z) (F p) := by
      have hzu := (crossing_adj G ht (ep u) hz (no_root G p u) ez).1
      subst z
      rw [own u u (top_mem G (ep u)),(M u).root,top]
      exact (et u).symm
    rcases parts hx with rfl|⟨u,hu⟩
    · rcases parts hy with rfl|⟨w,hw⟩
      · exact False.elim (G.irrefl xy)
      · exact (bridge w hw xy.symm).symm
    · by_cases within : y∈side G p u
      · rw [own u x hu,own u y within]
        exact (M u).edges x hu y within xy
      · have out := (crossing_adj G ht (ep u) hu within xy).2
        subst y
        exact bridge u hu xy

theorem global {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (a b : V v → ℕ)
    {p t : V v} (M : Match G a b univ univ p t) :
    ∃ e : G ≃g G,∀ x,a x=b (e x) := by
  classical
  have sur (y : V v) : ∃ x,M.run x=y := by
    have h : y∈univ.image M.run := by rw [M.image]; exact mem_univ y
    obtain ⟨x,_,eq⟩ := mem_image.mp h
    exact ⟨x,eq⟩
  let e := Equiv.ofBijective M.run ((Finite.surjective_iff_bijective).mp sur)
  let E := (univ : Finset (V v×V v)).filter (fun z => G.Adj z.1 z.2)
  let f : (V v×V v) → (V v×V v) := Prod.map e e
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
  exact ⟨iso,fun x => M.weights x (mem_univ _)⟩

end ReducedPaint

namespace ReducedPaint

noncomputable def branch {v m q} (G : SimpleGraph (V v)) (t : Fin q ↪ V v) (a : Fin m → V v) (p u : V v) :=
    PlantedSpan.code G t a 1 u (labels t (side G p u))

noncomputable def paint {v m} (a : Fin m → V v) (x : V v) := charge a 1 {x}

theorem prime {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a : Fin m → V v) {p u : V v} (e : G.Adj p u) :
    Prime (branch G t a p u) := by
  apply positive_rooted_terminal_span_prime G ht t a 1 (by decide) u _ (side_nonempty G ht t henum e)
  rw [hull_side G ht reg t henum e]
  exact top_mem G e

private theorem hull_one {v} (G : SimpleGraph (V v)) (ht : G.IsTree) (x : V v) :
    tree_metric_hull G {x}={x} := by
  ext y
  rw [tree_metric_hull_mem]
  simp only [mem_singleton,exists_eq_left,SimpleGraph.dist_self]
  exact ⟨fun h => (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist x y=0)).symm,fun h => by subst y; simp⟩

private theorem tip_side {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {c p : V v} (e : G.Adj c p) (leaf : G.degree p=1) : side G c p={p} := by
  have sz := card_erase_of_mem ((G.mem_neighborFinset p c).mpr e.symm)
  rw [card_neighborFinset_eq_degree,leaf] at sz
  have empty : (G.neighborFinset p).erase c=∅ := card_eq_zero.mp (by omega)
  simpa only [empty,biUnion_empty,insert_empty_eq] using children_partition G ht e

private theorem leaf_iff {v q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) {c p : V v} (e : G.Adj c p) :
    G.degree p=1 ↔ (labels t (side G c p)).card=1 := by
  constructor
  · intro leaf
    rw [←card_image_of_injective _ t.injective,image_labels G t henum,tip_side G ht e leaf]
    rw [filter_eq_self.mpr (fun x hx => (mem_singleton.mp hx) ▸ leaf),card_singleton]
  · intro one
    obtain ⟨i,hi⟩ := card_eq_one.mp one
    have hp := top_mem G e
    rw [←hull_side G ht reg t henum e,hi,image_singleton,hull_one G ht,mem_singleton] at hp
    exact (henum p).mpr ⟨i,hp.symm⟩

private theorem centre_charge {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a : Fin m → V v) {c p : V v} (e : G.Adj c p) :
    HubSlope.slope (branch G t a c p-1)=-(paint a p : ℚ) := by
  have hp := top_mem G e
  rw [←hull_side G ht reg t henum e] at hp
  simpa [branch,PlantedSpan.code,paint] using HubSlope.poly_slope G ht t a 1 p _
    (side_nonempty G ht t henum e) hp

private theorem tips_join {v q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) {c p : V v} (e : G.Adj c p)
    (np : G.degree p≠1) : labels t (side G c p) =
      ((G.neighborFinset p).erase c).biUnion (fun u => labels t (side G p u)) := by
  rw [children_partition G ht e]
  ext i
  simp only [labels,mem_filter,mem_univ,true_and,mem_insert,mem_biUnion]
  have ne : t i≠p := fun h => np ((henum p).mpr ⟨i,h⟩)
  simp [ne]

private theorem child_lt {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {c p u : V v} (e : G.Adj c p) (hu : u∈(G.neighborFinset p).erase c) :
    (side G p u).card<(side G c p).card := by
  apply card_lt_card
  apply ssubset_of_subset_of_ne
  · rw [children_partition G ht e]
    exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hx⟩)
  · intro he
    exact no_root G p u (he ▸ top_mem G e)

private theorem forest_pair {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → V v)
    (p w : V v) (N T : Finset (V v)) (inN : N⊆G.neighborFinset p) (inT : T⊆G.neighborFinset w)
    (hp : paint a p=paint b w)
    (poly_ : poly G t a 1 p (N.biUnion (fun u => labels t (side G p u)))=
      poly G t b 1 w (T.biUnion (fun u => labels t (side G w u)))) :
    ∃ E : Equiv.Perm (V v),(∀ u,u∈N ↔ E u∈T) ∧ ∀ u∈N,branch G t a p u=branch G t b w (E u) := by
  rw [rooted_terminal_forest_product G ht t a 1 p N inN,rooted_terminal_forest_product G ht t b 1 w T inT] at poly_
  change charge a 1 {p}=charge b 1 {w} at hp
  rw [hp] at poly_
  have nz : term 0 (charge b 1 {w})≠0 := by simp [term]
  have eq := sub_left_inj.mp (mul_left_cancel₀ nz poly_)
  exact normalized_planted_factors_match N T _ _ (fun u hu => prime G ht t henum reg a ((G.mem_neighborFinset p u).mp (inN hu)))
    (fun u hu => prime G ht t henum reg b ((G.mem_neighborFinset w u).mp (inT hu)))
    (fun u _ => PlantedSpan.eval_one ..) (fun u _ => PlantedSpan.eval_one ..) eq

theorem side_match {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → V v)
    (c p d w : V v) (e : G.Adj c p) (h : G.Adj d w) (eq : branch G t a c p=branch G t b d w) :
    Nonempty (Match G (paint a) (paint b) (side G c p) (side G d w) p w) := by
  classical
  have root : paint a p=paint b w := by
    have al := centre_charge G ht t henum reg a e
    have be := centre_charge G ht t henum reg b h
    exact_mod_cast neg_inj.mp ((eq ▸ al).symm.trans be)
  have sizes := congrArg Polynomial.natDegree eq
  simp only [branch,PlantedSpan.degree] at sizes
  by_cases leaf : G.degree p=1
  · have leaf' := (leaf_iff G ht t henum reg h).mpr (sizes ▸ (leaf_iff G ht t henum reg e).mp leaf)
    rw [tip_side G ht e leaf,tip_side G ht h leaf']
    refine ⟨⟨fun _ => w,rfl,by simp,?_,?_⟩⟩
    · intro x hx
      exact (mem_singleton.mp hx) ▸ root
    · intro x hx y hy xy
      exact False.elim (G.irrefl (show G.Adj p p by simpa only [mem_singleton.mp hx,mem_singleton.mp hy] using xy))
  · have notw : G.degree w≠1 := fun hh => leaf ((leaf_iff G ht t henum reg e).mpr
      (sizes ▸ (leaf_iff G ht t henum reg h).mp hh))
    let N := (G.neighborFinset p).erase c
    let T := (G.neighborFinset w).erase d
    have polyEq := add_left_cancel (show 1+poly G t a 1 p (labels t (side G c p))=
      1+poly G t b 1 w (labels t (side G d w)) from eq)
    rw [tips_join G ht t henum e leaf,tips_join G ht t henum h notw] at polyEq
    obtain ⟨E,Emem,Ec⟩ := forest_pair G ht t henum reg a b p w N T (erase_subset ..) (erase_subset ..) root polyEq
    rw [children_partition G ht e,children_partition G ht h]
    apply glue G ht (paint a) (paint b) p w N T (erase_subset ..) (erase_subset ..) E Emem root
    intro u hu
    exact side_match G ht t henum reg a b p u w (E u) ((G.mem_neighborFinset p u).mp (mem_erase.mp hu).2)
      ((G.mem_neighborFinset w (E u)).mp (mem_erase.mp ((Emem u).mp hu)).2) (Ec u hu)
termination_by (side G c p).card
decreasing_by exact child_lt G ht e hu

private theorem whole_region {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree) (p : V v) :
    region G p (G.neighborFinset p)=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases eq : x=p
  · exact mem_insert.mpr (Or.inl eq)
  · obtain ⟨u,e,du⟩ := lower_neighbor ht x eq
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,(G.mem_neighborFinset p u).mpr e,(mem_side ..).mpr du.symm⟩)

private theorem whole_tips {v q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (p : V v) (internal : G.degree p≠1) :
    (G.neighborFinset p).biUnion (fun u => labels t (side G p u))=univ := by
  apply eq_univ_of_forall
  intro i
  have ne : t i≠p := fun h => internal ((henum p).mpr ⟨i,h⟩)
  obtain ⟨u,e,du⟩ := lower_neighbor ht (t i) ne
  exact mem_biUnion.mpr ⟨u,(G.mem_neighborFinset p u).mpr e,mem_filter.mpr ⟨mem_univ _,(mem_side ..).mpr du.symm⟩⟩

theorem from_root {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → V v) (p w : V v)
    (pI : G.degree p≠1) (wI : G.degree w≠1) (root : paint a p=paint b w)
    (h : poly G t a 1 p univ=poly G t b 1 w univ) :
    ∃ e : G ≃g G, ∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  have polyEq : poly G t a 1 p ((G.neighborFinset p).biUnion (fun u => labels t (side G p u)))=
    poly G t b 1 w ((G.neighborFinset w).biUnion (fun u => labels t (side G w u))) := by
    rwa [whole_tips G ht t henum p pI,whole_tips G ht t henum w wI]
  obtain ⟨E,mem,Ec⟩ := forest_pair G ht t henum reg a b p w _ _ Subset.rfl Subset.rfl root polyEq
  obtain ⟨M⟩ := glue G ht (paint a) (paint b) p w _ _ Subset.rfl Subset.rfl E mem root
    (fun u hu => side_match G ht t henum reg a b p u w (E u) ((G.mem_neighborFinset p u).mp hu)
       ((G.mem_neighborFinset w (E u)).mp ((mem u).mp hu)) (Ec u hu))
  rw [whole_region G ht p,whole_region G ht w] at M
  obtain ⟨e,hp⟩ := global G _ _ M
  have hist (x : Fin v) : (univ.filter fun i => e (a i)=x).card=(univ.filter fun i => b i=x).card := by
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa [paint,charge,e.injective.eq_iff] using hp y
  obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun i => e (a i)) b hist
  exact ⟨e,f,hf⟩

end ReducedPaint

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint in
theorem reduced_core_rooted_polynomial_reconstruction {v m q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → Fin v) (p w : Fin v)
    (pI : G.degree p≠1) (wI : G.degree w≠1) (root : paint a p=paint b w)
    (h : poly G t a 1 p univ=poly G t b 1 w univ) :
    ∃ e : G ≃g G, ∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  exact from_root G ht t henum reg a b p w pI wI root h
