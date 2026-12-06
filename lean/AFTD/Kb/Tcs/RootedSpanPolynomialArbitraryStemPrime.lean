import AFTD.Prelude
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreCommonHubRootedPolynomial
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# rooted_span_polynomial_arbitrary_stem_prime

Topic: graphs   Node: 71599be36b7b

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

The planted subset-span polynomial of a nonempty arbitrary terminal set on a unit tree is a prime in the bivariate rational polynomial ring for any root and positive baseline vertex charge.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut
namespace ArbitraryStem
open HubSlope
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

private theorem slope_term (k d : ℕ) : slope (term k d)=(-1 : ℚ)^k*d := by
  change (((term k d).eval 0).derivative.eval 1)=_
  have co : (-1 : ℚ[X])^k=C ((-1 : ℚ)^k) := by simp
  simp only [term,eval_mul,eval_pow,eval_sub,eval_X,eval_one,zero_sub,eval_C,co,derivative_C_mul,derivative_X_pow,eval_mul,eval_pow,eval_X,one_pow,mul_one,eval_C]

private theorem alt {I : Type*} [DecidableEq I] (S : Finset I) :
    (∑ U ∈ S.powerset,(-1 : ℚ)^U.card) = if S=∅ then 1 else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr h)

private theorem hits {I : Type*} [DecidableEq I] (S : Finset I) (hn : S.Nonempty)
    (D : I → Prop) [DecidablePred D] :
    (∑ U ∈ S.powerset,if ∃ i∈U,D i then (-1 : ℚ)^U.card else 0) =
      (if ∀ i∈S,D i then -1 else 0) := by
  classical
  let T := S.filter (fun i => ¬D i)
  have nohit {U : Finset I} (hu : U⊆S) : (¬ ∃ i∈U,D i) ↔ U⊆T := by
    simp only [T,subset_iff,mem_filter]; aesop
  have hf : S.powerset.filter (fun U => ¬∃ i∈U,D i)=T.powerset := by
    ext U
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h => (nohit h.1).mp h.2,fun h =>
      ⟨h.trans (filter_subset ..),(nohit (h.trans (filter_subset ..))).mpr h⟩⟩
  have sum := sum_filter_add_sum_filter_not S.powerset (fun U => ∃ i∈U,D i) (fun U => (-1 : ℚ)^U.card)
  rw [hf,alt,alt,if_neg (nonempty_iff_ne_empty.mp hn),sum_filter] at sum
  have he : T=∅ ↔ ∀ i∈S,D i := by simp [T,filter_eq_empty_iff]
  by_cases all_ : ∀ i∈S,D i
  · rw [if_pos (he.mpr all_)] at sum
    rw [if_pos all_]; linarith
  · rw [if_neg (mt he.mp all_)] at sum
    simpa [all_] using sum

private theorem charge_sum {v m : ℕ} (a : Fin m → Fin v) (M : ℕ) (H : Finset (Fin v)) :
    (charge a M H : ℚ) = ∑ x : Fin v,if x∈H then (charge a M {x} : ℚ) else 0 := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [charge]
  | @insert x H hx ih =>
    rw [←singleton_union,charge_union a M _ _ (disjoint_singleton_left.mpr hx),Nat.cast_add,ih]
    have hsing : (charge a M {x} : ℚ) = ∑ y : Fin v,if y=x then (charge a M {y} : ℚ) else 0 := by simp
    conv_lhs => lhs; rw [hsing]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases h : x=y
    · subst y; simp [hx]
    · simp [h,Ne.symm h]


noncomputable def stemSites {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) (S : Finset (Fin q)) :=
  univ.filter (fun x => ∀ i∈S,x∈coreMetricInterval G c (t i))

theorem stem_slope {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (c : Fin v) (S : Finset (Fin q)) (hn : S.Nonempty)
    : slope (poly G t a M c S)=-(charge a M (stemSites G t c S) : ℚ) := by
  classical
  let D (x : Fin v) (i : Fin q) := x∈coreMetricInterval G c (t i)
  let f (U : Finset (Fin q)) := ∑ x : Fin v,if ∃ i∈U,D x i then
    (-1 : ℚ)^U.card*(charge a M {x} : ℚ) else 0
  have one (U) (hU : U∈subs S) :
      slope (term U.card (charge a M (rootHull G c (U.image t))))=f U := by
    rw [slope_term,charge_sum,root_cover G ht t c U (mem_subs.mp hU).1,mul_sum]
    apply sum_congr rfl
    intro x _
    simp [D,mul_ite]
  have f0 : f ∅=0 := by simp [f]
  have powset : (∑ U ∈ subs S,f U) = ∑ U ∈ S.powerset,f U := by
    have h := sum_erase_add S.powerset f (mem_powerset.mpr (empty_subset S))
    simpa [subs,f0] using h
  have common (x) : (∀ i∈S,D x i) ↔ x∈stemSites G t c S := by simp [stemSites,D]
  unfold poly
  rw [map_sum,sum_congr rfl one,powset]
  change ∑ U ∈ S.powerset,∑ x : Fin v,_ = _
  rw [sum_comm]
  have each (x : Fin v) : (∑ U ∈ S.powerset,if ∃ i∈U,D x i then
      (-1 : ℚ)^U.card*(charge a M {x} : ℚ) else 0) =
      if x∈stemSites G t c S then -(charge a M {x} : ℚ) else 0 := by
    have eq := congrArg (fun s : ℚ => s*(charge a M {x} : ℚ)) (hits S hn (D x))
    simpa only [sum_mul,ite_mul,zero_mul,neg_one_mul,common x] using eq
  rw [sum_congr rfl (fun x _ => each x)]
  rw [charge_sum,←sum_neg_distrib]
  apply sum_congr rfl; intro x _
  by_cases h : x∈stemSites G t c S <;> simp [h]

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
    (M : ℕ) (c : Fin v) (S : Finset (Fin q)) : (PlantedSpan.code G t a M c S).map specialize=X^S.card := by
  simp only [PlantedSpan.code,poly,Polynomial.map_add,Polynomial.map_one,Polynomial.map_sum,map_term,specialize_subset_sum]
end ArbitraryStem

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut ArbitraryStem in
theorem rooted_span_polynomial_arbitrary_stem_prime {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (M : ℕ) (hM : 0<M) (c : Fin v) (S : Finset (Fin q)) (hn : S.Nonempty) :
    Prime (PlantedSpan.code G t a M c S) := by
  apply prime_of_simple_root _ S.card (card_pos.mpr hn) (PlantedSpan.degree ..) (map_code ..) (PlantedSpan.eval_one ..)
  have hh := stem_slope G ht t a M c S hn
  change ((poly G t a M c S).eval 0).derivative.eval 1=_ at hh
  have mem : c∈stemSites G t c S := by simp [stemSites,core_interval_mem]
  have card := card_pos.mpr (show (stemSites G t c S).Nonempty from ⟨c,mem⟩)
  have pos : 0<charge a M (stemSites G t c S) := by
    unfold charge
    have h := Nat.mul_pos hM card
    omega
  simp only [PlantedSpan.code,eval_add,Polynomial.eval_one,derivative_add,derivative_one,zero_add,hh,neg_ne_zero]
  exact_mod_cast pos.ne'
