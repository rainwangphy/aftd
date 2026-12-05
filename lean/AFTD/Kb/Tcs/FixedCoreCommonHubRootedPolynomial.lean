import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_common_hub_rooted_polynomial

Topic: graphs   Node: 3dfff0a3e4f2

Provenance: helper lemma. Terminal mass flags of the original fixed-core law, arXiv:2612.02091v1 Corollary 4.6, in the reconstruction question of Conjecture 4.4.

On a known finite tree with a nonempty family of terminal-cut sides incident to one vertex c, suppose both the chosen sides and their complements are recognized by predicates on terminal count and unweighted hull size. Each cut has disjoint side hulls containing its edge endpoints, and all crossing terminal distances go through that edge. Two terminal-covering attachments with the same original length-record law then give c the same charge and have identical whole-tree nonempty rooted terminal-subset polynomials at c, for every natural charge M per vertex.
-/

open Finset SimpleGraph Polynomial RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut

namespace CommonCut

private theorem singleton_hull {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) (x : V) :
    tree_metric_hull G {x}={x} := by
  ext y
  rw [tree_metric_hull_mem]
  simp only [mem_singleton,exists_eq_left,SimpleGraph.dist_self]
  constructor
  · intro h
    exact (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist x y=0)).symm
  · rintro rfl; simp

private theorem across {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree) (p c : V)
    (edge : G.Adj p c) (U W : Finset V) (u : U.Nonempty) (w : W.Nonempty)
    (sep : ∀ x∈U,∀ y∈W,G.dist x y=G.dist x p+1+G.dist c y) :
    rootHull G c U=rootHull G p U ∪ {c} := by
  obtain ⟨y,hy⟩ := w
  have d (x) (hx : x∈U) : G.dist x c=G.dist x p+1 := by
    have hh := sep x hx y hy
    have h1 := ht.connected.dist_triangle (u := x) (v := c) (w := y)
    have h2 := ht.connected.dist_triangle (u := x) (v := p) (w := c)
    rw [dist_eq_one_iff_adj.mpr edge] at h2
    omega
  have hh := SaturatedCutMetric.split G ht p c edge U {c} u (singleton_nonempty c)
    (fun x hx z hz => by rw [mem_singleton.mp hz,SimpleGraph.dist_self,add_zero]; exact d x hx)
  have hs : insert c ({c} : Finset V)={c} := insert_eq_of_mem (mem_singleton_self c)
  simpa only [rootHull,union_singleton,hs,singleton_hull G ht] using hh

theorem at_edge {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (p c : Fin v) (edge : G.Adj p c) (L R : Finset (Fin q))
    (ln : L.Nonempty) (rn : R.Nonempty) (ld : Disjoint L R) (lu : L∪R=univ)
    (hp : p∈tree_metric_hull G (L.image t)) (hc : c∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist c (t j))
    (a : Fin m → Fin v) (M : ℕ) :
    let A := poly G t a M p L
    let B := poly G t a M c R
    poly G t a M c univ = term 0 (charge a M {c})*A + B + A*B := by
  classical
  let n (p : Fin v) (U : Finset (Fin q)) := charge a M (rootHull G p (U.image t))
  let f (p : Fin v) (U : Finset (Fin q)) := term U.card (n p U)
  have sepV {U W : Finset (Fin q)} (u : U⊆L) (w : W⊆R) :
      ∀ x∈U.image t,∀ y∈W.image t,G.dist x y=G.dist x p+1+G.dist c y := by
    rintro _ hx _ hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact sep i (u hi) j (w hj)
  have inside {U W : Finset (Fin q)} (u : U∈subs L) (w : W∈subs R) :
      c∈tree_metric_hull G ((U∪W).image t) := by
    rw [image_union,SaturatedCutMetric.split G ht p c edge _ _ ((mem_subs.mp u).1.image _)
      ((mem_subs.mp w).1.image _) (sepV (mem_subs.mp u).2 (mem_subs.mp w).2)]
    exact mem_union_right _ (tree_metric_hull_extensive G _ (mem_insert_self ..))
  have scalar (U) (u : U∈subs L) : f c U=term 0 (charge a M {c})*f p U := by
    have hu := mem_subs.mp u
    have cr := across G ht p c edge (U.image t) (R.image t) (hu.1.image _) (rn.image _) (sepV hu.2 Subset.rfl)
    have sub : rootHull G p (U.image t)⊆tree_metric_hull G (L.image t) :=
      tree_metric_hull_le_connected ht (tree_metric_hull_connected ht (ln.image _))
        (insert_subset hp ((image_subset_image hu.2).trans (tree_metric_hull_extensive G _)))
    have dis : Disjoint (rootHull G p (U.image t)) {c} :=
      hd.mono sub (singleton_subset_iff.mpr hc)
    simp only [f,n,cr,charge_union a M _ _ dis]
    rw [add_comm (charge a M (rootHull G p (U.image t))),←term_add,zero_add]
  have eq := cross_sum L R ld (f c) (f p) (f c) (fun U u W w => by
    have hh := RecoverableCut.split_observation G ht t p c edge L R hp hc hd sep U W u w a M
    change charge a M (tree_metric_hull G ((U∪W).image t))=_ at hh
    simp only [f,n,rootHull,(tree_metric_hull_insert_iff ht).mpr (inside u w)]
    rw [hh,card_union_of_disjoint (ld.mono (mem_subs.mp u).2 (mem_subs.mp w).2),term_add]
    rfl)
  rw [lu,sum_congr rfl scalar,←mul_sum] at eq
  exact eq

end CommonCut

open CommonCut in
theorem rooted_whole_tree_from_incident_cut {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (p c : Fin v) (edge : G.Adj p c) (L R : Finset (Fin q))
    (ln : L.Nonempty) (rn : R.Nonempty) (ld : Disjoint L R) (lu : L∪R=univ)
    (hp : p∈tree_metric_hull G (L.image t)) (hc : c∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) p+1+G.dist c (t j))
    (a : Fin m → Fin v) (M : ℕ) :
    let O := obs G t a
    poly G t a M c univ =
      term 0 (charge a M {c})*post M O R + post M O L + pre M O univ-pre M O L-pre M O R := by
  have h := edge_products G ht t p c edge L R ln rn ld lu hp hc hd sep a M
  have hh := at_edge G ht t p c edge L R ln rn ld lu hp hc hd sep a M
  dsimp only at h hh ⊢
  rw [h.2.1,h.2.2,h.1,hh]
  ring



open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut CommonCut

namespace CommonCut

theorem full_pre {v m q : ℕ} (hv : 2 ≤ v) (hq : 0<q)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) (M : ℕ) :
    pre M (obs G t a) univ=pre M (obs G t b) univ := by
  classical
  have eq := (saturated_side_polynomial_observations hv G ht t henum a b ha hb hlaw M (fun k _ => k=q)).1
  have un (u : Fin m → Fin v) : families (obs G t u) (fun k _ => k=q)={univ} := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hh; apply S.eq_univ_of_card; simpa using hh.2
    · rintro rfl
      exact ⟨⟨⟨0,hq⟩,mem_univ _⟩,by simp⟩
  simpa only [un,sum_singleton] using eq

structure Family {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) where
  sides : Finset (Finset (Fin q))
  exists_side : sides.Nonempty
  endpoint : Finset (Fin q) → Fin v
  nonempty : ∀ S∈sides,S.Nonempty ∧ Sᶜ.Nonempty
  edge : ∀ S∈sides,G.Adj (endpoint S) c
  endpoint_in : ∀ S∈sides,endpoint S∈tree_metric_hull G (S.image t)
  center_in : ∀ S∈sides,c∈tree_metric_hull G (Sᶜ.image t)
  disjoint : ∀ S∈sides,Disjoint (tree_metric_hull G (S.image t)) (tree_metric_hull G (Sᶜ.image t))
  distance : ∀ S∈sides,∀ i∈S,∀ j∈Sᶜ,G.dist (t i) (t j)=G.dist (t i) (endpoint S)+1+G.dist c (t j)
  forward : ℕ → ℕ → Prop
  backward : ℕ → ℕ → Prop
  detect : ∀ S : Finset (Fin q), S.Nonempty →
    (forward S.card (tree_metric_hull G (S.image t)).card ↔ S∈sides)
  detect_compl : ∀ S : Finset (Fin q), S.Nonempty →
    (backward S.card (tree_metric_hull G (S.image t)).card ↔ Sᶜ∈sides)

theorem Family.hist_eq {v m q : ℕ} (hv : 2 ≤ v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) (M : ℕ)
    (c : Fin v) (d : Family G t c) :
    let A := obs G t a
    let B := obs G t b
    (∑ S ∈ d.sides,pre M A S)=(∑ S ∈ d.sides,pre M B S) ∧
    (∑ S ∈ d.sides,post M A S)=(∑ S ∈ d.sides,post M B S) ∧
    (∑ S ∈ d.sides,pre M A Sᶜ)=(∑ S ∈ d.sides,pre M B Sᶜ) ∧
    (∑ S ∈ d.sides,post M A Sᶜ)=(∑ S ∈ d.sides,post M B Sᶜ) := by
  classical
  have law := saturated_side_polynomial_observations hv G ht t henum a b ha hb hlaw M
  have forw (u : Fin m → Fin v) : families (obs G t u) d.forward=d.sides := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and]
    exact ⟨fun h => (d.detect S h.1).mp h.2,fun h => ⟨(d.nonempty S h).1,(d.detect S (d.nonempty S h).1).mpr h⟩⟩
  have back (u : Fin m → Fin v) : families (obs G t u) d.backward=d.sides.image (fun S => Sᶜ) := by
    ext S
    simp only [families,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨hn,hp⟩
      exact ⟨Sᶜ,(d.detect_compl S hn).mp hp,compl_compl _⟩
    · rintro ⟨T,hT,rfl⟩
      have hn := (d.nonempty T hT).2
      exact ⟨hn,(d.detect_compl Tᶜ hn).mpr (by simpa using hT)⟩
  have a1 := law d.forward
  have a2 := law d.backward
  dsimp only at a1 a2
  simp only [forw] at a1
  simp only [back] at a2
  have sums (f : Finset (Fin q) → Code) :
      (∑ y ∈ d.sides.image (fun S => Sᶜ),f y) = ∑ x ∈ d.sides,f xᶜ :=
    sum_image (fun _ _ _ _ h => compl_injective h)
  rw [sums,sums,sums,sums] at a2
  exact ⟨a1.1,a1.2,a2.1,a2.2⟩

theorem Family.formula {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (c : Fin v) (d : Family G t c) (a : Fin m → Fin v) (M : ℕ) :
    let O := obs G t a
    (d.sides.card : Code)*poly G t a M c univ =
      term 0 (charge a M {c})*(∑ S ∈ d.sides,post M O Sᶜ) + (∑ S ∈ d.sides,post M O S) +
      (d.sides.card : Code)*pre M O univ - (∑ S ∈ d.sides,pre M O S) - (∑ S ∈ d.sides,pre M O Sᶜ) := by
  classical
  have each (S) (hS : S∈d.sides) := rooted_whole_tree_from_incident_cut G ht t (d.endpoint S) c (d.edge S hS)
    S Sᶜ (d.nonempty S hS).1 (d.nonempty S hS).2 disjoint_compl_right sup_compl_eq_top
    (d.endpoint_in S hS) (d.center_in S hS) (d.disjoint S hS) (d.distance S hS) a M
  have all_ := sum_congr (s₁ := d.sides) rfl each
  simpa only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] using all_

end CommonCut

open CommonCut in
theorem fixed_core_incident_family_rooted_recovery {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (M : ℕ) (c : Fin v) (d : Family G t c) (he : charge a M {c}=charge b M {c}) :
    poly G t a M c univ=poly G t b M c univ := by
  classical
  obtain ⟨S,hS⟩ := d.exists_side
  obtain ⟨i,_⟩ := (d.nonempty S hS).1
  have hq : 0<q := Nat.zero_lt_of_lt i.isLt
  have total := full_pre hv hq G ht t henum a b ha hb hlaw M
  obtain ⟨p,s,pc,sc⟩ := Family.hist_eq hv G ht t henum a b ha hb hlaw M c d
  have l := Family.formula G ht t c d a M
  have r := Family.formula G ht t c d b M
  dsimp only at p s pc sc total l r
  rw [he,sc,s,pc,p,total] at l
  apply mul_left_cancel₀ _ (l.trans r.symm)
  exact_mod_cast (card_pos.mpr d.exists_side).ne'



open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut CommonCut Polynomial

namespace HubSlope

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

noncomputable def slope : Code →+ ℚ :=
    (evalRingHom (1 : ℚ)).toAddMonoidHom.comp
      ((Polynomial.derivative (R := ℚ)).toAddMonoidHom.comp (evalRingHom (0 : ℚ[X])).toAddMonoidHom)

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

theorem poly_slope {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (M : ℕ) (c : Fin v) (S : Finset (Fin q)) (hn : S.Nonempty)
    (hc : c∈tree_metric_hull G (S.image t)) : slope (poly G t a M c S)=-(charge a M {c} : ℚ) := by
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
  have common (x) : (∀ i∈S,D x i) ↔ x=c := by
    obtain ⟨u,hu,w,hw,dist⟩ := tree_metric_hull_mem.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    constructor
    · intro h
      have hh := mem_inter.mpr ⟨h i hi,h j hj⟩
      rwa [core_interval_overlap_at_median G ht c (t i) (t j) dist,mem_singleton] at hh
    · rintro rfl i _
      exact (core_interval_mem ..).mpr (by simp)
  unfold poly
  rw [map_sum,sum_congr rfl one,powset]
  change ∑ U ∈ S.powerset,∑ x : Fin v,_ = _
  rw [sum_comm]
  have each (x : Fin v) : (∑ U ∈ S.powerset,if ∃ i∈U,D x i then
      (-1 : ℚ)^U.card*(charge a M {x} : ℚ) else 0) =
      if x=c then -(charge a M {x} : ℚ) else 0 := by
    have eq := congrArg (fun s : ℚ => s*(charge a M {x} : ℚ)) (hits S hn (D x))
    simpa only [sum_mul,ite_mul,zero_mul,neg_one_mul,common x] using eq
  rw [sum_congr rfl (fun x _ => each x)]
  simp

end HubSlope

open Polynomial Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut CommonCut HubSlope in
theorem fixed_core_common_hub_rooted_polynomial {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (M : ℕ) (c : Fin v) (d : Family G t c) :
    charge a M {c}=charge b M {c} ∧ poly G t a M c univ=poly G t b M c univ := by
  classical
  have single (u : Fin m → Fin v) (S) (h : S∈d.sides) : slope (post M (obs G t u) S)=-(charge u M {c} : ℚ) := by
    have e := edge_products G ht t (d.endpoint S) c (d.edge S h) S Sᶜ
      (d.nonempty S h).1 (d.nonempty S h).2 disjoint_compl_right sup_compl_eq_top
      (d.endpoint_in S h) (d.center_in S h) (d.disjoint S h) (d.distance S h) u M
    rw [e.2.1]
    exact poly_slope G ht t u M c Sᶜ (d.nonempty S h).2 (d.center_in S h)
  have h := congrArg HubSlope.slope (Family.hist_eq hv G ht t henum a b ha hb hlaw M c d).2.1
  simp only [map_sum,sum_congr rfl (single a),sum_congr rfl (single b),sum_const,nsmul_eq_mul] at h
  have hn : (d.sides.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr d.exists_side).ne'
  have he : charge a M {c}=charge b M {c} := by exact_mod_cast neg_inj.mp (mul_left_cancel₀ hn h)
  exact ⟨he,fixed_core_incident_family_rooted_recovery hv G ht t henum a b ha hb hlaw M c d he⟩
