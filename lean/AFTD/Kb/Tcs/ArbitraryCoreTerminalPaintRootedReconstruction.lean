import AFTD.Prelude
import AFTD.Kb.Tcs.RootedSpanPolynomialArbitraryStemPrime
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.Code

/-!
# arbitrary_core_terminal_paint_rooted_reconstruction

Topic: graphs   Node: 2e81b3d66c37

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For arbitrary known unit trees, including every arrangement of degree-two sites, the two oriented polynomials at an edge determine a terminal-supported allocation up to automorphism and relabeling, provided the baseline exceeds the number of labels.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint
namespace TerminalPaint
private theorem term_deg (n w : ℕ) : (term n w).natDegree=n := by
  have h : ((X : Code)-1).natDegree=1 := by simpa using natDegree_X_sub_C (1 : ℚ[X])
  simp only [term,natDegree_mul_C (pow_ne_zero w X_ne_zero),natDegree_pow,h,mul_one]

private theorem leading (n w : ℕ) : (term n w).coeff n=(X : ℚ[X])^w := by
  conv_lhs => arg 2; rw [←term_deg n w]
  rw [coeff_natDegree]
  simp only [term,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C]
  have h : (((X : Code)-1)).Monic := by simpa using monic_X_sub_C (1 : ℚ[X])
  rw [h,one_pow,one_mul]

private theorem subset_top {q} (S : Finset (Fin q)) (w : Finset (Fin q) → ℕ) (ne : S.Nonempty) :
    (∑ T∈subs S,term T.card (w T)).natDegree=S.card ∧
      (∑ T∈subs S,term T.card (w T)).coeff S.card=(X : ℚ[X])^(w S) := by
  have top : (∑ T∈subs S,term T.card (w T)).coeff S.card=(X : ℚ[X])^(w S) := by
    rw [finsetSum_coeff,sum_eq_single S,leading]
    · intro U h na
      apply coeff_eq_zero_of_natDegree_lt
      rw [term_deg]
      exact card_lt_card (ssubset_of_subset_of_ne (mem_subs.mp h).2 na)
    · exact fun no => (no (mem_subs.mpr ⟨ne,Subset.rfl⟩)).elim
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ (top ▸ pow_ne_zero _ X_ne_zero),top⟩
  exact natDegree_sum_le_of_forall_le _ _ (fun U h => (term_deg _ _) ▸ card_le_card (mem_subs.mp h).2)


noncomputable def branchCode {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (M : ℕ) (p u : Fin v) :=
  PlantedSpan.code G t a M u (labels t (side G p u))
noncomputable def hull {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p u : Fin v) :=
  rootHull G u ((labels t (side G p u)).image t)

theorem top_measure {v m q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a : Fin m → Fin v) (M : ℕ)
    {p u : Fin v} (e : G.Adj p u) :
    (branchCode G t a M p u).leadingCoeff=(X : ℚ[X])^(charge a M (hull G t p u)) := by
  let L:=labels t (side G p u)
  have hn : L.Nonempty := side_nonempty G ht t hd e
  have pos := card_pos.mpr hn
  rw [leadingCoeff,branchCode,PlantedSpan.degree]
  change (1+∑ U∈subs L,term U.card (charge a M (rootHull G u (U.image t))) : Code).coeff L.card=_
  rw [coeff_add,coeff_one,if_neg (by omega),zero_add]
  exact (subset_top L _ hn).2

theorem root_mem {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p u : Fin v) : u∈hull G t p u :=
  tree_metric_hull_extensive G _ (mem_insert_self ..)

theorem tip_eq_hull {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) {p u : Fin v} (e : G.Adj p u) :
    G.degree u=1 ↔ hull G t p u={u} := by
  constructor
  · intro leaf
    have sz := card_erase_of_mem ((G.mem_neighborFinset u p).mpr e.symm)
    rw [card_neighborFinset_eq_degree,leaf] at sz
    have empty : (G.neighborFinset u).erase p=∅ := card_eq_zero.mp (by omega)
    have sing : side G p u={u} := by simpa [empty] using children_partition G ht e
    apply Subset.antisymm _ (singleton_subset_iff.mpr (root_mem ..))
    intro y hy
    obtain ⟨v,hv,w,hw,hh⟩ := tree_metric_hull_mem.mp hy
    have co {x : Fin _} (hx : x∈insert u ((labels t (side G p u)).image t)) : x=u := by
      rcases mem_insert.mp hx with h|h
      · exact h
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_singleton.mp (sing ▸ (mem_filter.mp hj).2)
    rw [co hv,co hw,dist_self] at hh
    exact mem_singleton.mpr (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist u y=0)).symm
  · intro eq
    obtain ⟨i,hi⟩ := side_nonempty G ht t hd e
    have inside : t i∈hull G t p u := tree_metric_hull_extensive G _ (mem_insert_of_mem (mem_image_of_mem t hi))
    exact (hd u).mpr ⟨i,mem_singleton.mp (eq ▸ inside)⟩

theorem card_one {V : Type*} [DecidableEq V] {A : Finset V} {x : V} (h : x∈A) : A.card=1 ↔ A={x} :=
  ⟨fun eq => (eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simp [eq])).symm,fun eq => by simp [eq]⟩

private theorem split_mass {v m} (a b : Fin m → Fin v) {A B : Finset (Fin v)} {M : ℕ} (hm : m<M)
    (eq : charge a M A=charge b M B) : A.card=B.card := by
  let aw:=(univ.filter (fun i : Fin m => a i∈A)).card
  let bw:=(univ.filter (fun i : Fin m => b i∈B)).card
  have ha : aw<M := lt_of_le_of_lt (by simpa [aw] using card_le_univ (univ.filter (fun i : Fin m => a i∈A))) hm
  have hb : bw<M := lt_of_le_of_lt (by simpa [bw] using card_le_univ (univ.filter (fun i : Fin m => b i∈B))) hm
  have pos : 0<M := by omega
  change M*A.card+aw=M*B.card+bw at eq
  have div := congrArg (fun n : ℕ => n/M) eq
  simpa [Nat.mul_add_div pos,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.add_comm,Nat.mul_comm] using div

private theorem internal_charge {v m} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (a : Fin m → Fin v) (tips : ∀ i,G.degree (a i)=1) (M : ℕ) (p : Fin v) (h : G.degree p≠1) :
    charge a M {p}=M := by
  have eq : (univ.filter (fun i : Fin m => a i∈({p} : Finset _)))=∅ := by
    apply filter_eq_empty_iff.mpr
    intro i _ he
    exact h ((mem_singleton.mp he) ▸ tips i)
  simp only [charge,card_singleton,mul_one,eq,card_empty,add_zero]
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
    exact (by simp [mem_side] : p∉side G p u) (he ▸ top_mem G e)

private theorem forest_pair {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → V v) (M : ℕ) (positive : 0<M)
    (p w : V v) (N T : Finset (V v)) (inN : N⊆G.neighborFinset p) (inT : T⊆G.neighborFinset w)
    (hp : charge a M {p}=charge b M {w})
    (poly_ : poly G t a M p (N.biUnion (fun u => labels t (side G p u)))=
      poly G t b M w (T.biUnion (fun u => labels t (side G w u)))) :
    ∃ E : Equiv.Perm (V v),(∀ u,u∈N ↔ E u∈T) ∧ ∀ u∈N,branchCode G t a M p u=branchCode G t b M w (E u) := by
  rw [rooted_terminal_forest_product G ht t a M p N inN,rooted_terminal_forest_product G ht t b M w T inT] at poly_
  change charge a M {p}=charge b M {w} at hp
  rw [hp] at poly_
  have nz : term 0 (charge b M {w})≠0 := by simp [term]
  have eq := sub_left_inj.mp (mul_left_cancel₀ nz poly_)
  apply normalized_planted_factors_match N T _ _ _ _ (fun u _ => PlantedSpan.eval_one ..) (fun u _ => PlantedSpan.eval_one ..) eq
  · intro u hu; exact rooted_span_polynomial_arbitrary_stem_prime G ht t a M positive u _ (side_nonempty G ht t henum ((G.mem_neighborFinset p u).mp (inN hu)))
  · intro u hu; exact rooted_span_polynomial_arbitrary_stem_prime G ht t b M positive u _ (side_nonempty G ht t henum ((G.mem_neighborFinset w u).mp (inT hu)))


theorem match_side {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → V v)
    (ha : ∀ i,G.degree (a i)=1) (hb : ∀ i,G.degree (b i)=1) (M : ℕ) (hm : m<M)
    (c p d w : V v) (e : G.Adj c p) (h : G.Adj d w) (eq : branchCode G t a M c p=branchCode G t b M d w) :
    Nonempty (ReducedPaint.Match G (fun x => charge a M {x}) (fun x => charge b M {x}) (side G c p) (side G d w) p w) := by
  classical
  have lead := congrArg Polynomial.leadingCoeff eq
  rw [top_measure G ht t hd a M e,top_measure G ht t hd b M h] at lead
  have total := congrArg Polynomial.natDegree lead
  simp only [natDegree_X_pow] at total
  have sizes := split_mass a b hm total
  have leafEquiv : G.degree p=1 ↔ G.degree w=1 := by
    rw [tip_eq_hull G ht t hd e,tip_eq_hull G ht t hd h,←card_one (root_mem ..),←card_one (root_mem ..),sizes]
  by_cases leaf : G.degree p=1
  · have leaf' := leafEquiv.mp leaf
    have root : charge a M {p}=charge b M {w} := by rwa [(tip_eq_hull G ht t hd e).mp leaf,(tip_eq_hull G ht t hd h).mp leaf'] at total
    have empty {x y} (edge : G.Adj x y) (l : G.degree y=1) : (G.neighborFinset y).erase x=∅ := by
      have size := card_erase_of_mem ((G.mem_neighborFinset y x).mpr edge.symm)
      rw [card_neighborFinset_eq_degree,l] at size
      exact card_eq_zero.mp (by omega)
    rw [children_partition G ht e,children_partition G ht h,empty e leaf,empty h leaf']
    simp only [biUnion_empty,insert_empty_eq]
    refine ⟨⟨fun _ => w,rfl,by simp,?_,?_⟩⟩
    · intro x hx; exact (mem_singleton.mp hx) ▸ root
    · intro x hx y hy xy; exact False.elim (G.irrefl (show G.Adj p p by simpa only [mem_singleton.mp hx,mem_singleton.mp hy] using xy))
  · have notw := mt leafEquiv.mpr leaf
    have root := (internal_charge G a ha M p leaf).trans (internal_charge G b hb M w notw).symm
    let N := (G.neighborFinset p).erase c
    let T := (G.neighborFinset w).erase d
    have polyEq := add_left_cancel (show 1+poly G t a M p (labels t (side G c p))=1+poly G t b M w (labels t (side G d w)) from eq)
    rw [tips_join G ht t hd e leaf,tips_join G ht t hd h notw] at polyEq
    obtain ⟨E,Emem,Ec⟩ := forest_pair G ht t hd a b M (by omega) p w N T (erase_subset ..) (erase_subset ..) root polyEq
    rw [children_partition G ht e,children_partition G ht h]
    apply glue G ht _ _ p w N T (erase_subset ..) (erase_subset ..) E Emem root
    intro u hu
    exact match_side G ht t hd a b ha hb M hm p u w (E u) ((G.mem_neighborFinset p u).mp (mem_erase.mp hu).2)
      ((G.mem_neighborFinset w (E u)).mp (mem_erase.mp ((Emem u).mp hu)).2) (Ec u hu)
termination_by (side G c p).card
decreasing_by exact child_lt G ht e hu
end TerminalPaint

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint TerminalPaint in
theorem arbitrary_core_terminal_paint_rooted_reconstruction {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → V v) (ha : ∀ i,G.degree (a i)=1) (hb : ∀ i,G.degree (b i)=1) (M : ℕ) (hm : m<M)
    (p c w d : V v) (ep : G.Adj c p) (ew : G.Adj d w)
    (l : poly G t a M p (labels t (side G c p))=poly G t b M w (labels t (side G d w)))
    (r : poly G t a M c (labels t (side G p c))=poly G t b M d (labels t (side G w d))) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  obtain ⟨L⟩ := match_side G ht t henum a b ha hb M hm c p d w ep ew (congrArg (fun P : Code => 1+P) l)
  obtain ⟨R⟩ := match_side G ht t henum a b ha hb M hm p c w d ep.symm ew.symm (congrArg (fun P : Code => 1+P) r)
  obtain ⟨M⟩ := join_edge G ht (fun x => charge a M {x}) (fun x => charge b M {x}) ep ew L R
  obtain ⟨e,hp⟩ := global G _ _ M
  have hist (x : Fin v) : (univ.filter fun i => e (a i)=x).card=(univ.filter fun i => b i=x).card := by
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa [charge,e.injective.eq_iff] using hp y
  obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun i => e (a i)) b hist
  exact ⟨e,f,hf⟩
