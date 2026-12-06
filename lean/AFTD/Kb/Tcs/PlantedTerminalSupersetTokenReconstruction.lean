import AFTD.Prelude
import AFTD.Kb.Tcs.RootedSpanPolynomialArbitraryStemPrime
import AFTD.Kb.Tcs.FixedCoreRegularInteriorReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# planted_terminal_superset_token_reconstruction

Topic: graphs   Node: f994b242dabc

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On any finite unit tree, two selected vertex sets each containing all tips are equivalent under a tree automorphism when their planted polynomials agree on both sides of corresponding oriented edges. A selected interior site is an extra optional token.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint PlantedForest
namespace MarkedSites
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

private theorem cap_many {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (p : Fin v)
    (N : Finset (Fin v)) (f : Fin v → Finset (Fin q)) :
    cap G t p (N.biUnion f)=N.biUnion (fun u => cap G t p (f u)) := by
  ext x
  simp only [cap,mem_biUnion]
  aesop


abbrev V (v : ℕ) := Fin v
def em {v : ℕ} : Fin 0 → V v := Fin.elim0
noncomputable def localSet {v : ℕ} (G : SimpleGraph (V v)) (A : Finset (V v)) (c p : V v) := A∩side G c p
noncomputable def port {v : ℕ} (G : SimpleGraph (V v)) (A : Finset (V v)) (c p : V v) : Code :=
  PlantedSpan.code G (Function.Embedding.refl _) em 1 p (localSet G A c p)
def tips {v : ℕ} (G : SimpleGraph (V v)) [DecidableRel G.Adj] := univ.filter (fun x : V v => G.degree x=1)
noncomputable def childSet {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (c p : V v) := (G.neighborFinset p).erase c

private theorem inside {v} (G : SimpleGraph (V v)) (ht : G.IsTree) (A : Finset (V v)) {p u : V v} (e : G.Adj p u) :
    cap G (Function.Embedding.refl _) p (localSet G A p u)⊆side G p u := by
  let S := localSet G A p u
  have sub : S⊆labels (Function.Embedding.refl _) (side G p u) := fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).2⟩
  by_cases n : S.Nonempty
  · rw [cap_child G ht _ e _ sub n]
    apply ReducedSide.hull_inside G ht e
    apply insert_subset (top_mem G e)
    rintro _ hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_inter.mp hi).2
  · change cap G _ p S⊆_
    rw [not_nonempty_iff_eq_empty.mp n]; simp [cap]

private theorem forest_one {v} (G : SimpleGraph (V v)) (ht : G.IsTree) (A : Finset (V v)) {p u : V v} (e : G.Adj p u) :
    forest G (Function.Embedding.refl _) em 1 p (localSet G A p u)=port G A p u := by
  unfold forest port PlantedSpan.code poly; congr 1
  apply sum_congr rfl; intro U h
  have inside : U⊆labels (Function.Embedding.refl _) (side G p u) := by
    intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp ((mem_subs.mp h).2 hx)).2⟩
  rw [cap_child G ht _ e U inside (mem_subs.mp h).1]

private theorem forest_many {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree) (A : Finset (V v))
    (p : V v) (N : Finset (V v)) (inc : N⊆G.neighborFinset p) :
    forest G (Function.Embedding.refl _) em 1 p (N.biUnion (localSet G A p))=∏ u∈N,port G A p u := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [forest,subs]
  | @insert u N hn ih =>
    have eu := (G.mem_neighborFinset p u).mp (inc (mem_insert_self ..))
    have ins : N⊆G.neighborFinset p := (subset_insert ..).trans inc
    have ds (w) (hw : w∈N) := child_disjoint G ht eu ((G.mem_neighborFinset p w).mp (ins hw)) (fun h => hn (h ▸ hw))
    have ld : Disjoint (localSet G A p u) (N.biUnion (localSet G A p)) := by
      apply Finset.disjoint_left.mpr; rintro i hi hj
      obtain ⟨w,hw,hit⟩ := mem_biUnion.mp hj
      exact Finset.disjoint_left.mp (ds w hw) (mem_inter.mp hi).2 (mem_inter.mp hit).2
    have hd : Disjoint (cap G (Function.Embedding.refl _) p (localSet G A p u))
        (cap G (Function.Embedding.refl _) p (N.biUnion (localSet G A p))) := by
      rw [cap_many]; apply Finset.disjoint_left.mpr; intro x hx hy
      obtain ⟨w,hw,hit⟩ := mem_biUnion.mp hy
      exact Finset.disjoint_left.mp (ds w hw) (inside G ht A eu hx) (inside G ht A ((G.mem_neighborFinset p w).mp (ins hw)) hit)
    rw [biUnion_insert,prod_insert hn,forest_union G _ _ _ _ _ _ ld hd,forest_one G ht A eu,ih ins]

theorem recurrence {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree) (A : Finset (V v))
    {c p : V v} (e : G.Adj c p) : port G A c p=1+term 0 1*((if p∈A then X else 1)*(∏ u∈childSet G c p,port G A p u)-1) := by
  classical
  let N := childSet G c p
  let B:=N.biUnion (localSet G A p)
  have part : localSet G A c p=(if p∈A then {p} else ∅)∪B := by
    unfold localSet at *
    rw [children_partition G ht e]; ext x
    by_cases h : p∈A <;> simp [B,N,childSet,localSet,h,mem_biUnion] <;> grind
  have no : p∉B := by simp [B,localSet,mem_biUnion,mem_side]
  have fm := forest_many G ht A p N (erase_subset ..)
  have factor : forest G (Function.Embedding.refl _) em 1 p (localSet G A c p)=
       (if p∈A then X else 1)*(∏ u∈N,port G A p u) := by
    rw [part]
    by_cases hit : p∈A
    · rw [if_pos hit,if_pos hit,forest_union]
      · have cap0 : cap G (Function.Embedding.refl _) p {p}=∅ := by
          ext y
          simp only [cap,singleton_biUnion,mem_erase,notMem_empty,iff_false,Function.Embedding.refl_apply,core_interval_mem,SimpleGraph.dist_self]
          rintro ⟨ne,eq⟩; exact ne ((ht.connected.dist_eq_zero_iff.mp (by omega : G.dist p y=0)).symm)
        have ss : subs ({p} : Finset (V v))={{p}} := by
          ext S; rw [mem_subs,mem_singleton]
          exact ⟨fun h => eq_of_subset_of_card_le h.2 (by simpa using h.1.card_pos),by rintro rfl; exact ⟨singleton_nonempty _,Subset.rfl⟩⟩
        have val : forest G (Function.Embedding.refl _) em 1 p {p}=X := by simp [forest,ss,cap0,charge,term]
        rw [val,fm]
      · exact disjoint_singleton_left.mpr no
      · apply Finset.disjoint_left.mpr
        intro y hy _
        obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
        rw [mem_singleton.mp hi] at h
        have ne := (mem_erase.mp h).1; have d := (core_interval_mem ..).mp (mem_erase.mp h).2
        simp only [Function.Embedding.refl_apply,SimpleGraph.dist_self] at d
        exact ne ((ht.connected.dist_eq_zero_iff.mp (by omega : G.dist p y=0)).symm)
    · simpa [hit] using fm
  change 1+poly G _ _ _ p _=_
  rw [term_root G ht, factor]
  simp [charge,em,N]
end MarkedSites

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
namespace MarkedSites
variable {v : ℕ}
theorem nonempty (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {A : Finset (V v)} (cover : tips G⊆A) {c p} (e : G.Adj c p) : (localSet G A c p).Nonempty := by
  obtain ⟨x,hx,l⟩ := ReducedSide.terminal_exists G ht e
  exact ⟨x,mem_inter.mpr ⟨cover (mem_filter.mpr ⟨mem_univ _,l⟩),hx⟩⟩

theorem port_prime (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {A : Finset (V v)} (cover : tips G⊆A) {c p} (e : G.Adj c p) : Prime (port G A c p) :=
  rooted_span_polynomial_arbitrary_stem_prime G ht _ _ 1 (by decide) p _ (nonempty G ht cover e)

theorem atom_code (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (A : Finset (V v)) {c p} (e : G.Adj c p) : ((port G A c p).eval 0).eval 0=1 := by
  rw [recurrence G ht A e]
  simp [term]

theorem port_norm (G : SimpleGraph (V v)) (A : Finset (V v)) (c p : V v) : (port G A c p).eval 1=1 :=
  PlantedSpan.eval_one ..

theorem child_lt (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    {c p u} (e : G.Adj c p) (hu : u∈childSet G c p) : (side G p u).card<(side G c p).card := by
  apply card_lt_card
  apply ssubset_of_subset_of_ne
  · rw [children_partition G ht e]
    exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hx⟩)
  · intro he; exact (by simp [mem_side] : p∉side G p u) (he ▸ top_mem G e)

def color (A : Finset (V v)) (x : V v) : ℕ := if x∈A then 1 else 0

theorem match_ports (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (A B : Finset (V v)) (ha : tips G⊆A) (hb : tips G⊆B) {c p d w : V v}
    (e : G.Adj c p) (h : G.Adj d w) (eq : port G A c p=port G B d w) :
    Nonempty (ReducedPaint.Match G (color A) (color B) (side G c p) (side G d w) p w) := by
  classical
  let N:=childSet G c p
  let T:=childSet G d w
  have adjN (u) (hu : u∈N) := (G.mem_neighborFinset p u).mp (mem_erase.mp hu).2
  have adjT (u) (hu : u∈T) := (G.mem_neighborFinset w u).mp (mem_erase.mp hu).2
  have ee : (if p∈A then (X : Code) else 1)*(∏ u∈N,port G A p u)=
      (if w∈B then X else 1)*(∏ u∈T,port G B w u) := by
    rw [recurrence G ht A e,recurrence G ht B h] at eq
    exact sub_left_inj.mp (mul_left_cancel₀ (by simp [term] : term 0 1≠0) (add_left_cancel eq))
  have normN : (((∏ u∈N,port G A p u).eval 0).eval 0)=1 := by
    simp only [eval_prod]
    exact prod_eq_one (fun u hu => atom_code G ht A (adjN u hu))
  have normT : (((∏ u∈T,port G B w u).eval 0).eval 0)=1 := by
    simp only [eval_prod]
    exact prod_eq_one (fun u hu => atom_code G ht B (adjT u hu))
  have col : p∈A ↔ w∈B := by
    have test := congrArg (fun P : Code => (P.eval 0).eval 0) ee
    by_cases hp : p∈A <;> by_cases hw : w∈B <;> simp [hp,hw,normN,normT] at test ⊢
  have prod_ : (∏ u∈N,port G A p u)=∏ u∈T,port G B w u := by
    simp only [col] at ee
    apply mul_left_cancel₀ _ ee
    split <;> simp
  obtain ⟨E,Em,Ec⟩ := normalized_planted_factors_match N T _ _
    (fun u hu => port_prime G ht ha (adjN u hu)) (fun u hu => port_prime G ht hb (adjT u hu))
    (fun u _ => port_norm ..) (fun u _ => port_norm ..) prod_
  rw [children_partition G ht e,children_partition G ht h]
  apply ReducedPaint.glue G ht _ _ p w N T (erase_subset ..) (erase_subset ..) E Em (by simp [color,col])
  intro u hu
  exact match_ports G ht A B ha hb (adjN u hu) (adjT (E u) ((Em _).mp hu)) (Ec u hu)
termination_by (side G c p).card
decreasing_by exact child_lt G ht e hu
end MarkedSites

open Finset SimpleGraph Polynomial SaturatedSide MarkedSites in
theorem planted_terminal_superset_token_reconstruction {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (A B : Finset (Fin v)) (ha : tips G⊆A) (hb : tips G⊆B) {c p d w : Fin v}
    (e : G.Adj c p) (h : G.Adj d w) (l : port G A c p=port G B d w) (r : port G A p c=port G B w d) :
    ∃ E : G ≃g G,∀ x,x∈A ↔ E x∈B := by
  obtain ⟨L⟩ := match_ports G ht A B ha hb e h l
  obtain ⟨R⟩ := match_ports G ht A B ha hb e.symm h.symm r
  obtain ⟨M⟩ := ReducedPaint.join_edge G ht (color A) (color B) e h L R
  obtain ⟨E,hE⟩ := ReducedPaint.global G _ _ M
  refine ⟨E,fun x => ?_⟩
  have hx := hE x
  by_cases a : x∈A <;> by_cases b : E x∈B <;> simp [color,a,b] at hx ⊢
