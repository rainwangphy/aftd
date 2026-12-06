import AFTD.Prelude
import AFTD.Kb.Tcs.ReducedCoreRootedPolynomialReconstruction
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreCommonHubRootedPolynomial
import AFTD.Kb.Tcs.RegularBalancedCutRecognition
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.M

/-!
# fixed_core_regular_interior_reconstruction

Topic: graphs   Node: d58863fb964d

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

Let a known finite core tree with at least two sites have the same degree d at every nonterminal, for some d at least three. Any two terminal-covering assignments of labelled leaves with equal original subtree-length record counts agree up to a core automorphism and a permutation of leaf labels. There is no restriction on the site multiplicities or on the symmetries of the core.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry
namespace ReducedPaint

theorem join_edge {v} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree) (a b : V v → ℕ)
    {p c w d : V v} (ep : G.Adj c p) (ew : G.Adj d w)
    (L : Match G a b (side G c p) (side G d w) p w)
    (R : Match G a b (side G p c) (side G w d) c d) : Nonempty (Match G a b univ univ p w) := by
  classical
  let F (x : V v) := if x∈side G c p then L.run x else R.run x
  have left (x) (h : x∈side G c p) : F x=L.run x := if_pos h
  have right (x) (h : x∈side G p c) : F x=R.run x := by
    rw [←side_compl G ht ep,mem_compl] at h
    exact if_neg h
  have all_ {z u : V v} (e : G.Adj z u) (x : V v) : x∈side G z u ∨ x∈side G u z := by
    rw [←side_compl G ht e,mem_compl]; exact Classical.em _
  have top := (left p (top_mem G ep)).trans L.root
  have flip := (right c (top_mem G ep.symm)).trans R.root
  have sur (y : V v) : ∃ x,F x=y := by
    rcases all_ ew y with inL|inR
    · rw [←L.image] at inL
      obtain ⟨x,hx,xy⟩ := mem_image.mp inL
      exact ⟨x,(left x hx).trans xy⟩
    · rw [←R.image] at inR
      obtain ⟨x,hx,xy⟩ := mem_image.mp inR
      exact ⟨x,(right x hx).trans xy⟩
  refine ⟨⟨F,top,?_,?_,?_⟩⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x,hx⟩ := sur y
    exact mem_image.mpr ⟨x,mem_univ _,hx⟩
  · intro x _
    rcases all_ ep x with l|r
    · rw [left x l]; exact L.weights x l
    · rw [right x r]; exact R.weights x r
  · intro x _ y _ xy
    have cross {x y : V v} (l : x∈side G c p) (r : y∈side G p c) (xy : G.Adj x y) : G.Adj (F x) (F y) := by
      rw [←side_compl G ht ep,mem_compl] at r
      obtain ⟨rfl,rfl⟩ := crossing_adj G ht ep l r xy
      simpa only [top,flip] using ew.symm
    rcases all_ ep x with l|r <;> rcases all_ ep y with l'|r'
    · rw [left x l,left y l']; exact L.edges x l y l' xy
    · exact cross l r' xy
    · exact (cross l' r xy.symm).symm
    · rw [right x r,right y r']; exact R.edges x r y r' xy

theorem matched_edge {v m q} (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → V v)
    (p c w d : V v) (ep : G.Adj c p) (ew : G.Adj d w)
    (l : poly G t a 1 p (labels t (side G c p))=poly G t b 1 w (labels t (side G d w)))
    (r : poly G t a 1 c (labels t (side G p c))=poly G t b 1 d (labels t (side G w d))) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  obtain ⟨L⟩ := side_match G ht t henum reg a b c p d w ep ew (congrArg (fun P : Code => 1+P) l)
  obtain ⟨R⟩ := side_match G ht t henum reg a b p c w d ep.symm ew.symm (congrArg (fun P : Code => 1+P) r)
  obtain ⟨M⟩ := join_edge G ht (paint a) (paint b) ep ew L R
  obtain ⟨e,hp⟩ := global G _ _ M
  have hist (x : Fin v) : (univ.filter fun i => e (a i)=x).card=(univ.filter fun i => b i=x).card := by
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa [paint,charge,e.injective.eq_iff] using hp y
  obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun i => e (a i)) b hist
  exact ⟨e,f,hf⟩

theorem balanced {v m q} (hv : 2≤v) (G : SimpleGraph (V v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (d : ℕ) (d3 : 3≤d) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d)
    (t : Fin q ↪ V v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → V v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (c p : V v) (e : G.Adj c p) (k : (labels t (side G c p)).card=(labels t (side G p c)).card) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  have red (x) : G.degree x=1 ∨ 3≤G.degree x := by rcases reg x with h|h; exact Or.inl h; exact Or.inr (h ▸ d3)
  let L := labels t (side G c p)
  let R := labels t (side G p c)
  have cmp : Lᶜ=R := labels_compl G ht t e
  have ln := side_nonempty G ht t henum e
  have rn := side_nonempty G ht t henum e.symm
  have ld : Disjoint L R := cmp ▸ disjoint_compl_right
  have lu : L∪R=univ := cmp ▸ sup_compl_eq_top
  have hL := hull_side G ht red t henum e
  have hR := hull_side G ht red t henum e.symm
  have h1 : p∈tree_metric_hull G (L.image t) := hL ▸ top_mem G e
  have h2 : c∈tree_metric_hull G (R.image t) := hR ▸ top_mem G e.symm
  have hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)) := by
    rw [hL,hR,←side_compl G ht e]
    exact disjoint_compl_right
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht e (mem_filter.mp hi).2 (mem_filter.mp hj).2
  let P (k n : ℕ) := k=L.card ∧ n=(tree_metric_hull G (L.image t)).card
  have tag (S : Finset (Fin q)) (s : S.Nonempty) := regular_balanced_cut_recognition G ht d d3 reg t henum p c e.symm L R ln rn lu k h1 h2 hd sep S s
  rcases fixed_core_recognizable_cut_rooted_polynomial_pair hv G ht t henum a b ha hb hlaw p c e.symm L R
    ln rn ld lu h1 h2 hd sep P tag 1 with z|z
  · exact matched_edge G ht t henum red a b p c p c e e z.1 z.2
  · exact matched_edge G ht t henum red a b p c c p e e.symm z.1 z.2

end ReducedPaint

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut OrientedTreeSide CubicReconstruct TerminalHubGeometry ReducedPaint in
theorem fixed_core_regular_interior_reconstruction {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (d : ℕ) (d3 : 3≤d) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  have red (x) : G.degree x=1 ∨ 3≤G.degree x := by rcases reg x with h|h; exact Or.inl h; exact Or.inr (h ▸ d3)
  rcases CoreTerminalCentroid.dichotomy G ht d d3 reg t henum with h|h
  · obtain ⟨c,p,e,k⟩ := h
    exact balanced hv G ht d d3 reg t henum a b ha hb hlaw c p e k
  · obtain ⟨p,dp,⟨F⟩⟩ := h
    obtain ⟨root,pol⟩ := fixed_core_common_hub_rooted_polynomial hv G ht t henum a b ha hb hlaw 1 p F
    exact reduced_core_rooted_polynomial_reconstruction G ht t henum red a b p p (by omega) (by omega) root pol
