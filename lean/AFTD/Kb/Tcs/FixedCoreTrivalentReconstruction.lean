import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreCommonHubRootedPolynomial
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.RegularBalancedCutRecognition
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreRecognizableBinaryEdgeReconstruction
import AFTD.Kb.Tcs.WeightedBinaryBranchSpanPolynomialComplete
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.F

/-!
# fixed_core_trivalent_reconstruction

Topic: graphs   Node: cdc640c8815a

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

Let G be any finite core tree on at least two vertices, each of degree one or three. For any two assignments of the same number of labelled leaves to its sites, both covering every core terminal, equality of their full original leaf-order subtree-length record counts implies that a core automorphism and a permutation of the attached leaves align the assignments.
-/

open Finset SimpleGraph Polynomial SaturatedSide SaturatedCutMetric RecoverableCut WeightedBinaryBranch IndexedBranch OrientedTreeSide CubicEdgeChart CubicReconstruct
namespace CubicRootDecode

abbrev CTree (v : ℕ) := IndexedBranch.Tree (Fin v)

private theorem rotate_cover {v} (c : Fin v) (A B C : CTree v) :
    B.sites∪(IndexedBranch.Tree.node c A C).sites=A.sites∪(IndexedBranch.Tree.node c B C).sites := by
  ext x; simp only [IndexedBranch.Tree.sites,mem_union,mem_insert]; tauto

private theorem rotate_graph {v} (c : Fin v) (A B C : CTree v) :
    bridges B (.node c A C)=bridges A (.node c B C) := by
  ext z
  simp only [bridges,IndexedBranch.Tree.links,IndexedBranch.Tree.top,bond,mem_union,mem_insert,mem_singleton]
  tauto

private theorem swap_tail_cover {v} (c : Fin v) (A B C : CTree v) :
    A.sites∪(IndexedBranch.Tree.node c C B).sites=A.sites∪(IndexedBranch.Tree.node c B C).sites := by
  simp only [IndexedBranch.Tree.sites,union_comm C.sites B.sites]

private theorem swap_tail_graph {v} (c : Fin v) (A B C : CTree v) :
    bridges A (.node c C B)=bridges A (.node c B C) := by
  ext z
  simp only [bridges,IndexedBranch.Tree.links,IndexedBranch.Tree.top,mem_union]
  tauto

theorem glue {v} (G : SimpleGraph (Fin v)) (c : Fin v) (A B C : CTree v)
    (ap : A.proper) (bp : (IndexedBranch.Tree.node c B C).proper)
    (ad : Disjoint A.sites (IndexedBranch.Tree.node c B C).sites)
    (ac : A.sites∪(IndexedBranch.Tree.node c B C).sites=univ)
    (graph : ∀ x y,G.Adj x y ↔ (x,y)∈bridges A (.node c B C))
    (f g : Fin v → ℕ) (cg : f c=g c)
    (prodEq : (A.paint f).code*((B.paint f).code*(C.paint f).code) =
      (A.paint g).code*((B.paint g).code*(C.paint g).code)) :
    ∃ e : G ≃g G,∀ x,f x=g (e x) := by
  classical
  have tryEdge (U V W : CTree v) (hc : U.sites∪(IndexedBranch.Tree.node c V W).sites=univ)
      (he : bridges U (.node c V W)=bridges A (.node c B C))
      (h1 : (A.paint f).code=(U.paint g).code)
      (pr : (A.paint f).code*((B.paint f).code*(C.paint f).code) =
         (U.paint g).code*((V.paint g).code*(W.paint g).code)) :
      ∃ e : G ≃g G,∀ x,f x=g (e x) := by
    rw [h1] at pr
    have h2 := mul_left_cancel₀ (code_prime _).ne_zero pr
    apply labelled_binary_cut_graph_relabel G f g A (.node c B C) U (.node c V W)
      ap bp ad ac hc graph (fun x y => he ▸ graph x y) (weighted_binary_branch_span_polynomial_complete _ _ h1)
    apply weighted_binary_branch_span_polynomial_complete
    simp only [IndexedBranch.Tree.paint,Branch.code,cg,h2]
  have dvd : (A.paint f).code ∣ (A.paint g).code*((B.paint g).code*(C.paint g).code) :=
    ⟨_,prodEq.symm⟩
  rcases (code_prime _).dvd_or_dvd dvd with h|h
  · exact tryEdge A B C ac rfl (equal_of_dvd _ _ h) prodEq
  · rcases (code_prime _).dvd_or_dvd h with h|h
    · exact tryEdge B A C ((rotate_cover c A B C).trans ac) (rotate_graph c A B C) (equal_of_dvd _ _ h)
        (by rw [prodEq]; ring)
    · exact tryEdge C A B ((rotate_cover c A C B).trans ((swap_tail_cover c A B C).trans ac))
        ((rotate_graph c A C B).trans (swap_tail_graph c A B C)) (equal_of_dvd _ _ h) (by rw [prodEq]; ring)

theorem formula {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (p c : Fin v) (e : G.Adj p c) (A B C : CTree v)
    (ra : Realizes G c p A) (rb : Realizes G p c (.node c B C)) (a : Fin m → Fin v) :
    poly G t a 1 c univ = Polynomial.C ((Polynomial.X : ℚ[X])^(IndexedBranch.multiplicity a c+1))*
    ((A.paint (IndexedBranch.multiplicity a)).code*((B.paint (IndexedBranch.multiplicity a)).code*
      (C.paint (IndexedBranch.multiplicity a)).code)-1) := by
  classical
  let T := IndexedBranch.Tree.node c B C
  let L := labels t (side G c p)
  let R := labels t (side G p c)
  have la : L.image t=A.tips := (image_labels G t henum _).trans ra.tips.symm
  have lb : R.image t=T.tips := (image_labels G t henum _).trans rb.tips.symm
  have ln : L.Nonempty := image_nonempty.mp (la ▸ tips_nonempty A)
  have rn : R.Nonempty := image_nonempty.mp (lb ▸ tips_nonempty T)
  have cm := side_compl G ht e.symm
  have sd : Disjoint (side G c p) (side G p c) := cm ▸ disjoint_compl_right
  have ld : Disjoint L R := Finset.disjoint_left.mpr (fun i hi hj => Finset.disjoint_left.mp sd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have lu : L∪R=univ := by ext i; simp [L,R,labels,←cm,Classical.em]
  have hL : tree_metric_hull G (L.image t)=side G c p := la ▸ CubicReconstruct.Realizes.hull_eq G ht ra
  have hR : tree_metric_hull G (R.image t)=side G p c := lb ▸ CubicReconstruct.Realizes.hull_eq G ht rb
  have sep (i) (hi : i∈L) (j) (hj : j∈R) := distance_across G ht e.symm (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have eq := CommonCut.at_edge G ht t p c e L R ln rn ld lu (hL ▸ top_mem G e.symm) (hR ▸ top_mem G e)
    (hL ▸ hR ▸ sd) sep a 1
  dsimp only at eq
  have aa := chart_code G ht t L A ra.proper (fun x y h => ((ra.links x y).mp h).2.2) la a
  have bb := chart_code G ht t R T rb.proper (fun x y h => ((rb.links x y).mp h).2.2) lb a
  rw [ra.top] at aa
  change poly G t a 1 c R=_ at bb
  rw [eq,aa,bb]
  have cc : charge a 1 {c}=IndexedBranch.multiplicity a c+1 := by simp [charge,IndexedBranch.multiplicity,add_comm]
  simp only [cc,term,pow_zero,one_mul,T,IndexedBranch.Tree.paint,Branch.code,stem]
  ring

end CubicRootDecode

open CubicRootDecode in
theorem trivalent_core_rooted_polynomial_complete {v m q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (reg : ∀ x,G.degree x=1 ∨ G.degree x=3)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (c : Fin v) (hd : G.degree c=3) (a b : Fin m → Fin v)
    (hc : charge a 1 {c}=charge b 1 {c}) (hh : poly G t a 1 c univ=poly G t b 1 c univ) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  have card := G.card_neighborFinset_eq_degree c
  obtain ⟨p,pc⟩ := card_pos.mp (by omega : 0<(G.neighborFinset c).card)
  have e := ((G.mem_neighborFinset c p).mp pc).symm
  obtain ⟨A,ra⟩ := exists_chart G ht reg c p e.symm
  obtain ⟨T,rb⟩ := exists_chart G ht reg p c e
  have cg : IndexedBranch.multiplicity a c=IndexedBranch.multiplicity b c := by
    simpa [charge,IndexedBranch.multiplicity] using hc
  cases T with
  | leaf x =>
    have he : x=c := rb.top
    subst x
    have hh := rb.tips
    have hx : c∈(side G p c).filter (fun j => G.degree j=1) := hh ▸ mem_singleton_self c
    have deg : G.degree c=1 := (mem_filter.mp hx).2
    omega
  | node x B C =>
    have he : x=c := rb.top
    subst x
    rw [formula G ht t henum p c e A B C ra rb a,formula G ht t henum p c e A B C ra rb b,cg] at hh
    have nz : Polynomial.C ((Polynomial.X : ℚ[X])^(IndexedBranch.multiplicity b c+1)) ≠ (0 : Code) := by simp
    have prodEq := sub_left_inj.mp (mul_left_cancel₀ nz hh)
    have cm := side_compl G ht e.symm
    have sd : Disjoint (side G c p) (side G p c) := cm ▸ disjoint_compl_right
    have su : side G c p∪side G p c=univ := cm ▸ sup_compl_eq_top
    obtain ⟨iso,hi⟩ := glue G c A B C ra.proper rb.proper (ra.sites ▸ rb.sites ▸ sd)
      (ra.sites ▸ rb.sites ▸ su) (bridges_graph G ht e ra rb) _ _ cg prodEq
    have hist (x : Fin v) : (univ.filter fun i => iso (a i)=x).card=(univ.filter fun i => b i=x).card := by
      obtain ⟨y,rfl⟩ := iso.surjective x
      simpa only [iso.injective.eq_iff,IndexedBranch.multiplicity] using hi y
    obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun i => iso (a i)) b hist
    exact ⟨iso,f,hf⟩



open Finset SimpleGraph TerminalHullBoundary CutBoundary OrientedTreeSide ReducedSide CubicReconstruct CommonCut
namespace TerminalHubGeometry

theorem labels_compl {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {b a : Fin v} (e : G.Adj b a) : (labels t (side G b a))ᶜ=labels t (side G a b) := by
  ext i; simp [labels,←side_compl G ht e]

theorem side_nonempty {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) {b a : Fin v} (e : G.Adj b a) : (labels t (side G b a)).Nonempty := by
  obtain ⟨z,hz,leaf⟩ := terminal_exists G ht e
  obtain ⟨i,rfl⟩ := (henum z).mp leaf
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩⟩

theorem hull_side {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    {b a : Fin v} (e : G.Adj b a) : tree_metric_hull G ((labels t (side G b a)).image t)=side G b a := by
  rw [image_labels G t henum]
  exact reduced_tree_side_is_terminal_hull G ht reg _ _ e

theorem side_out {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    {b a : Fin v} (e : G.Adj b a) : outward G (side G b a)=1 := by
  have conn {b a} (ed : G.Adj b a) : (G.induce (side G b a : Set (Fin v))).Connected := by
    rw [←hull_side G ht reg t henum ed]
    exact tree_metric_hull_connected ht ((side_nonempty G ht t henum ed).image _)
  have cm := side_compl G ht e
  exact (AutomaticBalancedTag.single_edge G ht _ _ (conn e) (conn e.symm)
    (cm ▸ disjoint_compl_right) (cm ▸ sup_compl_eq_top) a b (top_mem G e) (top_mem G e.symm) e.symm).1

theorem hull_cut {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (S : Finset (Fin q)) (sn : S.Nonempty)
    (cut : outward G (tree_metric_hull G (S.image t))=1) :
    ∃ b a,G.Adj b a ∧ S=labels t (side G b a) := by
  classical
  let H := tree_metric_hull G (S.image t)
  obtain ⟨⟨p,c⟩,one⟩ := card_eq_one.mp ((arcs_card G H).trans cut)
  have hpc : (p,c)∈arcs G H := one ▸ mem_singleton_self _
  obtain ⟨hp,hc,e⟩ := (mem_filter.mp hpc).2
  change G.Adj p c at e
  change p∈H at hp
  change c∉H at hc
  have h1 := tree_metric_hull_connected ht (sn.image t)
  have h2 := single_boundary_connected_complement G ht.connected H cut
  have eq : H=side G c p := by
    ext x
    constructor
    · intro hx
      by_contra xm
      have hh := (mem_side ..).mp (show x∈side G p c from side_compl G ht e.symm ▸ mem_compl.mpr xm)
      exact hc (tree_connected_interval ht h1 hx hp (by rw [dist_eq_one_iff_adj.mpr e.symm]; omega))
    · intro hx
      by_contra xm
      have hh := (mem_side ..).mp hx
      exact (tree_connected_interval ht h2 xm hc (by rw [dist_eq_one_iff_adj.mpr e]; omega)) hp
  refine ⟨c,p,e.symm,?_⟩
  ext i
  simp only [labels,mem_filter,mem_univ,true_and,←eq]
  change i∈S ↔ t i∈tree_metric_hull G (S.image t)
  rw [tree_metric_hull_terminal_iff ht _ ((henum _).mpr ⟨i,rfl⟩)]
  simp

theorem contained_branch {v} (G : SimpleGraph (Fin v)) (ht : G.IsTree) {b a c : Fin v}
    (e : G.Adj b a) (outside : c∉side G b a) : ∃ u,G.Adj c u ∧ side G b a ⊆ side G c u := by
  have ne : a≠c := fun h => outside (h ▸ top_mem G e)
  obtain ⟨u,eu,du⟩ := lower_neighbor ht a ne
  have au : a∈side G c u := (mem_side ..).mpr du.symm
  have cc : c∈side G a b := side_compl G ht e ▸ mem_compl.mpr outside
  have cd := (mem_side ..).mp cc
  refine ⟨u,eu,fun z hz => downstream G ht eu au ?_⟩
  have zc := distance_across G ht e hz cc
  rw [G.dist_comm (u := c) (v := a),G.dist_comm (u := c) (v := b)] at cd
  omega

noncomputable def maxSides {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (c : Fin v) (K : ℕ) := ((G.neighborFinset c).filter (fun p =>
      (labels t (side G c p)).card=K)).image (fun p => labels t (side G c p))

theorem mem_max {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (c : Fin v) (K : ℕ) (S : Finset (Fin q)) : S∈maxSides G t c K ↔
      ∃ p,G.Adj c p ∧ (labels t (side G c p)).card=K ∧ labels t (side G c p)=S := by
  simp only [maxSides,mem_image,mem_filter,mem_neighborFinset]
  aesop

def cutTag (d k n : ℕ) := 1+2*n=k+(n-k)*d+2

theorem tag_iff {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (d : ℕ) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (S : Finset (Fin q)) (sn : S.Nonempty) :
    cutTag d S.card (tree_metric_hull G (S.image t)).card ↔ outward G (tree_metric_hull G (S.image t))=1 := by
  have h := regular_tree_terminal_hull_boundary G ht d reg (S.image t) (sn.image _) (by
    rintro _ hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (henum _).mpr ⟨i,rfl⟩)
  dsimp only at h
  rw [card_image_of_injective _ t.injective] at h
  unfold cutTag
  omega

private theorem labels_mono {v q} (t : Fin q ↪ Fin v) {A B : Finset (Fin v)} (h : A⊆B) :
    labels t A ⊆ labels t B := fun _ hi => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hi).2⟩

theorem maximal_cut {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (c : Fin v) (K : ℕ) (small : 2*K<q)
    (max_ : ∀ p,G.Adj c p → (labels t (side G c p)).card≤K) {b a : Fin v} (e : G.Adj b a)
    (hk : (labels t (side G b a)).card=K) : labels t (side G b a) ∈ maxSides G t c K := by
  have avoid : c∉side G b a := by
    intro hit
    have outside : c∉side G a b := by rw [←side_compl G ht e]; exact notMem_compl.mpr hit
    obtain ⟨u,eu,sub⟩ := contained_branch G ht e.symm outside
    have bound := (card_le_card (labels_mono t sub)).trans (max_ u eu)
    rw [←labels_compl G ht t e,card_compl,Fintype.card_fin,hk] at bound
    omega
  obtain ⟨u,eu,sub⟩ := contained_branch G ht e avoid
  have eq := eq_of_subset_of_card_le (labels_mono t sub) ((max_ u eu).trans hk.ge)
  exact (mem_max ..).mpr ⟨u,eu,eq ▸ hk,eq.symm⟩

end TerminalHubGeometry

namespace TerminalHubGeometry

theorem family_at {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (d : ℕ) (d3 : 3≤d) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (K : ℕ) (small : 2*K<q)
    (max_ : ∀ p,G.Adj c p → (labels t (side G c p)).card≤K)
    (attained : ∃ p,G.Adj c p ∧ (labels t (side G c p)).card=K) :
    Nonempty (CommonCut.Family G t c) := by
  classical
  have red (x) : G.degree x=1 ∨ 3≤G.degree x := by rcases reg x with h|h; exact Or.inl h; exact Or.inr (h ▸ d3)
  let F := maxSides G t c K
  letI : Nonempty (Fin v) := ⟨c⟩
  let p (S : Finset (Fin q)) := Classical.epsilon (fun a => G.Adj c a ∧ (labels t (side G c a)).card=K ∧ labels t (side G c a)=S)
  have ep (S : Finset (Fin q)) (h : S∈F) : G.Adj c (p S) ∧ (labels t (side G c (p S))).card=K ∧ labels t (side G c (p S))=S :=
    Classical.epsilon_spec ((mem_max ..).mp h)
  have cp (S : Finset (Fin q)) (h : S∈F) : labels t (side G (p S) c)=Sᶜ :=
    (labels_compl G ht t (ep S h).1).symm.trans (congrArg (fun T : Finset (Fin q) => Tᶜ) (ep S h).2.2)
  have sizeK : K≤q := by obtain ⟨a,_,ha⟩ := attained; simpa [ha] using card_le_univ (labels t (side G c a))
  have allowed (S : Finset (Fin q)) (sn : S.Nonempty) (hs : cutTag d S.card (tree_metric_hull G (S.image t)).card) :=
    hull_cut G ht t henum S sn ((tag_iff G ht d reg t henum S sn).mp hs)
  have tag_side {b a : Fin v} (e : G.Adj b a) : cutTag d (labels t (side G b a)).card
      (tree_metric_hull G ((labels t (side G b a)).image t)).card := by
    apply (tag_iff G ht d reg t henum _ (side_nonempty G ht t henum e)).mpr
    rw [hull_side G ht red t henum e]
    exact side_out G ht red t henum e
  refine ⟨⟨F,?_,p,?_,?_,?_,?_,?_,?_,(fun k n => k=K ∧ cutTag d k n),
    (fun k n => k=q-K ∧ cutTag d k n),?_,?_⟩⟩
  · obtain ⟨a,e,k⟩ := attained
    exact ⟨_,(mem_max ..).mpr ⟨a,e,k,rfl⟩⟩
  · intro S h
    exact ⟨(ep S h).2.2 ▸ side_nonempty G ht t henum (ep S h).1,cp S h ▸ side_nonempty G ht t henum (ep S h).1.symm⟩
  · exact fun S h => (ep S h).1.symm
  · intro S h
    have a := ep S h
    have h1 := hull_side G ht red t henum a.1
    rw [a.2.2] at h1
    rw [h1]
    exact top_mem G a.1
  · intro S h
    have a := ep S h
    have h1 := hull_side G ht red t henum a.1.symm
    rw [cp S h] at h1
    rw [h1]
    exact top_mem G a.1.symm
  · intro S h
    have a := ep S h
    have h1 := hull_side G ht red t henum a.1
    rw [a.2.2] at h1
    have h2 := hull_side G ht red t henum a.1.symm
    rw [cp S h] at h2
    rw [h1,h2,←side_compl G ht a.1]
    exact disjoint_compl_right
  · intro S h i hi j hj
    have a := ep S h
    rw [←a.2.2] at hi
    rw [←cp S h] at hj
    exact distance_across G ht a.1 (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro S sn
    constructor
    · rintro ⟨k,tag⟩
      obtain ⟨b,a,e,s⟩ := allowed S sn tag
      rw [s] at k ⊢
      exact maximal_cut G ht t c K small max_ e k
    · intro h
      obtain ⟨a,e,k,rfl⟩ := (mem_max ..).mp h
      exact ⟨k,tag_side e⟩
  · intro S sn
    constructor
    · rintro ⟨k,tag⟩
      obtain ⟨b,a,e,s⟩ := allowed S sn tag
      rw [s,labels_compl G ht t e]
      apply maximal_cut G ht t c K small max_ e.symm
      rw [←labels_compl G ht t e,←s,card_compl,Fintype.card_fin,k]
      omega
    · intro h
      obtain ⟨a,e,k,sc⟩ := (mem_max ..).mp h
      have s : labels t (side G a c)=S := by rw [←labels_compl G ht t e,sc,compl_compl]
      rw [←s]
      refine ⟨?_,tag_side e.symm⟩
      rw [←labels_compl G ht t e,card_compl,Fintype.card_fin,k]

end TerminalHubGeometry

open TerminalHubGeometry in
theorem regular_strict_centroid_family {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (d : ℕ) (d3 : 3≤d) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (K : ℕ) (small : 2*K<q)
    (max_ : ∀ p,G.Adj c p → (labels t (side G c p)).card≤K)
    (attained : ∃ p,G.Adj c p ∧ (labels t (side G c p)).card=K) :
    Nonempty (CommonCut.Family G t c) := by exact family_at G ht d d3 reg t henum c K small max_ attained


open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry CommonCut SaturatedCutMetric RecoverableCut

namespace CoreTerminalCentroid

private theorem median {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) :
    ∃ c,∀ p,G.Adj c p → 2*(labels t (side G c p)).card≤q := by
  classical
  let f (c : Fin v) := ∑ i : Fin q,G.dist (t i) c
  haveI := ht.connected.nonempty
  obtain ⟨c,_,min_⟩ := (univ : Finset (Fin v)).exists_min_image f univ_nonempty
  refine ⟨c,fun p e => ?_⟩
  have one (i : Fin q) : G.dist (t i) c + 1=G.dist (t i) p+(if t i∈side G c p then 2 else 0) := by
    have h := ht.dist_eq_dist_add_one_of_adj (t i) e
    by_cases a : t i∈side G c p
    · rw [if_pos a]; have aa := (mem_side ..).mp a; omega
    · rw [if_neg a]; have aa := mt (mem_side G c p (t i)).mpr a; omega
  have sum := sum_congr (s₁ := univ) rfl (fun i _ => one i)
  have count : (∑ i : Fin q,if t i∈side G c p then 2 else 0)=(labels t (side G c p)).card*2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp only [sum_add_distrib,count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  change (∑ i : Fin q,G.dist (t i) c)+q=(∑ i : Fin q,G.dist (t i) p)+(labels t (side G c p)).card*2 at sum
  have best := min_ p (mem_univ _)
  change (∑ i : Fin q,G.dist (t i) c)≤∑ i : Fin q,G.dist (t i) p at best
  omega

theorem dichotomy {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (d : ℕ) (d3 : 3≤d) (reg : ∀ x,G.degree x=1 ∨ G.degree x=d) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) :
    (∃ c p,G.Adj c p ∧ (labels t (side G c p)).card=(labels t (side G p c)).card) ∨
    (∃ c,G.degree c=d ∧ Nonempty (CommonCut.Family G t c)) := by
  classical
  obtain ⟨c,hc⟩ := median G ht t
  let N := G.neighborFinset c
  have Npos : N.Nonempty := card_pos.mp (by
    change 0<(G.neighborFinset c).card
    rw [card_neighborFinset_eq_degree]
    rcases reg c with h|h <;> omega)
  obtain ⟨p,hp,max_⟩ := N.exists_max_image (fun u => (labels t (side G c u)).card) Npos
  have e := (G.mem_neighborFinset c p).mp hp
  let K := (labels t (side G c p)).card
  have total := card_add_card_compl (labels t (side G c p))
  rw [labels_compl G ht t e,Fintype.card_fin] at total
  change K+_=q at total
  have bound : 2*K≤q := hc p e
  by_cases eq : 2*K=q
  · exact Or.inl ⟨c,p,e,by change K=_; omega⟩
  · have small : 2*K<q := by omega
    have pos : 0<K := card_pos.mpr (side_nonempty G ht t henum e)
    obtain leaf|internal := reg c
    · have kc := card_erase_of_mem ((G.mem_neighborFinset c p).mpr e)
      rw [card_neighborFinset_eq_degree,leaf] at kc
      have empty : (G.neighborFinset c).erase p=∅ := card_eq_zero.mp (by omega)
      have short : side G p c={c} := by simpa only [empty,biUnion_empty,insert_empty_eq] using children_partition G ht e.symm
      have rest : (labels t (side G p c)).card≤1 := by
        rw [←card_image_of_injective _ t.injective,image_labels G t henum _,short]
        exact (card_le_card (filter_subset ..)).trans_eq (card_singleton _)
      omega
    · exact Or.inr ⟨c,internal,regular_strict_centroid_family G ht d d3 reg t henum c K small
        (fun u eu => max_ u ((G.mem_neighborFinset c u).mpr eu)) ⟨p,e,rfl⟩⟩

end CoreTerminalCentroid

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry CommonCut SaturatedCutMetric RecoverableCut CoreTerminalCentroid in
theorem fixed_core_trivalent_reconstruction {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (reg : ∀ x,G.degree x=1 ∨ G.degree x=3)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  rcases dichotomy G ht 3 (by decide) reg t henum with h|h
  · obtain ⟨c,p,e,bal⟩ := h
    exact fixed_core_balanced_trivalent_reconstruction hv G ht reg t henum p c e.symm bal a b ha hb hlaw
  · obtain ⟨c,dc,⟨family⟩⟩ := h
    obtain ⟨root,poly⟩ := fixed_core_common_hub_rooted_polynomial hv G ht t henum a b ha hb hlaw 1 c family
    exact trivalent_core_rooted_polynomial_complete G ht reg t henum c dc a b root poly
