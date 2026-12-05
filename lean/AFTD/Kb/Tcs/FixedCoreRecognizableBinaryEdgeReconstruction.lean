import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedBinaryBranchSpanPolynomialComplete
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Support

/-!
# fixed_core_recognizable_binary_edge_reconstruction

Topic: graphs   Node: 24e18ab3f40b

Provenance: helper lemma. Terminal mass flags of the original fixed-core law, arXiv:2612.02091v1 Corollary 4.6, in the reconstruction question of Conjecture 4.4.

Given a fixed tree represented by two disjoint proper labelled full binary halves joined at their roots, suppose the two sets of tips at this edge are jointly recognizable by a terminal-count and hull-size predicate and satisfy the edge-cut geometry. Any two terminal-covering placements with the same original leaf-record counts then agree up to one graph automorphism and a relabelling of the attached leaves. The attachment counts at interior sites and tips may be arbitrary.
-/

open Finset SimpleGraph Polynomial RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut WeightedBinaryBranch

namespace IndexedBranch

inductive Tree (I : Type*) where
  | leaf (vertex : I)
  | node (vertex : I) (left right : Tree I)
deriving Repr, DecidableEq

def Tree.top {I} : Tree I → I
  | .leaf x | .node x _ _ => x

def Tree.sites {I} [DecidableEq I] : Tree I → Finset I
  | .leaf x => {x}
  | .node x l r => insert x (l.sites∪r.sites)

def Tree.tips {I} [DecidableEq I] : Tree I → Finset I
  | .leaf x => {x}
  | .node _ l r => l.tips∪r.tips

def Tree.proper {I} [DecidableEq I] : Tree I → Prop
  | .leaf _ => True
  | .node x l r => x∉l.sites ∧ x∉r.sites ∧ Disjoint l.sites r.sites ∧ l.proper ∧ r.proper

def Tree.cover {I} [DecidableEq I] : Tree I → Finset I → Finset I
  | .leaf x,S => if x∈S then {x} else ∅
  | .node x l r,S => if Disjoint (l.tips∪r.tips) S then ∅ else insert x (l.cover S∪r.cover S)

def Tree.paint {I} (c : I → ℕ) : Tree I → Branch
  | .leaf x => .tip (c x)
  | .node x l r => .fork (c x) (l.paint c) (r.paint c)

theorem tip_sites {I} [DecidableEq I] (a : Tree I) : a.tips⊆a.sites := by
  induction a with
  | leaf x => exact Subset.rfl
  | node x l r hl hr => exact (union_subset_union hl hr).trans (subset_insert ..)

theorem cover_sites {I} [DecidableEq I] (a : Tree I) (S : Finset I) : a.cover S⊆a.sites := by
  induction a with
  | leaf x => simp only [Tree.cover,Tree.sites]; split <;> simp
  | node x l r hl hr => simp only [Tree.cover,Tree.sites]; split <;> simp_all [insert_subset_insert,union_subset_union]

theorem cover_ext {I} [DecidableEq I] (a : Tree I) {S T : Finset I}
    (h : ∀ x∈a.tips, x∈S ↔ x∈T) : a.cover S=a.cover T := by
  induction a with
  | leaf x =>
    simp only [Tree.cover,h x (mem_singleton_self x)]
  | node x l r hl hr =>
    have he : Disjoint (l.tips∪r.tips) S ↔ Disjoint (l.tips∪r.tips) T := by
      simp only [Finset.disjoint_left]
      exact ⟨fun q i hi ht => q hi ((h i hi).mpr ht),fun q i hi hs => q hi ((h i hi).mp hs)⟩
    simp only [Tree.cover,he,hl (fun i hi => h i (mem_union_left _ hi)),hr (fun i hi => h i (mem_union_right _ hi))]

theorem cover_empty {I} [DecidableEq I] (a : Tree I) : a.cover ∅=∅ := by
  cases a <;> simp [Tree.cover]

noncomputable def cost {I} (c : I → ℕ) (S : Finset I) := ∑ x ∈ S,(c x+1)
noncomputable def val {I} [DecidableEq I] (c : I → ℕ) (a : Tree I) (S : Finset I) :=
    cost c (a.cover S)

theorem node_val {I} [DecidableEq I] (c : I → ℕ) (x : I) (l r : Tree I)
    (hp : (Tree.node x l r).proper) {U W : Finset I} (hu : U⊆l.tips) (hw : W⊆r.tips)
    (hne : (U∪W).Nonempty) :
    val c (.node x l r) (U∪W)=(c x+1)+val c l U+val c r W := by
  classical
  obtain ⟨hx,hy,hd,_,_⟩ := hp
  have td := hd.mono (tip_sites l) (tip_sites r)
  have cl : l.cover (U∪W)=l.cover U := by
    apply cover_ext
    intro z hz
    rw [mem_union]
    exact or_iff_left (fun h => Finset.disjoint_left.mp td hz (hw h))
  have cr : r.cover (U∪W)=r.cover W := by
    apply cover_ext
    intro z hz
    rw [mem_union]
    exact or_iff_right (fun h => Finset.disjoint_left.mp td (hu h) hz)
  have hn : ¬ Disjoint (l.tips∪r.tips) (U∪W) := by
    obtain ⟨z,hz⟩ := hne
    exact fun h => Finset.disjoint_left.mp h (union_subset_union hu hw hz) hz
  have hnot : x∉l.cover U ∪ r.cover W := by
    rw [mem_union]; exact fun hh => hh.elim (fun h => hx (cover_sites l U h)) (fun h => hy (cover_sites r W h))
  simp only [val,Tree.cover,if_neg hn,cl,cr,cost,sum_insert hnot,
    sum_union (hd.mono (cover_sites l U) (cover_sites r W)),add_assoc]

noncomputable def selectionPoly {v : ℕ} (c : Fin v → ℕ) (t : Tree (Fin v)) : Code :=
  ∑ S ∈ subs t.tips,term S.card (val c t S)

theorem selection_eq {v : ℕ} (c : Fin v → ℕ) (t : Tree (Fin v)) (hp : t.proper) :
    selectionPoly c t=(t.paint c).code-1 := by
  classical
  induction t with
  | leaf x =>
    have ss : subs ({x} : Finset _)={{x}} := by
      ext S; simp only [mem_subs,mem_singleton]
      exact ⟨fun e => (eq_singleton_iff_nonempty_unique_mem.mpr ⟨e.1,fun _ h => mem_singleton.mp (e.2 h)⟩),fun e => by subst S; exact ⟨singleton_nonempty _,Subset.rfl⟩⟩
    simp [selectionPoly,Tree.tips,ss,val,cost,Tree.cover,Tree.paint,Branch.code,stem,term]
    ring
  | node x l r hl hr =>
    have hpL := hp.2.2.2.1
    have hpR := hp.2.2.2.2
    let z : Code := Polynomial.C ((Polynomial.X : ℚ[X])^(c x+1))
    let f (S : Finset (Fin v)) := term S.card (val c (.node x l r) S)
    let g (S : Finset (Fin v)) := term S.card (val c l S)
    let h (S : Finset (Fin v)) := term S.card (val c r S)
    have td := hp.2.2.1.mono (tip_sites l) (tip_sites r)
    have general {U W : Finset (Fin v)} (u : U⊆l.tips) (w : W⊆r.tips) (ne : (U∪W).Nonempty) :
        f (U∪W)=z*g U*h W := by
      simp only [f,g,h,z,node_val c x l r hp u w ne,card_union_of_disjoint (td.mono u w),
        term,pow_add,Polynomial.C_mul]
      ring
    have fl (S) (hs : S∈subs l.tips) : f S=z*g S := by
      have hh := general (mem_subs.mp hs).2 (empty_subset _) (by simpa using (mem_subs.mp hs).1)
      simpa [h,val,cover_empty,cost,term] using hh
    have fr (S) (hs : S∈subs r.tips) : f S=z*h S := by
      have hh := general (empty_subset _) (mem_subs.mp hs).2 (by simpa using (mem_subs.mp hs).1)
      simpa [g,val,cover_empty,cost,term] using hh
    have cross := RecoverableCut.cross_sum l.tips r.tips td f (fun S => z*g S) h
      (fun U hu W hw => general (mem_subs.mp hu).2 (mem_subs.mp hw).2 ((mem_subs.mp hu).1.mono subset_union_left))
    rw [sum_congr rfl fl,sum_congr rfl fr,←mul_sum,←mul_sum] at cross
    change selectionPoly c (.node x l r) =
      z*selectionPoly c l+z*selectionPoly c r+(z*selectionPoly c l)*selectionPoly c r at cross
    rw [cross,hl hpL,hr hpR]
    simp only [z,Tree.paint,Branch.code,stem]
    ring

end IndexedBranch

open IndexedBranch in
theorem labelled_binary_branch_subset_polynomial {v : ℕ} (c : Fin v → ℕ) (t : IndexedBranch.Tree (Fin v))
    (hp : t.proper) : selectionPoly c t=(t.paint c).code-1 := by
  exact selection_eq c t hp



open Finset SimpleGraph IndexedBranch WeightedBinaryBranch

namespace IndexedBranch

inductive Match {I J : Type*} (f : I → J) : Tree I → Tree J → Prop
  | leaf {x y} : f x=y → Match f (.leaf x) (.leaf y)
  | node {x y l r s t} : f x=y → Match f l s → Match f r t → Match f (.node x l r) (.node y s t)
  | swap {x y l r s t} : f x=y → Match f l t → Match f r s → Match f (.node x l r) (.node y s t)

theorem top_site {I} [DecidableEq I] (a : Tree I) : a.top ∈ a.sites := by
  cases a <;> simp [Tree.top,Tree.sites]

theorem Match.top_eq {I J} {f : I → J} {a : Tree I} {b : Tree J} (h : Match f a b) :
    f a.top=b.top := by cases h <;> assumption

theorem Match.site_image {I J} [DecidableEq I] [DecidableEq J] {f : I → J} {a : Tree I} {b : Tree J}
    (h : Match f a b) : a.sites.image f=b.sites := by
  induction h with
  | leaf h => simp [Tree.sites,h]
  | node he _ _ hl hr => simp [Tree.sites,image_union,he,hl,hr]
  | swap he _ _ hl hr => simp [Tree.sites,image_union,he,hl,hr,union_comm]

theorem Match.congr_on {I J} [DecidableEq I] {f g : I → J} {a : Tree I} {b : Tree J}
    (h : Match f a b) (hg : ∀ x∈a.sites,g x=f x) : Match g a b := by
  induction h with
  | leaf he => exact .leaf ((hg _ (mem_singleton_self _)).trans he)
  | node he _ _ il ir =>
    exact .node ((hg _ (mem_insert_self ..)).trans he)
      (il fun x hx => hg x (mem_insert_of_mem (mem_union_left _ hx)))
      (ir fun x hx => hg x (mem_insert_of_mem (mem_union_right _ hx)))
  | swap he _ _ il ir =>
    exact .swap ((hg _ (mem_insert_self ..)).trans he)
      (il fun x hx => hg x (mem_insert_of_mem (mem_union_left _ hx)))
      (ir fun x hx => hg x (mem_insert_of_mem (mem_union_right _ hx)))

def bond {I} [DecidableEq I] (x y : I) : Finset (I × I) := {(x,y),(y,x)}

def Tree.links {I} [DecidableEq I] : Tree I → Finset (I × I)
  | .leaf _ => ∅
  | .node x l r => bond x l.top ∪ bond x r.top ∪ l.links ∪ r.links

def bridges {I} [DecidableEq I] (l r : Tree I) := bond l.top r.top ∪ l.links ∪ r.links

theorem bond_comm {I} [DecidableEq I] (x y : I) : bond x y=bond y x := by
  exact pair_comm (x,y) (y,x)

theorem image_bond {I J} [DecidableEq I] [DecidableEq J] (f : I → J) (x y : I) :
    (bond x y).image (Prod.map f f)=bond (f x) (f y) := by simp [bond]

theorem Match.links_image {I J} [DecidableEq I] [DecidableEq J] {f : I → J} {a : Tree I} {b : Tree J}
    (h : Match f a b) : a.links.image (Prod.map f f)=b.links := by
  induction h with
  | leaf he => simp [Tree.links]
  | node he a b hl hr => simp [Tree.links,image_union,he,a.top_eq,b.top_eq,hl,hr,image_bond]
  | swap he a b hl hr => simp [Tree.links,image_union,he,a.top_eq,b.top_eq,hl,hr,image_bond,union_assoc,union_left_comm,union_comm]

private theorem tip_cases {x y : ℕ} (h : Branch.Same (.tip x) (.tip y)) : x=y := by cases h; rfl
private theorem fork_cases {n m : ℕ} {a b s t : Branch} (h : Branch.Same (.fork n a b) (.fork m s t)) :
    n=m ∧ ((a.Same s ∧ b.Same t) ∨ (a.Same t ∧ b.Same s)) := by
  cases h <;> tauto

private theorem join_maps {I J} [DecidableEq I] (c : I → ℕ) (d : J → ℕ)
    (x : I) (y : J) (a b : Tree I) (s t : Tree J) (hp : (Tree.node x a b).proper) (hc : c x=d y)
    (f g : I → J) (hf : Match f a s) (hg : Match g b t)
    (cf : ∀ i∈a.sites,c i=d (f i)) (cg : ∀ i∈b.sites,c i=d (g i)) :
    ∃ F : I → J, F x=y ∧ Match F a s ∧ Match F b t ∧ ∀ i∈(Tree.node x a b).sites,c i=d (F i) := by
  classical
  let F (i : I) := if i=x then y else if i∈a.sites then f i else g i
  have fa (i) (hi : i∈a.sites) : F i=f i := by
    have n : i≠x := fun he => hp.1 (he ▸ hi)
    simp [F,n,hi]
  have fb (i) (hi : i∈b.sites) : F i=g i := by
    have n : i≠x := fun he => hp.2.1 (he ▸ hi)
    have hn : i∉a.sites := fun h => Finset.disjoint_left.mp hp.2.2.1 h hi
    simp [F,n,hn]
  refine ⟨F,by simp [F],hf.congr_on fa,hg.congr_on fb,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simpa [F] using hc
  · rcases mem_union.mp hi with hi|hi
    · rw [fa i hi]; exact cf i hi
    · rw [fb i hi]; exact cg i hi

theorem paint_map {I J} [DecidableEq I] (c : I → ℕ) (d : J → ℕ) (a : Tree I) (target : Tree J)
    (hp : a.proper) (h : (a.paint c).Same (target.paint d)) :
    ∃ f : I → J, Match f a target ∧ ∀ i∈a.sites,c i=d (f i) := by
  classical
  induction a generalizing target with
  | leaf x =>
    cases target with
    | leaf y =>
      have hc := tip_cases h
      exact ⟨fun _ => y,.leaf rfl,fun i hi => (mem_singleton.mp hi) ▸ hc⟩
    | node y s t => cases h
  | node x a b ia ib =>
    cases target with
    | leaf y => cases h
    | node y s t =>
      obtain ⟨hc,pr|pr⟩ := fork_cases h
      · obtain ⟨f,hf,cf⟩ := ia s hp.2.2.2.1 pr.1
        obtain ⟨g,hg,cg⟩ := ib t hp.2.2.2.2 pr.2
        obtain ⟨F,xF,aF,bF,e⟩ := join_maps c d x y a b s t hp hc f g hf hg cf cg
        exact ⟨F,.node xF aF bF,e⟩
      · obtain ⟨f,hf,cf⟩ := ia t hp.2.2.2.1 pr.1
        obtain ⟨g,hg,cg⟩ := ib s hp.2.2.2.2 pr.2
        obtain ⟨F,xF,aF,bF,e⟩ := join_maps c d x y a b t s hp hc f g hf hg cf cg
        exact ⟨F,.swap xF aF bF,e⟩

end IndexedBranch

open IndexedBranch in
theorem labelled_binary_cut_graph_relabel {v : ℕ} (G : SimpleGraph (Fin v)) (c d : Fin v → ℕ)
    (A B X Y : IndexedBranch.Tree (Fin v)) (pa : A.proper) (pb : B.proper)
    (dis : Disjoint A.sites B.sites) (cover : A.sites∪B.sites=univ) (target : X.sites∪Y.sites=univ)
    (sourceEdges : ∀ i j,G.Adj i j ↔ (i,j)∈bridges A B)
    (targetEdges : ∀ i j,G.Adj i j ↔ (i,j)∈bridges X Y)
    (l : (A.paint c).Same (X.paint d)) (r : (B.paint c).Same (Y.paint d)) :
    ∃ e : G ≃g G,∀ x,c x=d (e x) := by
  classical
  obtain ⟨f,hf,cf⟩ := paint_map c d A X pa l
  obtain ⟨g,hg,cg⟩ := paint_map c d B Y pb r
  let F (i : Fin v) := if i∈A.sites then f i else g i
  have fa (i) (hi : i∈A.sites) : F i=f i := if_pos hi
  have fb (i) (hi : i∈B.sites) : F i=g i := if_neg (fun h => Finset.disjoint_left.mp dis h hi)
  have ax := hf.congr_on fa
  have by_ := hg.congr_on fb
  have sur : Function.Surjective F := by
    intro y
    have hy : y∈X.sites∪Y.sites := by rw [target]; exact mem_univ _
    rw [←ax.site_image,←by_.site_image,←image_union,mem_image] at hy
    obtain ⟨x,_,hx⟩ := hy; exact ⟨x,hx⟩
  let e := Equiv.ofBijective F ((Finite.surjective_iff_bijective).mp sur)
  have img : (bridges A B).image (Prod.map F F)=bridges X Y := by
    simp [bridges,image_union,image_bond,ax.top_eq,by_.top_eq,ax.links_image,by_.links_image]
  let iso : G ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro i j
      change G.Adj (F i) (F j) ↔ G.Adj i j
      rw [targetEdges (F i) (F j),sourceEdges i j,←img]
      constructor
      · rintro hh
        obtain ⟨⟨u,v⟩,hm,he⟩ := mem_image.mp hh
        have h1 : u=i := e.injective (congrArg Prod.fst he)
        have h2 : v=j := e.injective (congrArg Prod.snd he)
        simpa only [h1,h2] using hm
      · exact fun h => mem_image_of_mem (Prod.map F F) h }
  refine ⟨iso,fun x => ?_⟩
  change c x=d (F x)
  have h : x∈A.sites∪B.sites := by rw [cover]; exact mem_univ _
  rcases mem_union.mp h with h|h
  · rw [fa x h]; exact cf x h
  · rw [fb x h]; exact cg x h



open Finset SimpleGraph IndexedBranch WeightedBinaryBranch RecoverableCut SaturatedCutMetric SaturatedSide

namespace IndexedBranch

theorem cover_miss {I} [DecidableEq I] (a : Tree I) {S : Finset I} (h : Disjoint a.tips S) :
    a.cover S=∅ := by
  cases a with
  | leaf x =>
    have hn : x∉S := fun hx => Finset.disjoint_left.mp h (mem_singleton_self x) hx
    simp [Tree.cover,hn]
  | node x l r => exact if_pos h

theorem cover_union {I} [DecidableEq I] (a : Tree I) (S T : Finset I) :
    a.cover (S∪T)=a.cover S∪a.cover T := by
  classical
  induction a with
  | leaf x =>
    by_cases hs : x∈S <;> by_cases ht : x∈T <;> simp [Tree.cover,hs,ht]
  | node x l r il ir =>
    by_cases hs : Disjoint (l.tips∪r.tips) S <;> by_cases ht : Disjoint (l.tips∪r.tips) T
    · simp [Tree.cover,disjoint_union_right,hs,ht]
    · have ml := cover_miss l (hs.mono_left subset_union_left)
      have mr := cover_miss r (hs.mono_left subset_union_right)
      simp [Tree.cover,disjoint_union_right,hs,ht,il,ir,ml,mr]
    · have ml := cover_miss l (ht.mono_left subset_union_left)
      have mr := cover_miss r (ht.mono_left subset_union_right)
      simp [Tree.cover,disjoint_union_right,hs,ht,il,ir,ml,mr]
    · simp only [Tree.cover,disjoint_union_right,hs,ht,false_and,if_false,il,ir]
      ext i
      simp only [mem_insert,mem_union]; tauto

theorem cover_singletons {I} [DecidableEq I] (a : Tree I) (S : Finset I) :
    a.cover S=S.biUnion (fun z => a.cover {z}) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cover_empty]
  | insert z S hz ih =>
    rw [←singleton_union,cover_union,ih]
    simp

theorem cover_path {V} [DecidableEq V] (G : SimpleGraph V) (a : Tree V) (hp : a.proper)
    (edge : ∀ x y,(x,y)∈a.links → G.Adj x y) (z : V) (hz : z∈a.tips) :
    ∃ w : G.Walk a.top z,w.IsPath ∧ w.support.toFinset=a.cover {z} := by
  classical
  induction a with
  | leaf x =>
    have e := mem_singleton.mp hz
    subst z
    exact ⟨.nil,.nil,by simp [Tree.cover,Tree.top,SimpleGraph.Walk.support]⟩
  | node x l r il ir =>
    have td := hp.2.2.1.mono (tip_sites l) (tip_sites r)
    have hn : ¬ Disjoint (l.tips∪r.tips) {z} := fun h => Finset.disjoint_left.mp h hz (mem_singleton_self z)
    have eL : G.Adj x l.top := edge _ _ (by simp [Tree.links,bond])
    have eR : G.Adj x r.top := edge _ _ (by simp [Tree.links,bond])
    have lc (u v) (h : (u,v)∈l.links) := edge u v (by simp [Tree.links,h])
    have rc (u v) (h : (u,v)∈r.links) := edge u v (by simp [Tree.links,h])
    rcases mem_union.mp hz with h|h
    · obtain ⟨p,pp,hp'⟩ := il hp.2.2.2.1 lc h
      have absent : Disjoint r.tips {z} := by
        apply Finset.disjoint_left.mpr
        intro i hi hiz
        exact Finset.disjoint_left.mp td h ((mem_singleton.mp hiz) ▸ hi)
      have before : x∉p.support := by
        intro hx
        exact hp.1 (cover_sites l _ (hp' ▸ List.mem_toFinset.mpr hx))
      exact ⟨p.cons eL,pp.cons before,by simp [SimpleGraph.Walk.support,Tree.cover,Tree.top,hn,cover_miss r absent,hp']; exact congrArg (insert x) hp'⟩
    · obtain ⟨p,pp,hp'⟩ := ir hp.2.2.2.2 rc h
      have absent : Disjoint l.tips {z} := by
        apply Finset.disjoint_left.mpr
        intro i hi hiz
        exact Finset.disjoint_left.mp td ((mem_singleton.mp hiz) ▸ hi) h
      have before : x∉p.support := by
        intro hx
        exact hp.2.1 (cover_sites r _ (hp' ▸ List.mem_toFinset.mpr hx))
      exact ⟨p.cons eR,pp.cons before,by simp [SimpleGraph.Walk.support,Tree.cover,Tree.top,hn,cover_miss l absent,hp']; exact congrArg (insert x) hp'⟩

theorem geometric {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ht : G.IsTree)
    (a : Tree V) (hp : a.proper) (edge : ∀ x y,(x,y)∈a.links → G.Adj x y)
    (S : Finset V) (Sn : S.Nonempty) (hS : S⊆a.tips) :
    a.cover S=rootHull G a.top S := by
  classical
  rw [cover_singletons]
  let H := S.biUnion (fun z => a.cover {z})
  have paths (z : V) (hz : z∈S) := cover_path G a hp edge z (hS hz)
  have topH : a.top∈H := by
    obtain ⟨z,hz⟩ := Sn
    obtain ⟨w,_,hw⟩ := paths z hz
    exact mem_biUnion.mpr ⟨z,hz,hw ▸ List.mem_toFinset.mpr w.start_mem_support⟩
  have sub : S ⊆ H := by
    intro z hz
    obtain ⟨w,_,hw⟩ := paths z hz
    exact mem_biUnion.mpr ⟨z,hz,hw ▸ List.mem_toFinset.mpr w.end_mem_support⟩
  have conn : (G.induce (H : Set V)).Connected := by
    apply G.induce_connected_of_patches a.top topH
    intro u hu
    obtain ⟨z,hz,huz⟩ := mem_biUnion.mp hu
    obtain ⟨w,_,hw⟩ := paths z hz
    refine ⟨{i | i∈w.support},fun i hi => mem_biUnion.mpr ⟨z,hz,hw ▸ List.mem_toFinset.mpr hi⟩,
      w.start_mem_support,?_,w.connected_induce_support _ _⟩
    exact List.mem_toFinset.mp (hw.symm ▸ huz)
  apply Subset.antisymm _ (tree_metric_hull_le_connected ht conn (insert_subset topH sub))
  intro i hi
  obtain ⟨z,hz,hiz⟩ := mem_biUnion.mp hi
  obtain ⟨w,hp',hw⟩ := paths z hz
  exact tree_metric_hull_mem.mpr ⟨a.top,mem_insert_self ..,z,mem_insert_of_mem hz,
    (tree_metric_path_support ht hp').mp (List.mem_toFinset.mp (hw.symm ▸ hiz))⟩

noncomputable def multiplicity {v m : ℕ} (a : Fin m → Fin v) (x : Fin v) : ℕ :=
  (univ.filter (fun i => a i=x)).card

private theorem charged {v m : ℕ} (a : Fin m → Fin v) (H : Finset (Fin v)) :
    charge a 1 H=cost (multiplicity a) H := by
  classical
  simp only [charge,cost,one_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,multiplicity,
    sum_card_fiberwise_eq_card_filter]
  omega

theorem chart_code {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (L : Finset (Fin q)) (T : Tree (Fin v)) (hp : T.proper)
    (edge : ∀ x y,(x,y)∈T.links → G.Adj x y) (hl : L.image t=T.tips) (a : Fin m → Fin v) :
    poly G t a 1 T.top L=(T.paint (multiplicity a)).code-1 := by
  classical
  rw [←selection_eq _ _ hp]
  unfold poly selectionPoly
  apply sum_bij (fun U _ => U.image t)
  · intro U hU
    rw [←hl]
    exact mem_subs.mpr ⟨(mem_subs.mp hU).1.image _,image_subset_image (mem_subs.mp hU).2⟩
  · intro A _ B _ h
    simpa only [←map_eq_image,Finset.map_inj] using h
  · intro S hS
    have hs := mem_powerset.mpr (mem_subs.mp hS).2
    rw [←hl,powerset_image,mem_image] at hs
    obtain ⟨T,hT,rfl⟩ := hs
    have hn := (mem_subs.mp hS).1
    exact ⟨T,mem_subs.mpr ⟨by simpa using hn,mem_powerset.mp hT⟩,rfl⟩
  · intro U hU
    have hu := (mem_subs.mp hU).1.image t
    have hs : U.image t⊆T.tips := hl ▸ image_subset_image (mem_subs.mp hU).2
    rw [card_image_of_injective _ t.injective,val,geometric G ht T hp edge _ hu hs,charged]

end IndexedBranch

open Finset SimpleGraph RecognizedSeed SaturatedSide SaturatedCutMetric RecoverableCut WeightedBinaryBranch IndexedBranch in
theorem fixed_core_recognizable_binary_edge_reconstruction {v m q : ℕ} (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w)
    (A B : IndexedBranch.Tree (Fin v)) (ap : A.proper) (bp : B.proper) (ad : Disjoint A.sites B.sites)
    (ac : A.sites∪B.sites=univ) (graph : ∀ x y,G.Adj x y ↔ (x,y)∈bridges A B)
    (L R : Finset (Fin q)) (ln : L.Nonempty) (rn : R.Nonempty) (ld : Disjoint L R) (lu : L∪R=univ)
    (la : L.image t=A.tips) (rb : R.image t=B.tips)
    (hp : A.top∈tree_metric_hull G (L.image t)) (hh : B.top∈tree_metric_hull G (R.image t))
    (hd : Disjoint (tree_metric_hull G (L.image t)) (tree_metric_hull G (R.image t)))
    (sep : ∀ i∈L,∀ j∈R,G.dist (t i) (t j)=G.dist (t i) A.top+1+G.dist B.top (t j))
    (P : ℕ → ℕ → Prop) [DecidableRel P] (recog : ∀ S : Finset (Fin q),S.Nonempty →
      (P S.card (tree_metric_hull G (S.image t)).card ↔ S=L ∨ S=R)) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  have edge : G.Adj A.top B.top := (graph ..).mpr (by simp [bridges,bond])
  have ga (x y) (h : (x,y)∈A.links) := (graph x y).mpr (by simp [bridges,h])
  have gb (x y) (h : (x,y)∈B.links) := (graph x y).mpr (by simp [bridges,h])
  have h := fixed_core_recognizable_cut_rooted_polynomial_pair hv G ht t henum a b ha hb hlaw
    A.top B.top edge L R ln rn ld lu hp hh hd sep P recog 1
  rw [chart_code G ht t L A ap ga la a,chart_code G ht t R B bp gb rb a,
    chart_code G ht t L A ap ga la b,chart_code G ht t R B bp gb rb b] at h
  simp only [sub_left_inj] at h
  have core : ∃ e : G ≃g G,∀ x,multiplicity a x=multiplicity b (e x) := by
    rcases h with h|h
    · exact labelled_binary_cut_graph_relabel G _ _ A B A B ap bp ad ac ac graph graph
        (weighted_binary_branch_span_polynomial_complete _ _ h.1) (weighted_binary_branch_span_polynomial_complete _ _ h.2)
    · have swapG (x y) : G.Adj x y ↔ (x,y)∈bridges B A := by
        rw [graph]; simp only [bridges,bond_comm B.top A.top,mem_union]; tauto
      exact labelled_binary_cut_graph_relabel G _ _ A B B A ap bp ad ac (by rwa [union_comm]) graph swapG
        (weighted_binary_branch_span_polynomial_complete _ _ h.1) (weighted_binary_branch_span_polynomial_complete _ _ h.2)
  obtain ⟨e,he⟩ := core
  have hist (x : Fin v) : (univ.filter fun i => e (a i)=x).card=(univ.filter fun i => b i=x).card := by
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa only [e.injective.eq_iff,IndexedBranch.multiplicity] using he y
  obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun i => e (a i)) b hist
  exact ⟨e,f,hf⟩
