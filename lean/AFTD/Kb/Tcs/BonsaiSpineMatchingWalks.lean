import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSpineHighSpan
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiSpineScatteredWindow
import AFTD.Kb.Tcs.BonsaiLeafDepthWindow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookTwoSizes

/-!
# bonsai_spine_matching_walks

Topic: combinatorics   Node: ebb480e0e06e

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Step toward bonsai_spine_defect_recognition in the bounded path defect argument.

A walk removes a root of the current forest at each step and puts aside a side forest disjoint from and incomparable with the continuation. Its length is the number of steps. For every natural D some natural C works for all n,m and all rooted ancestor orders A,B on Fin n. Suppose some vertex of A has at least n−D ancestors counting itself, m+C≤n−D and hook moments agree at every positive k from m through n. Then in each of A and B there is a walk from the entire set of vertices of length n−D for which the size of the terminal forest plus the sum of the sizes of the side forests is at most D.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiFull
open Finset BonsaiLeaf BonsaiLong
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

variable {n D : ℕ} {A : Fin n → Fin n → Prop} {U W G : Finset (Fin n)}
    {l : List (Finset (Fin n))} {x y : Fin n}

lemma Walk.splitAt (w : Walk A U W l) (r : ℕ) :
    ∃ V, Walk A U V (l.take r) ∧ Walk A V W (l.drop r) := by
  induction w generalizing r with
  | nil W =>
    rw [List.take_nil,List.drop_nil]
    exact ⟨W,.nil W,.nil W⟩
  | @cons U V W G x l hx rt un a d t ih =>
    cases r with
    | zero => exact ⟨U,.nil U,.cons hx rt un a d t⟩
    | succ r =>
      obtain ⟨T,p,q⟩ := ih r
      rw [List.take_succ_cons,List.drop_succ_cons]
      exact ⟨T,.cons hx rt un a d p,q⟩

lemma ancestorCount (A : Fin n → Fin n → Prop) (x : Fin n) :
    {z | A z x}.ncard = (univ.filter fun z => A z x).card := by
  rw [←Set.ncard_coe_finset]
  congr 1
  ext
  simp

/-- A step in the descendant decomposition removes exactly one ancestor. -/
lemma stepDepth (ha : is_bonsai_ancestor_order A)
    (un : (bonsai_descendants A y).erase y = bonsai_descendants A x ∪ G)
    (ap : apart A (bonsai_descendants A x) G) :
    {z | A z y}.ncard + 1 = {z | A z x}.ncard := by
  have hx : x ∈ (bonsai_descendants A y).erase y := by
    rw [un]
    exact mem_union_left _ (ddroot ha x)
  obtain ⟨ne,xy⟩ := mem_erase.mp hx
  have yx := dtop A y x xy
  have e : (univ.filter fun z => A z x).erase x = univ.filter fun z => A z y := by
    ext z
    simp only [mem_erase,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨nz,h⟩
      rcases ha.2.2.2.2 z y x h yx with b|b
      · exact b
      by_cases eq : z = y
      · rw [eq]; exact ha.1 _
      have hz : z ∈ (bonsai_descendants A y).erase y :=
        mem_erase.mpr ⟨eq,(bonsai_descendants_mem _ _ _).mpr b⟩
      rw [un] at hz
      rcases mem_union.mp hz with m|m
      · exact (nz (ha.2.1 _ _ h (dtop A x z m))).elim
      · exact ((ap x (ddroot ha x) z m).2 h).elim
    · intro h
      refine ⟨?_,ha.2.2.1 z y x h yx⟩
      rintro rfl
      exact ne (ha.2.1 _ _ h yx)
  rw [ancestorCount,ancestorCount,←e]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _,ha.1 _⟩)

/-- Follow the ancestors up to, but excluding, the specified vertex. -/
lemma walkAbove (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    ∃ l, Walk A univ (bonsai_descendants A x) l ∧ l.length + 1 = {z | A z x}.ncard := by
  generalize hd : {z | A z x}.ncard = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases root : bonsai_descendants A x = univ
    · have e : {z | A z x} = ({x} : Set (Fin n)) := by
        ext z
        change A z x ↔ z = x
        refine ⟨fun h => ha.2.1 _ _ h (dtop A x z ?_),?_⟩
        · rw [root]; exact mem_univ _
        · rintro rfl; exact ha.1 _
      rw [e,Set.ncard_singleton] at hd
      rw [root]
      exact ⟨[],.nil _,hd⟩
    obtain ⟨y,G,un,ap,dj⟩ := BonsaiLong.parent ha x root
    have sz := stepDepth ha un ap
    obtain ⟨l,w,len⟩ := ih {z | A z y}.ncard (by omega) y rfl
    have step : Walk A (bonsai_descendants A y) (bonsai_descendants A x) [G] :=
      .cons (ddroot ha y) (dtop A y) un ap dj (.nil _)
    refine ⟨l ++ [G],chain w step,?_⟩
    rw [List.length_append,List.length_singleton]
    omega

lemma walkThrough (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    ∃ l, Walk A univ ((bonsai_descendants A x).erase x) l ∧
      l.length = {z | A z x}.ncard := by
  obtain ⟨l,w,len⟩ := walkAbove ha x
  let T := (bonsai_descendants A x).erase x
  have tail : Walk A (bonsai_descendants A x) T [∅] :=
    .cons (ddroot ha x) (dtop A x) (union_empty T).symm
      (fun _ _ _ h => (notMem_empty _ h).elim) (disjoint_empty_right _) (.nil _)
  exact ⟨l ++ [∅],chain w tail,by simpa only [List.length_append,List.length_singleton] using len⟩

lemma Walk.leaves (ha : is_bonsai_ancestor_order A) (w : Walk A univ W l)
    (len : l.length = n-D) :
    {x | ∀ y, A x y → x=y}.ncard ≤ D+1 := by
  have t := leafCap ha w
  rw [len,card_univ,Fintype.card_fin] at t
  have e : {x | ∀ y, A x y → x=y}.ncard = (tips A univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [tips]
  rw [e]
  omega

end
end BonsaiFull

open Finset BonsaiFull BonsaiLong in
theorem bonsai_spine_long_walk {n D : ℕ} {A : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (path : ∃ x, n ≤ {z | A z x}.ncard + D) :
    ∃ (l : List (Finset (Fin n))) (T : Finset (Fin n)),
      Walk A univ T l ∧ l.length = n-D ∧ T.card + sizeL l ≤ D := by
  obtain ⟨x,hx⟩ := path
  obtain ⟨l,w,len⟩ := walkThrough ha x
  obtain ⟨T,t,_⟩ := w.splitAt (n-D)
  have e : (l.take (n-D)).length = n-D := by
    rw [List.length_take,min_eq_left (by omega : n-D ≤ l.length)]
  have sz := walkSize t
  rw [card_univ,Fintype.card_fin,width,e] at sz
  exact ⟨_,T,t,e,by omega⟩

open Finset BonsaiFull BonsaiLong in
theorem bonsai_spine_matching_walks :
    ∀ D : ℕ, ∃ C : ℕ, ∀ {n m : ℕ} {A B : Fin n → Fin n → Prop},
    is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
    (∃ x, n ≤ {z | A z x}.ncard + D) → m+C ≤ n-D →
    (∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) →
    ∃ (l q : List (Finset (Fin n))) (T V : Finset (Fin n)),
      Walk A univ T l ∧ Walk B univ V q ∧ l.length = n-D ∧ q.length = n-D ∧
      T.card + sizeL l ≤ D ∧ V.card + sizeL q ≤ D := by
  intro D
  obtain ⟨C,depth⟩ := bonsai_leaf_depth_window (D+1)
  refine ⟨C,?_⟩
  intro n m A B ha hb path large eq
  obtain ⟨l,T,w,len,cap⟩ := bonsai_spine_long_walk ha path
  obtain ⟨x,hx⟩ := path
  let d := {z | A z x}.ncard
  have dn : d ≤ n := by
    classical
    unfold d
    rw [ancestorCount]
    simpa only [card_univ,Fintype.card_fin] using
      card_le_card (subset_univ (univ.filter fun z => A z x))
  have levels := depth ha hb (Walk.leaves ha w len) m eq d (by unfold d; omega) dn
  have pos : 0 < {z : Fin n | {u : Fin n | B u z}.ncard = d}.ncard := by
    rw [←levels]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  change {u | B u y}.ncard = d at hy
  have pathB : ∃ y, n ≤ {u | B u y}.ncard + D := ⟨y,by rw [hy]; exact hx⟩
  obtain ⟨q,V,t,e,c⟩ := bonsai_spine_long_walk hb pathB
  exact ⟨l,q,T,V,w,t,len,e,cap,c⟩
