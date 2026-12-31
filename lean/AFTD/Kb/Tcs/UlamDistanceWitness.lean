import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_distance_witness

Topic: combinatorics   Node: 027e2c9cbad2

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Adapt the opposite-order partition in arXiv:2612.40620 Lemmas 2.1 and 2.3. UBound.dist uses the same supremum as ulam_lcs on a restricted alphabet. Its deletion characterization and univ normalization are proved here.

Let a,b be permutations on n symbols and S a subset. If their distance restricted to S, the fewest deletions making their orders agree, is at most d, a subset W of S of size at most 2d realizes that same distance and their orders agree on S outside W.
-/

namespace UBound
open Finset

abbrev Word (n : ℕ) := Equiv.Perm (Fin n)
abbrev Pool (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Word n)
variable {n : ℕ}

def pos (a : Word n) (x : Fin n) : ℕ := (a.symm x).val
def Same (a b : Word n) (S : Pool n) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (pos a x < pos a y ↔ pos b x < pos b y)
noncomputable def dist (a b : Word n) (S : Pool n) : ℕ := by
  classical
  exact S.card - (S.powerset.filter (Same a b)).sup Finset.card
def Anti (F : Fam n) (d : ℕ) : Prop := ∀ a ∈ F, ∀ b ∈ F, n - d ≤ ulam_lcs n a b

end UBound

namespace UBound
open Finset
variable {n d : ℕ} {a b c : Word n} {S T U : Pool n} {x : Fin n}

lemma Same.symm (h : Same a b S) : Same b a S :=
  fun i hi j hj => (h i hi j hj).symm

lemma Same.mono (h : Same a b S) (ht : T ⊆ S) : Same a b T :=
  fun i hi j hj => h i (ht hi) j (ht hj)

lemma Same.trans (h : Same a b S) (h' : Same b c S) : Same a c S :=
  fun i hi j hj => (h i hi j hj).trans (h' i hi j hj)

lemma Same.refl (a : Word n) (S : Pool n) : Same a a S :=
  fun _ _ _ _ => Iff.rfl

lemma deletion (a b : Word n) (S : Pool n) :
    ∃ U ⊆ S, U.card = dist a b S ∧ Same a b (S \ U) := by
  classical
  have ne : (S.powerset.filter (Same a b)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Same]⟩⟩
  obtain ⟨T,ht,he⟩ := Finset.exists_mem_eq_sup _ ne Finset.card
  obtain ⟨ts,agree⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  refine ⟨S \ T, sdiff_subset, ?_, agree.mono ?_⟩
  · unfold dist
    rw [card_sdiff_of_subset sub, he]
  · intro i hi
    obtain ⟨hi,notInT⟩ := mem_sdiff.mp hi
    by_contra ht'
    exact notInT (mem_sdiff.mpr ⟨hi,ht'⟩)

lemma dist_le (h : Same a b (S \ U)) : dist a b S ≤ U.card := by
  classical
  have hs : S \ U ∈ S.powerset.filter (Same a b) :=
    mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, h⟩
  have he : (S \ U).card ≤ (S.powerset.filter (Same a b)).sup Finset.card :=
    Finset.le_sup (f := Finset.card) hs
  have hc : S.card ≤ (S \ U).card + U.card := by
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  unfold dist
  omega

lemma dist_mono (a b : Word n) (h : S ⊆ T) : dist a b S ≤ dist a b T := by
  obtain ⟨U,_,eq,hu⟩ := deletion a b T
  exact (dist_le (U := U) (hu.mono (sdiff_subset_sdiff h (Subset.refl U)))).trans eq.le

lemma dist_symm (a b : Word n) (S : Pool n) : dist a b S = dist b a S := by
  obtain ⟨U,_,eu,hu⟩ := deletion a b S
  obtain ⟨V,_,ev,hv⟩ := deletion b a S
  exact le_antisymm ((dist_le hv.symm).trans ev.le) ((dist_le hu.symm).trans eu.le)

lemma dist_triangle (a b c : Word n) (S : Pool n) :
    dist a c S ≤ dist a b S + dist b c S := by
  obtain ⟨U,_,eu,hu⟩ := deletion a b S
  obtain ⟨V,_,ev,hv⟩ := deletion b c S
  have one : Same a b (S \ (U ∪ V)) :=
    hu.mono (sdiff_subset_sdiff (Subset.refl S) subset_union_left)
  have two : Same b c (S \ (U ∪ V)) :=
    hv.mono (sdiff_subset_sdiff (Subset.refl S) subset_union_right)
  rw [← eu, ← ev]
  exact (dist_le (one.trans two)).trans (card_union_le U V)

lemma dist_add (a b : Word n) (h : Disjoint S T) :
    dist a b S + dist a b T ≤ dist a b (S ∪ T) := by
  obtain ⟨V,_,ev,hv⟩ := deletion a b (S ∪ T)
  have hs : Same a b (S \ (S ∩ V)) := by
    refine hv.mono ?_
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_union_left _ hi,fun hv' => hn (mem_inter.mpr ⟨hi,hv'⟩)⟩
  have ht : Same a b (T \ (T ∩ V)) := by
    refine hv.mono ?_
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_union_right _ hi,fun hv' => hn (mem_inter.mpr ⟨hi,hv'⟩)⟩
  have dis : Disjoint (S ∩ V) (T ∩ V) := h.mono inter_subset_left inter_subset_left
  refine (Nat.add_le_add (dist_le hs) (dist_le ht)).trans ?_
  rw [← card_union_of_disjoint dis, ← ev]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma dist_univ (a b : Word n) : dist a b univ = n - ulam_lcs n a b := by
  unfold dist ulam_lcs
  rw [card_univ, Fintype.card_fin]
  apply congrArg (fun t : ℕ => n - t)
  apply congrArg (fun F : Finset (Pool n) => F.sup Finset.card)
  ext U
  simp only [mem_filter, mem_powerset, subset_univ, mem_univ, true_and, Same, pos, Fin.lt_def]

lemma dist_of_lcs (h : n - d ≤ ulam_lcs n a b) : dist a b univ ≤ d := by
  rw [dist_univ]
  omega

lemma count_preceding (a : Word n) (x : Fin n) :
    (univ.filter fun i => pos a i < pos a x).card = pos a x := by
  calc
    _ = (univ.filter fun i : Fin n => i.val < pos a x).card :=
      Finset.card_equiv a.symm (fun i => by simp [pos])
    _ = pos a x := by rw [Fin.card_filter_val_lt, min_eq_right (show pos a x ≤ n from (a.symm x).isLt.le)]

private lemma one_forced (h : Same a b S) (hx : x ∈ S) :
    pos a x ≤ pos b x + (univ \ S).card := by
  have sub : (univ.filter fun i => pos a i < pos a x) ⊆
      (univ.filter fun i => pos b i < pos b x) ∪ (univ \ S) := by
    intro i hi
    by_cases inS : i ∈ S
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _, (h i inS x hx).mp (mem_filter.mp hi).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,inS⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rwa [count_preceding, count_preceding] at le

lemma forced (h : Same a b S) (hs : (univ \ S).card ≤ d) (hx : x ∈ S) :
    Nat.dist (pos a x) (pos b x) ≤ d := by
  have ab := one_forced h hx
  have ba := one_forced h.symm hx
  rcases le_total (pos a x) (pos b x) with e | e
  · rw [Nat.dist_eq_sub_of_le e]
    omega
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le e]
  omega

end UBound

namespace UBound
open Finset
variable {n : ℕ} {a b : Word n} {S T : Pool n} {x y : Fin n}

private def swPred (a b : Word n) (S : Pool n) (x : Fin n) : Pool n :=
  S.filter fun z => pos a z < pos a x ∧ pos b z < pos b x

private noncomputable def swRank (a b : Word n) (S : Pool n) (x : Fin n) : ℕ :=
  (swPred a b S x).card - dist a b (swPred a b S x)

private lemma sw_chain (sub : T ⊆ S) (h : Same a b T) :
    T.card ≤ S.card - dist a b S := by
  have hh : Same a b (S \ (S \ T)) := by
    refine h.mono ?_
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    by_contra hno
    exact hn (mem_sdiff.mpr ⟨hi,hno⟩)
  have hle := dist_le hh
  rw [card_sdiff_of_subset sub] at hle
  have := card_le_card sub
  omega

-- A longest chain in the strict common predecessors extends by its endpoint.
private lemma sw_extend (hx : x ∈ T) (hs : swPred a b S x ⊆ T) :
    swRank a b S x < T.card - dist a b T := by
  obtain ⟨D,sub,ed,hchain⟩ := deletion a b (swPred a b S x)
  have lt (i : Fin n) (hi : i ∈ swPred a b S x \ D) :
      pos a i < pos a x ∧ pos b i < pos b x :=
    (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hn : x ∉ swPred a b S x \ D := fun h => lt_irrefl _ (lt x h).1
  have h : Same a b (insert x (swPred a b S x \ D)) := by
    intro i hi j hj
    rcases mem_insert.mp hi with hi|hi
    · subst i
      rcases mem_insert.mp hj with hj|hj
      · subst j
        simp
      exact iff_of_false (lt j hj).1.asymm (lt j hj).2.asymm
    rcases mem_insert.mp hj with hj|hj
    · subst j
      exact iff_of_true (lt i hi).1 (lt i hi).2
    exact hchain i hi j hj
  have top := sw_chain (insert_subset hx (sdiff_subset.trans hs)) h
  rw [card_insert_of_notMem hn,card_sdiff_of_subset sub,ed] at top
  exact top

private lemma sw_before (hx : x ∈ S) (e : pos a x < pos a y) (f : pos b x < pos b y) :
    swRank a b S x < swRank a b S y := by
  refine sw_extend (T := swPred a b S y) (mem_filter.mpr ⟨hx,e,f⟩) ?_
  intro z hz
  obtain ⟨hz,za,zb⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,za.trans e,zb.trans f⟩

private lemma sw_inj (sub : T ⊆ S) (h : Same a b T) :
    Set.InjOn (swRank a b S) (T : Set (Fin n)) := by
  intro i hi j hj he
  rcases lt_trichotomy (pos a i) (pos a j) with lt|eq|gt
  · exact ((sw_before (sub hi) lt ((h i hi j hj).mp lt)).ne he).elim
  · exact a.symm.injective (Fin.ext eq)
  exact ((sw_before (sub hj) gt ((h j hj i hi).mp gt)).ne he.symm).elim

end UBound

open Finset UBound

theorem ulam_distance_witness {n d : ℕ} {a b : Word n} {S : Pool n} (h : UBound.dist a b S ≤ d) :
    ∃ W ⊆ S, W.card ≤ 2*d ∧ UBound.dist a b W = UBound.dist a b S ∧ Same a b (S \ W) := by
  classical
  obtain ⟨D,sub,ed,good⟩ := deletion a b S
  let r := swRank a b S
  let C := S \ D
  have cs : C ⊆ S := sdiff_subset
  have cr : (C.image r).card = C.card := card_image_of_injOn (sw_inj cs good)
  have rangeR (x : Fin n) (hx : x ∈ S) : r x ∈ range C.card := by
    apply mem_range.mpr
    unfold C
    rw [card_sdiff_of_subset sub,ed]
    exact sw_extend (a := a) (b := b) (S := S) hx (filter_subset _ _)
  have full : C.image r = range C.card := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => rangeR x (cs hx)
    rw [cr,card_range]
  -- Add exactly the symbols of the chosen chain whose rank also occurs in D.
  let J := C.filter fun x => r x ∈ D.image r
  let W := D ∪ J
  have js : J ⊆ C := filter_subset _ _
  have ws : W ⊆ S := union_subset sub (js.trans cs)
  have dj : Disjoint D J := by
    refine disjoint_left.mpr ?_
    intro x hx hj
    exact (mem_sdiff.mp (js hj)).2 hx
  have jr : J.image r = D.image r := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2) ?_
    intro i hi
    have inC : i ∈ C.image r := by
      rw [full]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact rangeR x (sub hx)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp inC
    exact mem_image_of_mem r (mem_filter.mpr ⟨hx,hi⟩)
  have jc : (D.image r).card = J.card := by
    rw [← jr]
    exact card_image_of_injOn (sw_inj (js.trans cs) (good.mono js))
  have wc : W.card = D.card + J.card := card_union_of_disjoint dj
  refine ⟨W,ws,?_,le_antisymm (dist_mono a b ws) ?_,
    good.mono (sdiff_subset_sdiff (Subset.refl S) subset_union_left)⟩
  · have hj : J.card ≤ D.card := jc.symm.le.trans card_image_le
    omega
  obtain ⟨E,es,ee,chain⟩ := deletion a b W
  have rs : (W \ E).image r ⊆ D.image r := by
    apply image_subset_iff.mpr
    intro x hx
    rcases mem_union.mp (mem_sdiff.mp hx).1 with hd|hj
    · exact mem_image_of_mem r hd
    exact (mem_filter.mp hj).2
  have inj : ((W \ E).image r).card = (W \ E).card :=
    card_image_of_injOn (sw_inj (sdiff_subset.trans ws) chain)
  have bound := card_le_card rs
  rw [inj,jc,card_sdiff_of_subset es] at bound
  omega
