import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# mms_three_quota_rigidity

Topic: fair_division   Node: aaaa60f914b7

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. Compare mms_three_two_class_rigidity at k=1. The minimal pool step is mms_three_tight_quota. See state/campaigns/subadditive_half_mms_five/quota.md.

Let k be positive. Three arbitrary winning predicates on finite subsets of a finite set each have 3k−1 internally disjoint classes, every split of any class having a winning part for that row. Suppose k wins per row cannot be packed disjointly. Then each winning set of any row contains a winning set of each row.
-/

namespace MmsDouble
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {k : ℕ}
    {W : Fin 3 → Finset α → Prop} {C : Fin 3 → Fin (3*k-1) → Finset α}
    {i j : Fin 3} {S T G : Finset α}

theorem Pack.cons {n : ℕ} (w : W i S) (p : Pack W n i T) (d : Disjoint S T) :
    Pack W (n+1) i (S ∪ T) := by
  obtain ⟨f,h,g,r⟩ := p
  refine ⟨Fin.cons S f,?_,?_,?_⟩
  · intro a
    cases a using Fin.cases with
    | zero => exact w
    | succ a => simpa using h a
  · intro a
    cases a using Fin.cases with
    | zero => exact subset_union_left
    | succ a => simpa using (g a).trans (show T ⊆ S ∪ T from subset_union_right)
  · intro a b ab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (ab rfl).elim
    · rename_i b; simpa using d.mono_right (g b)
    · rename_i a; simpa using d.symm.mono_left (g a)
    · rename_i a b; simpa using r (show a ≠ b from fun e => ab (congrArg Fin.succ e))

omit [DecidableEq α] in
theorem Pack.small {n : ℕ} (p : Pack W n i S) (e : k ≤ n) : Pack W k i S := by
  obtain ⟨f,w,s,d⟩ := p
  exact pick f (show k ≤ (univ : Finset (Fin n)).card by simpa using e) d
    (fun t _ => w t) (fun t _ => s t)

theorem blank (cut : mms_cut_blocks W C) (bad : Stop W k) (pos : 0 < k) :
    ∀ i, ¬ W i ∅ := by
  intro x e
  have ex : ∀ i : Fin 3, ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by decide
  obtain ⟨y,z,xy,xz,yz⟩ := ex x
  by_cases b : W y ∅
  · have all : Pack W k z (univ.biUnion (C z)) := by
      by_cases c : W z ∅
      · exact ⟨fun _ => ∅,fun _ => c,fun _ => empty_subset _,fun _ _ _ => by simp⟩
      apply pick (C z) (show k ≤ (univ : Finset (Fin (3*k-1))).card by
        rw [card_univ,Fintype.card_fin]; omega) (cut z).1 _ (fun t h => subset_biUnion_of_mem (C z) h)
      intro t _
      simpa using ((cut z).2 t ∅).resolve_left (by simpa using c)
    exact bad x y z xy xz yz ∅ ∅ _
      ⟨fun _ => ∅,fun _ => e,fun _ => Subset.rfl,fun _ _ _ => by simp⟩
      ⟨fun _ => ∅,fun _ => b,fun _ => Subset.rfl,fun _ _ _ => by simp⟩ all
      (by simp) (by simp) (by simp)
  have all (t) : W y (C y t) := by
    simpa using ((cut y).2 t ∅).resolve_left (by simpa using b)
  obtain ⟨J,_,c⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin (3*k-1))).card by rw [card_univ,Fintype.card_fin]; omega)
  have p := subfamily all (cut y).1 c.ge
  have q := subfamily all (cut y).1 (show k ≤ (univ \ J).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c]; omega)
  have d : Disjoint (J.biUnion (C y)) ((univ \ J).biUnion (C y)) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun a ha => (disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
    exact (cut y).1 fun eq => (mem_sdiff.mp hb).2 (eq ▸ ha)
  have v : Pack W k x ∅ := ⟨fun _ => ∅,fun _ => e,fun _ => Subset.rfl,fun _ _ _ => by simp⟩
  have h := force cut bad xy xz yz v p (by simp)
  rw [empty_union] at h
  have r := slice cut (Subset.refl _) (show k ≤ (labels W C z (J.biUnion (C y))).card by omega)
  exact bad x y z xy xz yz _ _ _ v q r (by simp) (by simp) (d.symm.mono_right inter_subset_right)

theorem threshold [Fintype α] (cut : mms_cut_blocks W C) (bad : Stop W k)
    (pos : 0 < k) (v : Pack W k i S) (j : Fin 3) : k ≤ (labels W C j S).card := by
  have sep {a b : Fin 3} (ab : a ≠ b) (p : Pack W k a S) : k ≤ (labels W C b S).card := by
    by_contra! low
    have size : 2*k ≤ (univ \ labels W C b S).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    let G := univ \ S
    have u : Pack W (2*k) b G := by
      apply pick (fun t => C b t \ S) size
        (fun _ _ h => Disjoint.mono sdiff_subset sdiff_subset ((cut b).1 h))
      · exact fun _ h => ((cut b).2 _ S).resolve_left fun w =>
          (mem_sdiff.mp h).2 (inlabels.mpr w)
      exact fun _ _ => sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    obtain ⟨a,b,c,ab,ac,bc,X,Y,Z,x,y,z,d,f,g⟩ :=
      mms_three_tight_quota cut (blank cut bad pos) ab.symm u p sdiff_disjoint
    exact bad a b c ab ac bc X Y Z x y z d f g
  by_cases e : i = j
  · obtain ⟨a,ha⟩ : ∃ a : Fin 3, i ≠ a := (by decide : ∀ b : Fin 3, ∃ a : Fin 3, b ≠ a) i
    rw [← e]
    exact sep ha.symm ((slice cut (Subset.refl _) (sep ha v)).up inter_subset_right)
  exact sep e v

variable [Fintype α]

theorem supplement (cut : mms_cut_blocks W C) (bad : Stop W k) (pos : 0 < k)
    (w : W i S) {J : Finset (Fin (3*k-1))} (num : J.card = k-1)
    {f : Fin (3*k-1) → Finset α} (sub : ∀ a, f a ⊆ C i a)
    (v : ∀ a ∈ J, W i (f a)) (d : ∀ a ∈ J, Disjoint S (f a)) :
    ∃ a, a ∉ J ∧ W i (C i a ∩ S) := by
  have p := pick f num.ge (fun a b e => Disjoint.mono (sub a) (sub b) ((cut i).1 e))
    v (fun t h => subset_biUnion_of_mem f h)
  have q := Pack.cons w p ((disjoint_biUnion_right _ _ _).mpr d)
  rw [Nat.sub_add_cancel pos] at q
  have lt : J.card < (labels W C i (S ∪ J.biUnion f)).card := by
    have := threshold cut bad pos q i
    omega
  obtain ⟨a,u,t⟩ := exists_mem_notMem_of_card_lt_card lt
  have off : Disjoint (C i a) (J.biUnion f) := (disjoint_biUnion_right _ _ _).mpr
    fun b hb => Disjoint.mono_right (sub b) ((cut i).1 (fun e => t (e.symm ▸ hb)))
  have h := inlabels.mp u
  rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp off,union_empty] at h
  exact ⟨a,t,h⟩

omit [Fintype α] in
theorem whole (cut : mms_cut_blocks W C) (bad : Stop W k) (pos : 0 < k)
    (i : Fin 3) (t) : W i (C i t) := by
  simpa using ((cut i).2 t ∅).resolve_left (by simpa using blank cut bad pos i)

theorem localize (cut : mms_cut_blocks W C) (bad : Stop W k) (pos : 0 < k)
    (w : W i S) : ∃ a, W i (C i a ∩ S) := by
  by_contra! no
  obtain ⟨J,_,e⟩ := exists_subset_card_eq
    (show k-1 ≤ (univ : Finset (Fin (3*k-1))).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨a,_,v⟩ := supplement cut bad pos w e (f := fun x => C i x \ S)
    (fun _ => sdiff_subset) (fun a _ => ((cut i).2 a S).resolve_left (no a))
    (fun _ _ => disjoint_sdiff)
  exact no a v

theorem together (cut : mms_cut_blocks W C) (bad : Stop W k) (big : 1 < k)
    {t} (s : S ⊆ C i t) (u : T ⊆ C i t) (w : W i S) (v : W i T) (d : Disjoint S T) :
    False := by
  have pos : 0 < k := by omega
  obtain ⟨J,j,_,e⟩ := exists_subsuperset_card_eq (subset_univ ({t} : Finset (Fin (3*k-1))))
    (show ({t} : Finset (Fin (3*k-1))).card ≤ k-1 by rw [card_singleton]; omega)
    (by rw [card_univ,Fintype.card_fin]; omega)
  let f (a) := if a = t then T else C i a
  have sub (a) : f a ⊆ C i a := by
    by_cases h : a = t
    · simpa [f,h] using u
    simp [f,h]
  have qual (a) (_ : a ∈ J) : W i (f a) := by
    by_cases h : a = t
    · simpa [f,h] using v
    simpa [f,h] using whole cut bad pos i a
  have sep (a) (_ : a ∈ J) : Disjoint S (f a) := by
    by_cases h : a = t
    · simpa [f,h] using d
    exact Disjoint.mono s (sub a) ((cut i).1 (Ne.symm h))
  obtain ⟨a,out,h⟩ := supplement cut bad pos w e sub qual sep
  have at' : a ≠ t := fun q => out (j (mem_singleton.mpr q))
  rw [disjoint_iff_inter_eq_empty.mp (Disjoint.mono_right s ((cut i).1 at'))] at h
  exact blank cut bad pos i h

theorem tightCover (cut : mms_cut_blocks W C) (bad : Stop W k) (pos : 0 < k)
    {f : Fin (3*k-1) → Finset α}
    (s : ∀ a, f a ⊆ C i a) (w : ∀ a, W i (f a))
    (mn : ∀ a X, X ⊆ f a → W i X → f a ⊆ X)
    {L : Finset (Fin (3*k-1))} (c : L.card = k) (j : Fin 3) :
    (touch (C j) (L.biUnion f)).card ≤ k := by
  have d : Pairwise fun a b => Disjoint (f a) (f b) :=
    fun _ _ h => Disjoint.mono (s _) (s _) ((cut i).1 h)
  have p := subfamily w d c.ge
  obtain ⟨J,u,e⟩ := exists_subset_card_eq (threshold cut bad pos p j)
  let T := J.biUnion (C j) ∩ L.biUnion f
  have v : k ≤ (labels W C i T).card := threshold cut bad pos (slice cut u e.ge) i
  have inc : labels W C i T ⊆ L := (labels_touch (blank cut bad pos)).trans
    (thin (cut i).1 (inter_subset_right.trans (biUnion_mono (fun a _ => s a))))
  have eq : labels W C i T = L := eq_of_subset_of_card_le inc (c.le.trans v)
  have cov : L.biUnion f ⊆ J.biUnion (C j) := by
    refine biUnion_subset.mpr fun a ha => ?_
    have ok : W i (C i a ∩ T) := inlabels.mp (by rw [eq]; exact ha)
    have part : C i a ∩ T ⊆ f a := by
      intro x hx
      obtain ⟨xa,hx⟩ := mem_inter.mp hx
      obtain ⟨b,_,xb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
      by_cases h : a = b
      · exact h.symm ▸ xb
      exact (disjoint_left.mp ((cut i).1 h) xa (s b xb)).elim
    exact (mn a _ part ok).trans (inter_subset_right.trans inter_subset_left)
  exact (card_le_card (thin (cut j).1 cov)).trans e.le

omit [Fintype α] in
theorem sparseOne {n : ℕ} (D : Fin n → Finset α) (f : Fin n → Finset α)
    (many : k+1 ≤ (touch D (univ.biUnion f)).card) (kn : k ≤ n) (p : 0 < k)
    (low : ∀ L : Finset (Fin n), L.card = k → (touch D (L.biUnion f)).card ≤ k)
    (t : Fin n) : (touch D (f t)).card ≤ 1 := by
  by_contra! high
  let M := touch D (f t)
  let Z := touch D (univ.biUnion f) \ M
  have num : k+1-M.card ≤ Z.card :=
    (Nat.sub_le_sub_right many _).trans (le_card_sdiff ..)
  obtain ⟨A,s,c⟩ := exists_subset_card_eq num
  have hit (a : ↥A) : ∃ b, ¬ Disjoint (D a) (f b) := by
    have h := touched.mp (mem_sdiff.mp (s a.property)).1
    by_contra! no
    exact h ((disjoint_biUnion_right _ _ _).mpr fun b _ => no b)
  choose g hg using hit
  have ca := (card_image_le (s := (univ : Finset ↥A)) (f := g))
  rw [card_univ,Fintype.card_coe] at ca
  have small : (insert t (univ.image g)).card ≤ k := by
    have h := card_insert_le t (univ.image g)
    have hi : 1 < M.card := high
    omega
  obtain ⟨L,u,_,e⟩ := exists_subsuperset_card_eq (subset_univ _) small (by simpa using kn)
  have inc : A ∪ M ⊆ touch D (L.biUnion f) := by
    refine union_subset ?_ (touch_up (subset_biUnion_of_mem _ (u (mem_insert_self ..))))
    intro a ha
    let x : ↥A := ⟨a,ha⟩
    have h := u (mem_insert_of_mem (mem_image_of_mem g (mem_univ x)))
    exact touched.mpr fun d => hg x (d.mono_right (subset_biUnion_of_mem _ h))
  have h := (card_le_card inc).trans (low L e)
  rw [card_union_of_disjoint (Disjoint.mono_left s sdiff_disjoint)] at h
  omega

theorem minimalQual (cut : mms_cut_blocks W C) (bad : Stop W k) (big : 1 < k)
    {f : Fin (3*k-1) → Finset α}
    (s : ∀ a, f a ⊆ C i a) (w : ∀ a, W i (f a))
    (mn : ∀ a X, X ⊆ f a → W i X → f a ⊆ X)
    (j : Fin 3) (t : Fin (3*k-1)) : ∃ U ⊆ f t, W j U := by
  have pos : 0 < k := by omega
  have d : Pairwise fun a b => Disjoint (f a) (f b) :=
    fun _ _ h => Disjoint.mono (s _) (s _) ((cut i).1 h)
  have enough {J : Finset (Fin (3*k-1))} (c : k ≤ J.card) :
      k ≤ (labels W C j (J.biUnion f)).card :=
    threshold cut bad pos (subfamily w d c) j
  obtain ⟨L,lt',_,lc⟩ := exists_subsuperset_card_eq (subset_univ ({t} : Finset (Fin (3*k-1))))
    (show ({t} : Finset (Fin (3*k-1))).card ≤ k by rw [card_singleton]; omega)
    (by rw [card_univ,Fintype.card_fin]; omega)
  have many : k+1 ≤ (touch (C j) (univ.biUnion f)).card := by
    let A := labels W C j (L.biUnion f)
    let B := labels W C j ((univ \ L).biUnion f)
    have a : k ≤ A.card := enough lc.ge
    have b : k ≤ B.card := enough (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,lc]; omega)
    have ab : Disjoint (L.biUnion f) ((univ \ L).biUnion f) := by
      refine (disjoint_biUnion_left _ _ _).mpr fun x hx => (disjoint_biUnion_right _ _ _).mpr fun y hy => ?_
      exact d fun e => (mem_sdiff.mp hy).2 (e ▸ hx)
    have v : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
      together cut bad big inter_subset_left inter_subset_left (inlabels.mp ha) (inlabels.mp hb)
        (ab.mono inter_subset_right inter_subset_right)
    have u (J : Finset (Fin (3*k-1))) :
        labels W C j (J.biUnion f) ⊆ touch (C j) (univ.biUnion f) :=
      (labels_touch (blank cut bad pos)).trans (touch_up (biUnion_subset_biUnion_of_subset_left f (subset_univ _)))
    apply le_trans _ (card_le_card (union_subset (u L) (u (univ \ L))))
    rw [card_union_of_disjoint v]
    change k+1 ≤ A.card + B.card
    omega
  have one := sparseOne (C j) f many (by omega) (by omega)
    (fun _ e => tightCover cut bad pos s w mn e j)
  have ht := lt' (mem_singleton_self t)
  let Z := (L.erase t).biUnion fun a => touch (C j) (f a)
  have cz : Z.card < k := by
    unfold Z
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_le_of_lt (sum_le_sum (fun a _ => one a))
    simp [card_erase_of_mem ht,lc,pos]
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card (cz.trans_le (enough lc.ge))
  refine ⟨_,?_,inlabels.mp ha⟩
  intro x hx
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp h2
  by_cases e : b = t
  · exact e ▸ xb
  exact (na (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨e,hb⟩,
    touched.mpr (not_disjoint_iff.mpr ⟨x,h1,xb⟩)⟩)).elim

theorem singleQual (cut : mms_cut_blocks W C) (bad : Stop W k) (pos : 0 < k)
    (w : W i S) (j : Fin 3) : ∃ T ⊆ S, W j T := by
  by_cases h : k = 1
  · subst k
    have p : Pack W 1 i S := ⟨fun _ => S,fun _ => w,fun _ => Subset.rfl,
      fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
    exact (card_pos.mp (threshold cut bad pos p j)).elim fun _ h =>
      ⟨_,inter_subset_right,inlabels.mp h⟩
  obtain ⟨t,v⟩ := localize cut bad pos w
  have select (a : Fin (3*k-1)) :
      ∃ T, T ⊆ C i a ∧ W i T ∧ (a = t → T ⊆ S) ∧ ∀ X, X ⊆ T → W i X → T ⊆ X := by
    let L := (C i a).powerset.filter fun X => W i X ∧ (a = t → X ⊆ S)
    have ex : L.Nonempty := by
      by_cases e : a = t
      · subst a
        exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,v,fun _ => inter_subset_right⟩⟩
      exact ⟨C i a,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,whole cut bad pos i a,
        fun g => (e g).elim⟩⟩
    obtain ⟨T,b,least⟩ := exists_min_image L Finset.card ex
    obtain ⟨t1,t2,t3⟩ := mem_filter.mp b
    have u := mem_powerset.mp t1
    exact ⟨T,u,t2,t3,fun X x y => (eq_of_subset_of_card_le x (least X
      (mem_filter.mpr ⟨mem_powerset.mpr (x.trans u),y,fun eq => x.trans (t3 eq)⟩))).symm.subset⟩
  choose f sub qual temp mn using select
  obtain ⟨X,x,y⟩ := minimalQual cut bad (by omega) sub qual mn j t
  exact ⟨X,x.trans (temp t rfl),y⟩

end
end MmsDouble

open MmsDouble Finset

theorem mms_three_quota_rigidity {α : Type} [DecidableEq α] [Fintype α] {k : ℕ}
    {W : Fin 3 → Finset α → Prop} {C : Fin 3 → Fin (3*k-1) → Finset α}
    (pos : 0 < k) (cut : mms_cut_blocks W C)
    (bad : Stop W k) (i j : Fin 3) (S : Finset α) (w : W i S) :
    ∃ T ⊆ S, W j T := by
  exact singleQual cut bad pos w j
