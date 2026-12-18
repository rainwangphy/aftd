import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookLargeRecovery
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookRowCongruence
import AFTD.Kb.Tcs.BonsaiTerminalFourOfRow
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.BonsaiHookRow

/-!
# bonsai_side_terminal_four

Topic: combinatorics   Node: b5932bba0097

Provenance: helper lemma. OP-3598, test of path counts after specialization of the normalized antichain polynomial. Experiments 65775, 65778 and 65781.

Let two rooted ancestor orders on n ≥ 12 vertices each have one subtree of order n−3, with all other proper subtrees of order at most n−6. A permutation matches rows of sizes one and two, the counts of rows of size three agree, and hooks of orders n−4, n−5 and n−6 agree. Then the counts of subtrees of order four with exactly one leaf are the same.
-/

namespace BonsaiLowRows
open Finset
variable {n k m : ℕ} {A B : Fin n → Fin n → Prop}

private noncomputable abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private noncomputable abbrev heads (A : Fin n → Fin n → Prop) (j : ℕ) :=
  univ.filter (fun x => (D A x).card = j)
private noncomputable abbrev leaves (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  S.filter (fun x => (D A x).card = 1)

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem leaf (hA : is_bonsai_ancestor_order A) (z : Fin n) :
    0 < (leaves A (D A z)).card := by
  obtain ⟨x,hxz,hx⟩ := exists_min_image (D A z) (fun y => (D A y).card) ⟨z,self hA z⟩
  have hsing : D A x = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      apply bonsai_descendants_injective hA
      exact eq_of_subset_of_card_le
        (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hy))
        (hx y (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hxz) hy))
    · rintro rfl; exact self hA _
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxz,by rw [hsing,card_singleton]⟩⟩

private theorem leaf_bounds (hA : is_bonsai_ancestor_order A) (hk : 2 ≤ k) :
    bonsai_fringe_count A k ≤ bonsai_fringe_leaf_total A k ∧
    bonsai_fringe_leaf_total A k + bonsai_fringe_count A k ≤ k * bonsai_fringe_count A k := by
  let U := heads A k
  let c (x : Fin n) := (leaves A (D A x)).card
  change (U.card ≤ ∑ x ∈ U, c x) ∧ _
  constructor
  · simpa using (sum_le_sum (s:=U) (f:=fun _ => 1) (g:=c) fun x _ => leaf hA x)
  · change (∑ x ∈ U, c x) + U.card ≤ k * U.card
    have h : (∑ x ∈ U, (c x + 1)) ≤ ∑ _ ∈ U, k := by
      refine sum_le_sum ?_
      intro x hx
      have he : (D A x).card = k := (mem_filter.mp hx).2
      have hne : x ∉ leaves A (D A x) := by simp [leaves,he,show k ≠ 1 by omega]
      have hs : insert x (leaves A (D A x)) ⊆ D A x :=
        insert_subset (self hA x) (filter_subset _ _)
      have := card_le_card hs
      rw [card_insert_of_notMem hne,he] at this
      exact this
    simpa [sum_add_distrib,mul_comm] using h

private theorem proper (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v)
    (x : Fin n) : (D A x).card < n ↔ x ≠ r := by
  have hu : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
  constructor
  · rintro hx rfl; rw [hu,card_univ,Fintype.card_fin] at hx; omega
  · intro hx
    have hne : D A x ≠ D A r := fun h => hx (bonsai_descendants_injective hA h)
    rw [hu] at hne
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩)

private theorem excludes (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v)
    {x : Fin n} (hx : (D A x).card < n) : r ∉ D A x :=
  fun h => (proper hA hr _).mp hx (hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp h) (hr _))

private theorem pack (hA : is_bonsai_ancestor_order A)
    (hn : n = k + m + 1) (hk : 2 ≤ k) {z : Fin n} (hz : (D A z).card = m+1)
    {j : ℕ} (hj : k ≤ j) (hjm : j ≤ m) : j * bonsai_fringe_count A j ≤ m := by
  let U := heads A j
  have mem (x : Fin n) (hx : x ∈ U) : (D A x).card = j := (mem_filter.mp hx).2
  have hd : (U : Set (Fin n)).PairwiseDisjoint (D A) := by
    intro x hx y hy hxy
    by_contra h
    have hc := (mem x hx).trans (mem y hy).symm
    apply hxy
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA h with h|h
    · exact eq_of_subset_of_card_le h hc.ge
    · exact (eq_of_subset_of_card_le h hc.le).symm
  have sub : U.biUnion (D A) ⊆ (D A z).erase z := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht
    have cx := mem x hx
    have lt : (D A x).card < (D A z).card := by omega
    have hne : z ∉ D A x := fun h => (not_le.mpr lt)
      (card_le_card (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp h)))
    refine mem_erase.mpr ⟨fun he => hne (he ▸ hxt),?_⟩
    have hit : ¬ Disjoint (D A x) (D A z) := by
      intro h
      obtain ⟨r,hr⟩ := hA.2.2.2.1
      have nr : r ∉ D A x ∪ D A z := by
        rw [mem_union]
        exact not_or.mpr ⟨excludes hA hr (by omega),excludes hA hr (by omega)⟩
      have ub := card_le_univ (insert r (D A x ∪ D A z))
      rw [card_insert_of_notMem nr,card_union_of_disjoint h,Fintype.card_fin] at ub
      omega
    rcases bonsai_descendants_comparable hA hit with h|h
    · exact h hxt
    · exact False.elim (not_le.mpr lt (card_le_card h))
  have b := card_le_card sub
  rw [card_biUnion hd, sum_congr rfl mem,sum_const,smul_eq_mul,mul_comm,
    card_erase_of_mem (self hA z),hz] at b
  exact b

private noncomputable abbrev twos (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :=
  V.filter (fun x => (D A x).card = 2)
private noncomputable def missing (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :=
  univ.filter (fun x => D A x ⊆ V)
private noncomputable abbrev hits (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :=
  (heads A 2).filter (fun x => D A x ⊆ V)

private theorem nested (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : y ∈ D A x) : D A y ⊆ D A x :=
  bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp h)

private theorem one (hA : is_bonsai_ancestor_order A) {x : Fin n} (h : (D A x).card = 1) :
    D A x = {x} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (self hA x))
    (by rw [h,card_singleton])).symm

private theorem miss_le (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n)) :
    missing A V ⊆ V :=
  fun x hx => (mem_filter.mp hx).2 (self hA x)

private theorem comp (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : ¬ Disjoint (D A x) (D A y)) : D A x ⊆ D A y ∨ D A y ⊆ D A x :=
  bonsai_descendants_comparable hA h

private theorem small_miss (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)}
    (h : V.card ≤ 2) :
    (missing A V).card = (leaves A V).card + (hits A V).card := by
  have dis : Disjoint (leaves A V) (hits A V) := by
    rw [disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp (mem_filter.mp hy).1).2
    omega
  rw [← card_union_of_disjoint dis]
  congr 1
  ext x
  simp only [missing,hits,heads,leaves,mem_filter,mem_union,mem_univ,true_and]
  constructor
  · intro hs
    have hle := card_le_card hs
    have hp := card_pos.mpr ⟨x,self hA x⟩
    by_cases h1 : (D A x).card = 1
    · exact Or.inl ⟨hs (self hA x),h1⟩
    · exact Or.inr ⟨by omega,hs⟩
  · rintro (⟨h1,h2⟩ | ⟨_,h2⟩)
    · rw [one hA h2]; simpa using h1
    · exact h2

private theorem leaf_partition (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :
    (leaves A Vᶜ).card + (leaves A V).card = bonsai_fringe_count A 1 := by
  unfold leaves
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    disjoint_compl_left),← filter_union,union_comm,union_compl]
  rfl

private theorem two_partition (hA : is_bonsai_ancestor_order A) {x : Fin n}
    (hx : 3 ≤ (D A x).card) :
    (hits A (D A x)ᶜ).card + (hits A (D A x)).card = bonsai_fringe_count A 2 := by
  have he : hits A (D A x)ᶜ ∪ hits A (D A x) = heads A 2 := by
    ext y
    simp only [hits,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hy
      have cy : (D A y).card = 2 := hy.2
      by_cases d : Disjoint (D A y) (D A x)
      · exact Or.inl ⟨hy,subset_compl_iff_disjoint_right.mpr d⟩
      rcases comp hA d with s|s
      · exact Or.inr ⟨hy,s⟩
      · have := card_le_card s; omega
  have hd : Disjoint (hits A (D A x)ᶜ) (hits A (D A x)) := by
    rw [disjoint_left]
    intro y hy hy'
    exact mem_compl.mp ((mem_filter.mp hy).2 (self hA y)) ((mem_filter.mp hy').2 (self hA y))
  rw [← card_union_of_disjoint hd,he]
  rfl

private theorem peel (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ V) (cx : 3 ≤ (D A x).card)
    (h : ∀ y ∈ V, y ≠ x → D A y ⊆ V.erase x)
    (hv : V.card = 3) : (leaves A V).card + (hits A V).card = 2 := by
  have cs : (V.erase x).card = 2 := by rw [card_erase_of_mem hx,hv]
  have eq : missing A (V.erase x) = V.erase x := by
    apply Subset.antisymm (miss_le hA _)
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,h y (mem_erase.mp hy).2 (mem_erase.mp hy).1⟩
  have el : leaves A (V.erase x) = leaves A V := by
    ext y
    simp only [leaves,mem_filter,mem_erase]
    constructor
    · exact fun z => ⟨z.1.2,z.2⟩
    · intro z
      refine ⟨⟨?_,z.1⟩,z.2⟩
      rintro rfl
      omega
  have et : hits A (V.erase x) = hits A V := by
    ext y
    simp only [hits,mem_filter]
    constructor
    · exact fun z => ⟨z.1,z.2.trans (erase_subset _ _)⟩
    · intro z
      have cy : (D A y).card = 2 := z.1.2
      exact ⟨z.1,h _ (z.2 (self hA y)) (by rintro rfl; omega)⟩
  rw [← el,← et,← small_miss hA cs.le,eq,cs]

private theorem outside_row (hA : is_bonsai_ancestor_order A)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m)
    {r p : Fin n} (hr : ∀ x, A r x) (cp : (D A p).card = m)
    {y : Fin n} (hy : y ∈ (D A p)ᶜ) (ne : y ≠ r) :
    D A y ⊆ (D A p)ᶜ.erase r := by
  have cy := (proper hA hr _).mpr ne
  have d : Disjoint (D A y) (D A p) := by
    by_contra z
    rcases comp hA z with h|h
    · exact mem_compl.mp hy (h (self hA y))
    · have eq := eq_of_subset_of_card_le h (by rw [cp]; exact hmax y cy)
      exact mem_compl.mp hy (by rw [eq]; exact self hA _)
  exact fun x hx => mem_erase.mpr ⟨fun he => excludes hA hr cy (he ▸ hx),
    subset_compl_iff_disjoint_right.mpr d hx⟩


private noncomputable def below (A : Fin n → Fin n → Prop) (k : ℕ) (T : Finset (Fin n)) :=
  univ.filter fun x => (D A x).card < k ∧ D A x ⊆ T

private theorem less (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (hy : y ∈ D A x) (hne : y ≠ x) : (D A y).card < (D A x).card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨nested hA hy,
    fun eq => hne (bonsai_descendants_injective hA eq)⟩)

private theorem inside (hA : is_bonsai_ancestor_order A) {T : Finset (Fin n)}
    {x : Fin n} (hx : D A x ⊆ T) (cx : (D A x).card ≤ k) :
    (D A x).erase x ⊆ below A k T := by
  intro y hy
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (less hA mem ne) cx,(nested hA mem).trans hx⟩

private theorem trunc (hA : is_bonsai_ancestor_order A) (T : Finset (Fin n)) (k : ℕ) :
    below A k T = missing A T ∨ k-1 ≤ (below A k T).card := by
  by_cases h : ∃ x, D A x ⊆ T ∧ k ≤ (D A x).card
  · right
    let V := univ.filter fun x => D A x ⊆ T ∧ k ≤ (D A x).card
    obtain ⟨x,hx⟩ := h
    obtain ⟨x,hx,hm⟩ := exists_min_image V (fun x => (D A x).card)
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    obtain ⟨sub,lo⟩ := (mem_filter.mp hx).2
    have g : (D A x).erase x ⊆ below A k T := by
      intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      have t := (nested hA mem).trans sub
      refine mem_filter.mpr ⟨mem_univ _,?_,t⟩
      by_contra! le
      exact (less hA mem ne).not_ge (hm y (mem_filter.mpr ⟨mem_univ _,t,le⟩))
    have := card_le_card g
    rw [card_erase_of_mem (self hA x)] at this
    omega
  · left
    ext x
    simp only [below,missing,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun t => ⟨lt_of_not_ge (fun b => h ⟨x,t,b⟩),t⟩⟩

private theorem low (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n)) :
    (below A 3 V).card = (leaves A V).card + (hits A V).card := by
  have dis : Disjoint (leaves A V) (hits A V) := by
    rw [disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp (mem_filter.mp hy).1).2
    omega
  rw [← card_union_of_disjoint dis]
  congr 1
  ext x
  simp only [below,hits,heads,leaves,mem_filter,mem_union,mem_univ,true_and]
  constructor
  · rintro ⟨hle,hs⟩
    have hp := card_pos.mpr ⟨x,self hA x⟩
    by_cases h1 : (D A x).card = 1
    · exact Or.inl ⟨hs (self hA x),h1⟩
    · exact Or.inr ⟨by omega,hs⟩
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · rw [one hA h2]; simp [h1]
    · exact ⟨by omega,h2⟩

private theorem tip (hA : is_bonsai_ancestor_order A) {x : Fin n}
    (cx : (D A x).card ≤ 2) : (leaves A (D A x)).card = 1 := by
  have l := leaf hA x
  by_cases h : (D A x).card = 1
  · have := card_le_card (show leaves A (D A x) ⊆ D A x from filter_subset _ _)
    omega
  have g : x ∉ leaves A (D A x) := fun z => h (mem_filter.mp z).2
  have b := card_le_card (insert_subset (self hA x)
    (filter_subset (fun y => (D A y).card = 1) (D A x)))
  change (insert x (leaves A (D A x))).card ≤ _ at b
  rw [card_insert_of_notMem g] at b
  omega

private theorem hit_bound (hA : is_bonsai_ancestor_order A) (T : Finset (Fin n)) :
    (hits A T).card ≤ (leaves A T).card := by
  have dis : (hits A T : Set (Fin n)).PairwiseDisjoint (fun x => leaves A (D A x)) := by
    intro x hx y hy ne
    have cx : (D A x).card = 2 := (mem_filter.mp (mem_filter.mp hx).1).2
    have cy : (D A y).card = 2 := (mem_filter.mp (mem_filter.mp hy).1).2
    apply Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    by_contra h
    apply ne
    apply bonsai_descendants_injective hA
    rcases comp hA h with g|g
    · exact eq_of_subset_of_card_le g (cy.trans cx.symm).le
    · exact (eq_of_subset_of_card_le g (cx.trans cy.symm).le).symm
  have sub : (hits A T).biUnion (fun x => leaves A (D A x)) ⊆ leaves A T := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2 (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have b := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl (g:=fun _ => 1) (fun x hx =>
    tip hA (le_of_eq (mem_filter.mp (mem_filter.mp hx).1).2)),sum_const,smul_eq_mul,mul_one] at b
  exact b

private noncomputable def insideRows (A : Fin n → Fin n → Prop) (j : ℕ) (V : Finset (Fin n)) :=
  (heads A j).filter (fun x => D A x ⊆ V)
private def mark (i j : ℕ) : ℤ := if i = j then 1 else 0

private theorem count_one (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n))
    {r j : ℕ} (hj : j ≤ 2) (hr : 2 ≤ r) :
    (∑ T ∈ V.powersetCard r, if (leaves A T).card = 1 then ((insideRows A j T).card:ℤ) else 0) =
      ((insideRows A j V).card:ℤ) * (V.card - (leaves A V).card + 1 - j).choose (r-j) := by
  let H := insideRows A j V
  have aux (T) (ht : T ∈ V.powersetCard r) :
      (if (leaves A T).card = 1 then ((insideRows A j T).card:ℤ) else 0) =
      ∑ x ∈ H, if (leaves A T).card = 1 ∧ D A x ⊆ T then (1:ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : (leaves A T).card = 1
    · rw [if_pos h]
      congr 2
      ext x
      simp only [insideRows,H,mem_filter,h,true_and]
      exact ⟨fun z => ⟨⟨z.1,z.2.trans (mem_powersetCard.mp ht).1⟩,z.2⟩,
        fun z => ⟨z.1.1,z.2⟩⟩
    · simp [h]
  rw [sum_congr rfl aux,sum_comm]
  have term (x) (hx : x ∈ H) :
      (∑ T ∈ V.powersetCard r, if (leaves A T).card = 1 ∧ D A x ⊆ T then (1:ℤ) else 0) =
      ((V.card - (leaves A V).card + 1 - j).choose (r-j):ℤ) := by
    obtain ⟨he,sub⟩ := mem_filter.mp hx
    have cx : (D A x).card = j := (mem_filter.mp he).2
    have cl := tip hA (show (D A x).card ≤ 2 by omega)
    let W := V \ leaves A V ∪ leaves A (D A x)
    have wv : W ⊆ V := union_subset sdiff_subset ((filter_subset _ _).trans sub)
    have inc (T : Finset (Fin n)) (h : T ⊆ V) (hs : D A x ⊆ T) :
        (leaves A T).card = 1 ↔ T ⊆ W := by
      have l : leaves A (D A x) ⊆ leaves A T := filter_subset_filter _ hs
      constructor
      · intro a y hy
        have e := eq_of_subset_of_card_le l (by omega)
        by_cases b : y ∈ leaves A V
        · exact mem_union_right _ (e.symm ▸ (mem_filter.mpr ⟨hy,(mem_filter.mp b).2⟩ : y ∈ leaves A T))
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h hy,b⟩)
      · intro a
        have le : leaves A T ⊆ leaves A (D A x) := by
          intro y hy
          rcases mem_union.mp (a (mem_filter.mp hy).1) with g|g
          · exact False.elim ((mem_sdiff.mp g).2
              (mem_filter.mpr ⟨h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩))
          · exact g
        rwa [Subset.antisymm le l]
    have wx : D A x ⊆ W := (inc _ sub Subset.rfl).mp cl
    have eq : ((V.powersetCard r).filter fun T => (leaves A T).card = 1 ∧ D A x ⊆ T) =
        ((W.powersetCard r).filter fun T => D A x ⊆ T) := by
      ext T
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨⟨(inc _ h.1.1 h.2.2).mp h.2.1,h.1.2⟩,h.2.2⟩,
        fun h => ⟨⟨h.1.1.trans wv,h.1.2⟩,(inc _ (h.1.1.trans wv) h.2).mpr h.1.1,h.2⟩⟩
    have cw : W.card = V.card - (leaves A V).card + 1 := by
      have d : Disjoint (V \ leaves A V) (leaves A (D A x)) :=
        Disjoint.mono_right (filter_subset_filter _ sub) disjoint_sdiff_self_left
      unfold W
      rw [card_union_of_disjoint d,card_sdiff_of_subset (filter_subset _ _),cl]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq,card_filter_powersetCard_subset _ _ _ wx
      (by omega),cw,cx]
  rw [sum_congr rfl term,sum_const,nsmul_eq_mul]

private theorem avoid (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n))
    (r : ℕ) (hk : 2 ≤ k) :
    (∑ T ∈ V.powersetCard r, mark 0 (below A k T).card) =
      ((V.card - (leaves A V).card).choose r:ℤ) := by
  have eq : ((V.powersetCard r).filter fun T => 0 = (below A k T).card) =
      (V \ leaves A V).powersetCard r := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨s,c⟩,e⟩
      refine ⟨?_,c⟩
      intro y hy
      refine mem_sdiff.mpr ⟨s hy,fun a => ?_⟩
      have h := (mem_filter.mp a).2
      have z : 0 < (below A k T).card := card_pos.mpr ⟨y,mem_filter.mpr
        ⟨mem_univ _,by omega,by rw [one hA h]; simpa using hy⟩⟩
      omega
    · rintro ⟨s,c⟩
      refine ⟨⟨s.trans sdiff_subset,c⟩,Eq.symm (card_eq_zero.mpr ?_)⟩
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨y,hy⟩ := card_pos.mp (leaf hA x)
      have z := mem_sdiff.mp (s ((mem_filter.mp hx).2.2 (mem_filter.mp hy).1))
      exact z.2 (mem_filter.mpr ⟨z.1,(mem_filter.mp hy).2⟩)
  unfold mark
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_sdiff_of_subset
    (filter_subset _ _)]

private theorem first_two (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n))
    {r : ℕ} (hr : 2 ≤ r) :
    (∑ T ∈ V.powersetCard r, mark 0 (below A 3 T).card) =
      ((V.card - (leaves A V).card).choose r:ℤ) ∧
    (∑ T ∈ V.powersetCard r, mark 1 (below A 3 T).card) =
      ((leaves A V).card:ℤ) * (V.card - (leaves A V).card).choose (r-1) -
      ((hits A V).card:ℤ) * (V.card - (leaves A V).card - 1).choose (r-2) := by
  refine ⟨avoid hA V r (by decide : 2 ≤ 3),?_⟩
  · have l (T) : insideRows A 1 T = leaves A T := by
      ext x
      simp only [insideRows,heads,leaves,mem_filter,mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.2 (self hA _),h.1⟩
      · exact fun h => ⟨h.2,by rw [one hA h.2]; simpa using h.1⟩
    have e (T : Finset (Fin n)) :
        mark 1 (below A 3 T).card =
        (if (leaves A T).card = 1 then ((insideRows A 1 T).card:ℤ) else 0) -
        (if (leaves A T).card = 1 then ((insideRows A 2 T).card:ℤ) else 0) := by
      rw [l,low hA]
      have b := hit_bound hA T
      change (if 1 = (leaves A T).card + (hits A T).card then (1:ℤ) else 0) =
        _ - (if (leaves A T).card = 1 then ((hits A T).card:ℤ) else 0)
      split_ifs <;> omega
    simp_rw [e]
    rw [sum_sub_distrib,count_one hA V (by decide : 1 ≤ 2) hr,
      count_one hA V (by decide : 2 ≤ 2) hr,l,Nat.add_sub_cancel,
      show V.card - (leaves A V).card + 1 - 2 = V.card - (leaves A V).card - 1 by omega]
    rfl


private theorem move (U : Finset (Fin n)) (hu : U.card ≤ k)
    (f : Finset (Fin n) → ℤ) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, if U ⊆ T then f T else 0) =
    ∑ Y ∈ Uᶜ.powersetCard (k-U.card), f (Y ∪ U) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun Y _ => Y ∪ U) (fun T _ => T \ U) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro Y h
    obtain ⟨a,b⟩ := mem_powersetCard.mp h
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,subset_union_right⟩
    rw [card_union_of_disjoint (subset_compl_iff_disjoint_right.mp a),b]
    omega
  · intro T h
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · exact fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
    · rw [card_sdiff_of_subset b,(mem_powersetCard.mp a).2]
  · intro Y h
    exact union_sdiff_cancel_right (subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp h).1)
  · intro T h
    exact sdiff_union_of_subset (mem_filter.mp h).2

private theorem shift (hA : is_bonsai_ancestor_order A) {x : Fin n}
    (cx : (D A x).card = k) {Y : Finset (Fin n)} (hy : Y ⊆ (D A x)ᶜ) :
    (below A k (Y ∪ D A x)).card = k-1 + (below A k Y).card := by
  have eq : below A k (Y ∪ D A x) = (D A x).erase x ∪ below A k Y := by
    refine Subset.antisymm ?_ (union_subset (inside hA subset_union_right cx.le) ?_)
    · intro y h
      obtain ⟨cy,s⟩ := (mem_filter.mp h).2
      by_cases d : Disjoint (D A y) (D A x)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,cy,fun z hz =>
          (mem_union.mp (s hz)).resolve_right (disjoint_left.mp d hz)⟩)
      · rcases comp hA d with a|a
        · exact mem_union_left _ (mem_erase.mpr ⟨by rintro rfl; omega,a (self hA y)⟩)
        · have z : (D A x).card ≤ (D A y).card := card_le_card a; omega
    · intro y h
      obtain ⟨cy,s⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,cy,s.trans subset_union_left⟩
  have d : Disjoint ((D A x).erase x) (below A k Y) := by
    rw [disjoint_left]
    exact fun y a b => mem_compl.mp (hy ((mem_filter.mp b).2.2 (self hA y))) (mem_erase.mp a).2
  rw [eq,card_union_of_disjoint d,card_erase_of_mem (self hA x),cx]

private theorem vanished {i j : ℕ} (hi : i ≤ 3) (hj : 4 ≤ j) : mark i j = 0 :=
  if_neg (by omega)

private theorem step_point (hA : is_bonsai_ancestor_order A) (T : Finset (Fin n))
    {i j : ℕ} (hi : i ≤ 3) (hj : 3 ≤ j) :
    mark i (below A (j+1) T).card - mark i (below A j T).card =
      ∑ x ∈ heads A j, if D A x ⊆ T then
        mark i ((below A j T).card + 1) - mark i (below A j T).card else 0 := by
  have sub : below A j T ⊆ below A (j+1) T := by
    intro x h
    obtain ⟨c,s⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,by omega,s⟩
  by_cases high : 4 ≤ (below A j T).card
  · rw [vanished hi (high.trans (card_le_card sub)),vanished hi high,vanished hi (by omega :
      4 ≤ (below A j T).card+1)]
    simp
  by_cases ex : ∃ x ∈ heads A j, D A x ⊆ T
  · obtain ⟨x,hx,h⟩ := ex
    have cx : (D A x).card = j := (mem_filter.mp hx).2
    have uniq (y) (cy : (D A y).card = j) (sy : D A y ⊆ T) : y = x := by
      by_contra ne
      have d : Disjoint (D A y) (D A x) := by
        by_contra nd
        apply ne
        apply bonsai_descendants_injective hA
        rcases comp hA nd with z|z
        · exact eq_of_subset_of_card_le z (cx.trans cy.symm).le
        · exact (eq_of_subset_of_card_le z (cy.trans cx.symm).le).symm
      have b := card_le_card (union_subset (inside hA sy cy.le) (inside hA h cx.le))
      rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) (erase_subset _ _) d),
        card_erase_of_mem (self hA y),card_erase_of_mem (self hA x)] at b
      omega
    have eq : below A (j+1) T = insert x (below A j T) := by
      apply Subset.antisymm _ (insert_subset (mem_filter.mpr ⟨mem_univ _,by omega,h⟩) sub)
      intro y hy
      obtain ⟨cy,sy⟩ := (mem_filter.mp hy).2
      by_cases c : (D A y).card = j
      · exact mem_insert.mpr (Or.inl (uniq y c sy))
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,by omega,sy⟩))
    have ne : x ∉ below A j T := fun a => (mem_filter.mp a).2.1.ne cx
    rw [sum_eq_single_of_mem x hx,if_pos h,eq,card_insert_of_notMem ne]
    exact fun y hy n => if_neg (fun s => n (uniq y (mem_filter.mp hy).2 s))
  · push Not at ex
    have eq : below A (j+1) T = below A j T := by
      refine Subset.antisymm ?_ sub
      intro y hy
      obtain ⟨cy,sy⟩ := (mem_filter.mp hy).2
      have ne : (D A y).card ≠ j := fun e => ex y (mem_filter.mpr ⟨mem_univ _,e⟩) sy
      exact mem_filter.mpr ⟨mem_univ _,by omega,sy⟩
    rw [eq,sub_self,sum_eq_zero (fun x hx => if_neg (ex x hx))]


private noncomputable def total (A : Fin n → Fin n → Prop) (k i j : ℕ) :=
  ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, mark i (below A j T).card

private noncomputable def part (A : Fin n → Fin n → Prop) (k i j : ℕ) (V : Finset (Fin n)) :=
  ∑ Y ∈ V.powersetCard (k-j),
    (mark i (j + (below A j Y).card) - mark i (j-1 + (below A j Y).card))

private theorem step (hA : is_bonsai_ancestor_order A) {i j : ℕ}
    (hi : i ≤ 3) (hj : 3 ≤ j) (hk : j ≤ k) :
    total A k i (j+1) - total A k i j =
      ∑ x ∈ heads A j, part A k i j (D A x)ᶜ := by
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [step_point hA _ hi hj]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  have cx : (D A x).card = j := (mem_filter.mp hx).2
  rw [move _ (cx.le.trans hk),cx]
  refine sum_congr rfl ?_
  intro Y hy
  rw [shift hA cx (mem_powersetCard.mp hy).1,
    show j-1 + (below A j Y).card + 1 = j + (below A j Y).card by omega]

private theorem common {i : ℕ} (k : ℕ) (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (D A x).card < 3 ∨ (D B (e x)).card < 3 →
        ∀ y, A x y ↔ B (e x) (e y)) :
    bonsai_fringe_count A 1 = bonsai_fringe_count B 1 ∧
    bonsai_fringe_count A 2 = bonsai_fringe_count B 2 ∧ total A k i 3 = total B k i 3 := by
  have aux (x : Fin n) :
      (D A x).map e.toEmbedding = D B (e x) ∨
      (3 ≤ (D A x).card ∧ 3 ≤ (D B (e x)).card) := by
    by_cases hh : 3 ≤ (D A x).card ∧ 3 ≤ (D B (e x)).card
    · exact Or.inr hh
    left
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e.toEmbedding z ∈ _ ↔ _
    rw [mem_map',bonsai_descendants_mem,bonsai_descendants_mem]
    exact hsmall x (by omega) z
  have count (i : ℕ) (hi : i ≤ 2) : bonsai_fringe_count A i = bonsai_fringe_count B i := by
    apply card_equiv e
    intro x
    change x ∈ heads A i ↔ e x ∈ heads B i
    simp only [heads,mem_filter,mem_univ,true_and]
    rcases aux x with h|h
    · rw [← h,card_map]
    · omega
  refine ⟨count 1 (by decide),count 2 (by decide),?_⟩
  unfold total
  have hF : (univ : Finset (Fin n)).powersetCard k =
      (univ.powersetCard k).map (mapEmbedding e.toEmbedding).toEmbedding := by
    rw [← powersetCard_map,map_univ_equiv]
  conv_rhs => rw [hF,sum_map]
  apply sum_congr rfl
  intro S _
  have ca : (below A 3 S).card = (below B 3 (S.map e.toEmbedding)).card := by
    apply card_equiv e
    intro x
    simp only [below,mem_filter,mem_univ,true_and]
    rcases aux x with h|h
    · rw [← h,card_map,map_subset_map]
    · simp [not_lt_of_ge h.1,not_lt_of_ge h.2]
  rw [ca]
  rfl

private def zeroCount (n l j s r : ℕ) : ℤ :=
  ((n-j-(l-s)).choose r:ℤ)
private def smallCount (n l d s k i : ℕ) : ℤ :=
  mark i 2 * zeroCount n l 3 s (k-3) + mark i 3 *
    (((l-s:ℕ):ℤ)*(n-3-(l-s)).choose (k-3-1) -
     ((d+s-2:ℕ):ℤ)*(n-3-(l-s)-1).choose (k-3-2))

private theorem low_shift {i a : ℕ} (hi : i ≤ 3) :
    mark i (2+a) = mark i 2 * mark 0 a + mark i 3 * mark 1 a ∧
    mark i (3+a) = mark i 3 * mark 0 a := by
  unfold mark
  constructor <;> split_ifs <;> first | norm_num; done | omega

private theorem small_sum (hA : is_bonsai_ancestor_order A) {i s : ℕ} (hi : i ≤ 3)
    (hk : 5 ≤ k) {V : Finset (Fin n)} (cv : V.card = n-3)
    (hl : (leaves A V).card + s = bonsai_fringe_count A 1)
    (hd : (hits A V).card + 2 = bonsai_fringe_count A 2 + s) :
    (∑ Y ∈ V.powersetCard (k-3), mark i (2+(below A 3 Y).card)) =
      smallCount n (bonsai_fringe_count A 1) (bonsai_fringe_count A 2) s k i := by
  have z := first_two hA V (show 2 ≤ k-3 by omega)
  simp_rw [(low_shift hi).1]
  rw [sum_add_distrib,← mul_sum,← mul_sum,z.1,z.2,cv,
    show (leaves A V).card = bonsai_fringe_count A 1 - s by omega,
    show (hits A V).card = bonsai_fringe_count A 2 + s - 2 by omega]
  rfl

private theorem third (hA : is_bonsai_ancestor_order A) {i : ℕ} (hi : i ≤ 3)
    (hk : 5 ≤ k) :
    let f := fun s => mark i 3 * zeroCount n (bonsai_fringe_count A 1) 3 s (k-3) -
      smallCount n (bonsai_fringe_count A 1) (bonsai_fringe_count A 2) s k i
    total A k i 4 - total A k i 3 =
      (bonsai_fringe_count A 3:ℤ)*(2*f 1 - f 2) +
        (bonsai_fringe_leaf_total A 3:ℤ)*(f 2 - f 1) := by
  intro f
  rw [step hA hi (by decide : 3 ≤ 3) (by omega)]
  have term (x) (hx : x ∈ heads A 3) : part A k i 3 (D A x)ᶜ =
      (2*f 1 - f 2) + ((leaves A (D A x)).card:ℤ)*(f 2 - f 1) := by
    let V := (D A x)ᶜ
    have cx : (D A x).card = 3 := (mem_filter.mp hx).2
    have cv : V.card = n-3 := by unfold V; rw [card_compl,Fintype.card_fin,cx]
    have pk : (leaves A (D A x)).card + (hits A (D A x)).card = 2 := by
      refine peel hA (self hA x) cx.ge ?_ cx
      intro y hy hne
      have sub := nested hA hy
      intro z hz
      refine mem_erase.mpr ⟨?_,sub hz⟩
      rintro rfl
      exact hne (hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp hz)
        ((bonsai_descendants_mem _ _ _).mp hy))
    have hl := leaf_partition A (D A x)
    have hd := two_partition hA cx.ge
    have h : (hits A V).card + 2 = bonsai_fringe_count A 2 + (leaves A (D A x)).card :=
      by unfold V; omega
    have e : part A k i 3 V = f (leaves A (D A x)).card := by
      unfold part
      rw [sum_sub_distrib,small_sum hA hi hk cv hl h]
      simp_rw [(low_shift hi).2]
      rw [← mul_sum,avoid hA V _ (by decide : 2 ≤ 3),cv,
        show (leaves A V).card = bonsai_fringe_count A 1 - (leaves A (D A x)).card by
          unfold V; omega]
      rfl
    have l := leaf hA x
    rw [e]
    rcases (show (leaves A (D A x)).card = 1 ∨ (leaves A (D A x)).card = 2 by omega) with a|a <;>
      rw [a] <;> push_cast <;> ring
  rw [sum_congr rfl term,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,
    bonsai_fringe_leaf_total,Nat.cast_sum]
  rfl

private theorem fourth (hA : is_bonsai_ancestor_order A) {i : ℕ} (hi : i ≤ 3)
    (hk : 5 ≤ k) :
    total A k i 5 - total A k i 4 =
      -(mark i 3 * ∑ x ∈ heads A 4,
        zeroCount n (bonsai_fringe_count A 1) 4 (leaves A (D A x)).card (k-4)) := by
  rw [step hA hi (by decide : 3 ≤ 4) (by omega),mul_sum,← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro x hx
  have cx : (D A x).card = 4 := (mem_filter.mp hx).2
  have hl := leaf_partition A (D A x)
  have lem (a : ℕ) : mark i (4+a) - mark i (4-1+a) = -(mark i 3 * mark 0 a) := by
    rw [vanished hi (by omega : 4 ≤ 4+a),zero_sub]
    exact congrArg Neg.neg (low_shift hi).2
  unfold part
  simp_rw [lem]
  rw [sum_neg_distrib,← mul_sum,avoid hA _ _ (by decide : 2 ≤ 4),card_compl,Fintype.card_fin,cx,
    show (leaves A (D A x)ᶜ).card = bonsai_fringe_count A 1 - (leaves A (D A x)).card by omega]
  rfl


private theorem huge (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (mx : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    {p : Fin n} (hp : heads A (n-3) = {p}) {r : Fin n} (hr : ∀ x, A r x)
    (T : Finset (Fin n)) (ct : T.card ≤ 6) (cm : (missing A T).card ≤ 3) :
    univ.filter (fun x => (D A x)ᶜ ⊆ T) =
    insert r (if (D A p)ᶜ ⊆ T then ({p}:Finset _) else ∅) := by
  have ur : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
  have bound (x) (a : x ≠ r) (b : x ≠ p) : (D A x).card ≤ n-6 := by
    rcases mx x ((proper hA hr x).mpr a) with g|g
    · exact False.elim (b (mem_singleton.mp (hp ▸ (mem_filter.mpr ⟨mem_univ _,g⟩ :
        x ∈ heads A (n-3)))))
    · exact g
  have aux (x) (s : (D A x)ᶜ ⊆ T) (a : x ≠ r) (b : x ≠ p) : False := by
    have lo := card_le_card s
    rw [card_compl,Fintype.card_fin] at lo
    have hi := bound x a b
    have sub : (D A x)ᶜ ⊆ insert r (insert p (missing A T)) := by
      intro y hy
      by_cases e : y = r
      · simp [e]
      by_cases f : y = p
      · simp [f]
      have cy := bound y e f
      have d : Disjoint (D A y) (D A x) := by
        by_contra g
        apply mem_compl.mp hy
        rcases comp hA g with u|u
        · exact u (self hA y)
        · have eq : D A x = D A y := eq_of_subset_of_card_le u (by omega)
          rw [eq]
          exact self hA y
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
        (mem_filter.mpr ⟨mem_univ _,(subset_compl_iff_disjoint_right.mpr d).trans s⟩))))
    have h := card_le_card sub
    rw [card_compl,Fintype.card_fin] at h
    have := card_insert_le r (insert p (missing A T))
    have := card_insert_le p (missing A T)
    omega
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_insert]
  by_cases a : x = r
  · simp [a,ur]
  by_cases b : x = p
  · subst x
    split_ifs <;> simp_all only [mem_singleton,notMem_empty,or_false,false_or,iff_self]
  · split_ifs <;> simp [a,b,show ¬ (D A x)ᶜ ⊆ T from fun s => aux x s a b]

private theorem row (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (mx : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    {p : Fin n} (hp : heads A (n-3) = {p}) {i : ℕ} (hi : i ≤ 3)
    (_hk : 5 ≤ k) (hk' : k ≤ 6) :
    (bonsai_hook_row A (n-k)).coeff i =
    total A k i 5 + ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
      if (D A p)ᶜ ⊆ T then mark i (missing A T).card else 0 := by
  classical
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have cp : (D A p).card = n-3 := (mem_filter.mp (show p ∈ heads A (n-3) by rw [hp]; simp)).2
  have pr := (proper hA hr p).mp (by omega)
  rw [bonsai_hook_row,Polynomial.finsetSum_coeff,total,← sum_add_distrib]
  refine sum_bij' (fun S _ => Sᶜ) (fun T _ => Tᶜ) ?_ ?_ (fun S _ => compl_compl S)
    (fun T _ => compl_compl T) ?_
  · intro S hs
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hs).2]; omega⟩
  · intro T ht
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp ht).2]⟩
  intro S hs
  have ct : (Sᶜ).card = k := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hs).2]; omega
  have hit : univ.filter (fun x => ∀ y ∈ S, A x y) = univ.filter (fun x => (D A x)ᶜ ⊆ Sᶜ) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,compl_subset_compl]
    exact ⟨fun h y hy => (bonsai_descendants_mem _ _ _).mpr (h y hy),
      fun h y hy => (bonsai_descendants_mem _ _ _).mp (h hy)⟩
  have mis : univ.filter (fun x => ∀ y ∈ S, ¬ A x y) = missing A Sᶜ := by
    ext x
    simp only [missing,mem_filter,mem_univ,true_and]
    exact ⟨fun h y hy => mem_compl.mpr (fun a => h y a ((bonsai_descendants_mem _ _ _).mp hy)),
      fun h y hy a => mem_compl.mp (h ((bonsai_descendants_mem _ _ _).mpr a)) hy⟩
  have tr : mark i (below A 5 Sᶜ).card = mark i (missing A Sᶜ).card := by
    rcases trunc hA Sᶜ 5 with t|t
    · rw [t]
    have sub : below A 5 Sᶜ ⊆ missing A Sᶜ :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
    rw [vanished hi t,vanished hi (t.trans (card_le_card sub))]
  rw [Polynomial.coeff_C_mul_X_pow,tr]
  trans (if i = (missing A Sᶜ).card then
    ((univ.filter (fun x => (D A x)ᶜ ⊆ Sᶜ)).card:ℤ) else 0)
  · refine if_congr ?_ ?_ rfl
    · rw [← mis]
      refine iff_of_eq (congrArg (fun X : Finset (Fin n) => i = X.card) ?_)
      ext x
      simp only [mem_filter]
    · rw [← hit]
      congr 3
  by_cases a : i = (missing A Sᶜ).card
  · rw [if_pos a,huge hA hn mx hp hr Sᶜ (by omega) (by omega)]
    by_cases h : (D A p)ᶜ ⊆ Sᶜ <;> simp [h,mark,a,Ne.symm pr]
  · simp [a,mark]

private theorem outer (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (mx : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    {p : Fin n} (cp : (D A p).card = n-3) {r : Fin n} (hr : ∀ x, A r x)
    (Y : Finset (Fin n)) (hy : Y ⊆ D A p) (cy : Y.card ≤ 3) :
    (missing A (Y ∪ (D A p)ᶜ)).card = 2 + (missing A Y).card := by
  have ur : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
  have rp : r ∈ (D A p)ᶜ := mem_compl.mpr (excludes hA hr (by omega))
  have cv : ((D A p)ᶜ).card = 3 := by rw [card_compl,Fintype.card_fin,cp]; omega
  have hmax : ∀ x, (D A x).card < n → (D A x).card ≤ n-3 :=
    fun x h => (mx x h).elim Eq.le (fun t => by omega)
  have eq : missing A (Y ∪ (D A p)ᶜ) = ((D A p)ᶜ.erase r) ∪ missing A Y := by
    ext x
    simp only [missing,mem_filter,mem_univ,true_and,mem_union,mem_erase]
    constructor
    · intro h
      by_cases g : x ∈ D A p
      · exact Or.inr (fun y hx => (mem_union.mp (h hx)).resolve_right
          (fun ne => mem_compl.mp ne (nested hA g hx)))
      · refine Or.inl ⟨?_,mem_compl.mpr g⟩
        rintro rfl
        have b := (card_le_card h).trans (card_union_le _ _)
        rw [ur,card_univ,Fintype.card_fin] at b
        omega
    · rintro (⟨ne,z⟩|z)
      · exact ((outside_row hA hmax hr cp z ne).trans (erase_subset _ _)).trans subset_union_right
      · exact z.trans subset_union_left
  have d : Disjoint ((D A p)ᶜ.erase r) (missing A Y) := by
    rw [disjoint_left]
    exact fun y a b => mem_compl.mp (mem_erase.mp a).2 (hy (miss_le hA Y b))
  rw [eq,card_union_of_disjoint d,card_erase_of_mem rp,cv]


private theorem outer_sum (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (mx : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    {p : Fin n} (hp : heads A (n-3) = {p}) {i : ℕ} (hi : i ≤ 3)
    (hk : 5 ≤ k) (hk' : k ≤ 6) :
    let s := ((bonsai_fringe_count A 1:ℤ) - bonsai_fringe_leaf_total A (n-3))
    let g := fun j => smallCount n (bonsai_fringe_count A 1) (bonsai_fringe_count A 2) j k i
    (bonsai_hook_row A (n-k)).coeff i = total A k i 5 + (2*g 1 - g 2) + s*(g 2-g 1) := by
  intro s g
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have cp : (D A p).card = n-3 := (mem_filter.mp (show p ∈ heads A (n-3) by rw [hp]; simp)).2
  have cr : (D A r).card = n := by
    have ur : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
    rw [ur,card_univ,Fintype.card_fin]
  have hmax : ∀ x, (D A x).card < n → (D A x).card ≤ n-3 :=
    fun x h => (mx x h).elim Eq.le (fun t => by omega)
  let V := (D A p)ᶜ
  have cv : V.card = 3 := by unfold V; rw [card_compl,Fintype.card_fin,cp]; omega
  have rv : r ∈ V := mem_compl.mpr (excludes hA hr (by omega))
  have pk : (leaves A V).card + (hits A V).card = 2 :=
    peel hA rv (by omega) (fun _ t ne => outside_row hA hmax hr cp t ne) cv
  have pos : 0 < (leaves A V).card := by
    have := hit_bound hA V
    omega
  have l := leaf_partition A (D A p)
  have b := two_partition hA (show 3 ≤ (D A p).card by omega)
  have ls : (leaves A (D A p)).card + (leaves A V).card = bonsai_fringe_count A 1 :=
    (add_comm _ _).trans l
  have ds : (hits A (D A p)).card + 2 = bonsai_fringe_count A 2 + (leaves A V).card := by
    unfold V at pk ⊢
    omega
  have ss : s = ((leaves A V).card:ℤ) := by
    have ee : bonsai_fringe_leaf_total A (n-3) = (leaves A (D A p)).card := by
      change (∑ x ∈ heads A (n-3), (leaves A (D A x)).card) = _
      rw [hp,sum_singleton]
    unfold s
    rw [ee,← ls]
    omega
  rw [row hA hn mx hp hi hk hk', move _ (show ((D A p)ᶜ).card ≤ k from cv.le.trans (by omega)),
    compl_compl,show ((D A p)ᶜ).card = 3 from cv,ss]
  have term (Y) (hy : Y ∈ (D A p).powersetCard (k-3)) :
      mark i (missing A (Y ∪ (D A p)ᶜ)).card = mark i (2+(below A 3 Y).card) := by
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hy
    rw [outer hA hn mx cp hr Y sub (by omega)]
    rcases trunc hA Y 3 with t|t
    · rw [t]
    have inc : below A 3 Y ⊆ missing A Y :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2⟩
    have := card_le_card inc
    rw [vanished hi (by omega : 4 ≤ 2+(missing A Y).card),
      vanished hi (by omega : 4 ≤ 2+(below A 3 Y).card)]
  rw [sum_congr rfl term,small_sum hA hi hk cp ls ds]
  rcases (show (leaves A V).card = 1 ∨ (leaves A V).card = 2 by omega) with h|h <;>
    rw [h] <;> unfold g <;> push_cast <;> ring

private noncomputable def paths (A : Fin n → Fin n → Prop) :=
  (univ.filter (fun x => (D A x).card = 4 ∧
    (leaves A (D A x)).card = 1)).card

private def slope (n l k : ℕ) : ℤ := if k = 5 then 1 else ((n-l-2:ℕ):ℤ)
private def bonus (k : ℕ) : ℤ := if k = 5 then 0 else 1

private theorem choose_step {l s : ℕ} (hn : 12 ≤ n)
    (hl : 2 ≤ n-l) (hl2 : 2 ≤ l) (hs : 1 ≤ s) (hs' : s ≤ 3)
    (h : s ≤ l) (hu : 4-s ≤ n-l) (hk : 5 ≤ k) (hk' : k ≤ 6) :
    zeroCount n l 4 s (k-4) = zeroCount n l 4 2 (k-4) +
      ((s:ℤ)-2) * slope n l k + (if s = 1 then (1:ℤ) else 0) * bonus k := by
  have e : n-4-(l-2) = n-l-2 := by omega
  unfold zeroCount slope bonus
  rw [e]
  interval_cases s
  · have a : n-l-2 = (n-4-(l-1))+1 := by omega
    rw [a]
    interval_cases k <;> norm_num [Nat.choose_succ_succ]
    ring
  · interval_cases k <;> norm_num [e]
  · have a : n-4-(l-3) = (n-l-2)+1 := by omega
    rw [a]
    interval_cases k <;> norm_num [Nat.choose_succ_succ] <;> ring


private theorem fourth_sum (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (hl : 2 ≤ n-bonsai_fringe_count A 1) (hl2 : 2 ≤ bonsai_fringe_count A 1)
    (hk : 5 ≤ k) (hk' : k ≤ 6) :
    let l := bonsai_fringe_count A 1
    (∑ x ∈ heads A 4, zeroCount n l 4 (leaves A (D A x)).card (k-4)) =
      (bonsai_fringe_count A 4:ℤ) * zeroCount n l 4 2 (k-4) +
      ((bonsai_fringe_leaf_total A 4:ℤ)-2*bonsai_fringe_count A 4)*slope n l k +
      (paths A:ℤ)*bonus k := by
  intro l
  let u (x) := (leaves A (D A x)).card
  let w (x) := if u x = 1 then (1:ℤ) else 0
  have eq (x) (hx : x ∈ heads A 4) : zeroCount n l 4 (u x) (k-4) =
      zeroCount n l 4 2 (k-4) + ((u x:ℤ)-2)*slope n l k + w x*bonus k := by
    have cx : (D A x).card = 4 := (mem_filter.mp hx).2
    have xn : x ∉ leaves A (D A x) := fun h => by have := (mem_filter.mp h).2; omega
    have b := card_le_card (insert_subset (self hA x)
      (filter_subset (fun y => (D A y).card = 1) (D A x)))
    change (insert x (leaves A (D A x))).card ≤ _ at b
    rw [card_insert_of_notMem xn,cx] at b
    have v := card_le_card (show leaves A (D A x)ᶜ ⊆ (D A x)ᶜ from filter_subset _ _)
    rw [card_compl,Fintype.card_fin,cx] at v
    have t := leaf_partition A (D A x)
    apply choose_step hn hl hl2 (leaf hA x) _ _ _ hk hk' <;> omega
  have pc : (∑ x ∈ heads A 4, w x) = (paths A:ℤ) := by
    unfold w u heads
    rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have fc : (∑ x ∈ heads A 4, (u x:ℤ)) = (bonsai_fringe_leaf_total A 4:ℤ) := by
    rw [bonsai_fringe_leaf_total,Nat.cast_sum]
  change (∑ x ∈ heads A 4, zeroCount n l 4 (u x) (k-4)) = _
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,pc,
    sum_sub_distrib,fc,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    show (heads A 4).card = bonsai_fringe_count A 4 from rfl]
  ring

private theorem bounds (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (mx : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    (ha : bonsai_fringe_count A (n-3) = 1) :
    2 ≤ n-bonsai_fringe_count A 1 ∧ 2 ≤ bonsai_fringe_count A 1 ∧
    4*bonsai_fringe_count A 4 ≤ n-4 := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (heads A (n-3)).card = 1 from ha)
  have cp : (D A p).card = n-3 := (mem_filter.mp (show p ∈ heads A (n-3) by rw [hp]; simp)).2
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have cr : (D A r).card = n := by
    have ur : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
    rw [ur,card_univ,Fintype.card_fin]
  have hmax : ∀ x, (D A x).card < n → (D A x).card ≤ n-3 :=
    fun x h => (mx x h).elim Eq.le (fun t => by omega)
  let V := (D A p)ᶜ
  have cv : V.card = 3 := by unfold V; rw [card_compl,Fintype.card_fin,cp]; omega
  have rv : r ∈ V := mem_compl.mpr (excludes hA hr (by omega))
  have pk : (leaves A V).card + (hits A V).card = 2 :=
    peel hA rv (by omega) (fun _ t ne => outside_row hA hmax hr cp t ne) cv
  have z := hit_bound hA V
  have q : (leaves A V).card + (leaves A (D A p)).card = bonsai_fringe_count A 1 :=
    leaf_partition A _
  have t := leaf hA p
  have xn : p ∉ leaves A (D A p) := fun h => by have := (mem_filter.mp h).2; omega
  have b := card_le_card (insert_subset (self hA p)
    (filter_subset (fun y => (D A y).card = 1) (D A p)))
  change (insert p (leaves A (D A p))).card ≤ _ at b
  rw [card_insert_of_notMem xn,cp] at b
  refine ⟨by omega,by omega,?_⟩
  exact pack hA (k:=3) (m:=n-4) (by omega) (by omega)
    (z:=p) (by omega) (by omega) (by omega)

private theorem differential (hA : is_bonsai_ancestor_order A) (hn : 12 ≤ n)
    (mx : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    (ha : bonsai_fringe_count A (n-3) = 1)
    {i : ℕ} (hi : i ≤ 3) (hk : 5 ≤ k) (hk' : k ≤ 6) :
    let l := bonsai_fringe_count A 1
    let g := fun j => smallCount n l (bonsai_fringe_count A 2) j k i
    let f := fun j => mark i 3 * zeroCount n l 3 j (k-3) - g j
    (bonsai_hook_row A (n-k)).coeff i =
      total A k i 3 + (bonsai_fringe_count A 3:ℤ)*(2*f 1 - f 2) +
      (bonsai_fringe_leaf_total A 3:ℤ)*(f 2 - f 1) +
      (2*g 1 - g 2) + ((l:ℤ)-bonsai_fringe_leaf_total A (n-3))*(g 2-g 1) -
      mark i 3 * ((bonsai_fringe_count A 4:ℤ) * zeroCount n l 4 2 (k-4) +
        ((bonsai_fringe_leaf_total A 4:ℤ)-2*bonsai_fringe_count A 4)*slope n l k +
        (paths A:ℤ)*bonus k) := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (heads A (n-3)).card = 1 from ha)
  obtain ⟨hl,hl2,_⟩ := bounds hA hn mx ha
  have h1 := outer_sum hA hn mx hp hi hk hk'
  have h2 := third hA hi hk
  have h3 := fourth hA hi hk
  have h4 := fourth_sum hA hn hl hl2 hk hk'
  dsimp only at h1 h2 h4 ⊢
  rw [h4] at h3
  linear_combination h1 + h2 + h3


private theorem pascal {l : ℕ} (hn : 12 ≤ n) (hl : 2 ≤ n-l) (hl2 : 2 ≤ l) (hk : 5 ≤ k) :
    zeroCount n l 3 2 (k-3) = zeroCount n l 3 1 (k-3) + zeroCount n l 4 2 (k-4) := by
  have a : n-3-(l-2) = (n-3-(l-1))+1 := by omega
  have b : n-4-(l-2) = n-3-(l-1) := by omega
  unfold zeroCount
  rw [a,b,show k-3 = (k-4)+1 by omega,Nat.choose_succ_succ,Nat.cast_add,add_comm]

private theorem comparison (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : 12 ≤ n)
    (ma : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    (mb : ∀ x, (D B x).card < n → (D B x).card = n-3 ∨ (D B x).card ≤ n-6)
    (ha : bonsai_fringe_count A (n-3) = 1) (hb : bonsai_fringe_count B (n-3) = 1)
    (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (D A x).card < 3 ∨ (D B (e x)).card < 3 →
      ∀ y, A x y ↔ B (e x) (e y))
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (h4 : bonsai_hook_moment A (n-4) = bonsai_hook_moment B (n-4))
    {i : ℕ} (hi : i ≤ 3) (hk : 5 ≤ k) (hk' : k ≤ 6) :
    (bonsai_hook_row A (n-k)).coeff i - (bonsai_hook_row B (n-k)).coeff i =
    -(mark i 3 * ((((bonsai_fringe_leaf_total A 4:ℤ)-bonsai_fringe_leaf_total B 4) -
      2*((bonsai_fringe_count A 4:ℤ)-bonsai_fringe_count B 4))*slope n (bonsai_fringe_count A 1) k +
      ((paths A:ℤ)-paths B)*bonus k)) := by
  have maxA : ∀ x, (D A x).card < n → (D A x).card ≤ n-4+1 :=
    fun x h => by rcases ma x h with t|t <;> omega
  have maxB : ∀ x, (D B x).card < n → (D B x).card ≤ n-4+1 :=
    fun x h => by rcases mb x h with t|t <;> omega
  have big : bonsai_fringe_count A (n-4+1) = bonsai_fringe_count B (n-4+1) := by
    rw [show n-4+1 = n-3 by omega,ha,hb]
  obtain ⟨_,_,hh⟩ := bonsai_hook_large_recovery hA hB (m:=n-4) (k:=3)
    (by omega) (by decide) (by omega) maxA maxB e hsmall hc big h4
  obtain ⟨u,v,_⟩ := hh rfl
  rw [show n-4+1 = n-3 by omega] at v
  obtain ⟨hl,hd,ht⟩ := common (i:=i) k e hsmall
  obtain ⟨l1,l2,_⟩ := bounds hA hn ma ha
  have z := pascal hn l1 l2 hk
  have a := differential hA hn ma ha hi hk hk'
  have b := differential hB hn mb hb hi hk hk'
  dsimp only at a b
  rw [← hl,← hd,← hc,← ht] at b
  rw [a,b,z]
  linear_combination
    -(mark i 3 * zeroCount n (bonsai_fringe_count A 1) 4 2 (k-4)) * u -
      (smallCount n (bonsai_fringe_count A 1) (bonsai_fringe_count A 2) 2 k i -
       smallCount n (bonsai_fringe_count A 1) (bonsai_fringe_count A 2) 1 k i) * v

private theorem conclude (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : 12 ≤ n)
    (ma : ∀ x, (D A x).card < n → (D A x).card = n-3 ∨ (D A x).card ≤ n-6)
    (mb : ∀ x, (D B x).card < n → (D B x).card = n-3 ∨ (D B x).card ≤ n-6)
    (ha : bonsai_fringe_count A (n-3) = 1) (hb : bonsai_fringe_count B (n-3) = 1)
    (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (D A x).card < 3 ∨ (D B (e x)).card < 3 →
      ∀ y, A x y ↔ B (e x) (e y))
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (h4 : bonsai_hook_moment A (n-4) = bonsai_hook_moment B (n-4))
    (h5 : bonsai_hook_moment A (n-5) = bonsai_hook_moment B (n-5))
    (h6 : bonsai_hook_moment A (n-6) = bonsai_hook_moment B (n-6)) :
    paths A = paths B := by
  have loweq (k : ℕ) (hk : 5 ≤ k) (hk' : k ≤ 6) (i : ℕ) (hi : i < 3) :
      (bonsai_hook_row A (n-k)).coeff i = (bonsai_hook_row B (n-k)).coeff i := by
    have t := comparison hA hB hn ma mb ha hb e hsmall hc h4 hi.le hk hk'
    rw [show mark i 3 = 0 from if_neg hi.ne,zero_mul,neg_zero] at t
    exact sub_eq_zero.mp t
  have lim : ∀ i : ℕ, 0 < i → i ≤ n-(n-5)-3 → i ∣ 2 := by
    intro i lo hi
    have hu : i ≤ 2 := by omega
    interval_cases i <;> decide
  have div := bonsai_hook_row_congruence hA hB (j:=3) (m:=n-5)
    (by omega) (by omega) (by omega) lim h5 (loweq 5 le_rfl (by decide))
  rw [comparison hA hB hn ma mb ha hb e hsmall hc h4 (i:=3) le_rfl (k:=5) le_rfl (by decide)] at div
  norm_num [mark,slope,bonus] at div
  have bal : (bonsai_fringe_leaf_total A 4:ℤ) - bonsai_fringe_leaf_total B 4 =
      2 * ((bonsai_fringe_count A 4:ℤ) - bonsai_fringe_count B 4) := by
    have xa := (bounds hA hn ma ha).2.2
    have xb := (bounds hB hn mb hb).2.2
    have pa := leaf_bounds hA (k:=4) (by decide)
    have pb := leaf_bounds hB (k:=4) (by decide)
    by_contra bad
    rcases lt_trichotomy ((bonsai_fringe_leaf_total A 4:ℤ)-bonsai_fringe_leaf_total B 4)
        (2*((bonsai_fringe_count A 4:ℤ)-bonsai_fringe_count B 4)) with h|h|h
    · have := Int.le_of_dvd (by omega) div
      omega
    · exact bad h
    · have := Int.le_of_dvd (by omega) (dvd_neg.mpr div)
      omega
  apply bonsai_terminal_four_of_row hn hA hB bal h6 (loweq 6 (by decide) le_rfl)
  have w := comparison hA hB hn ma mb ha hb e hsmall hc h4 (i:=3) le_rfl (k:=6) (by decide) le_rfl
  rw [bal,sub_self] at w
  simp [mark,bonus] at w
  change (paths A:ℤ) - paths B = _
  omega

end BonsaiLowRows

theorem bonsai_side_terminal_four {n : ℕ} (hn : 12 ≤ n)
    {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (ma : ∀ x, (bonsai_descendants A x).card < n →
      (bonsai_descendants A x).card = n-3 ∨ (bonsai_descendants A x).card ≤ n-6)
    (mb : ∀ x, (bonsai_descendants B x).card < n →
      (bonsai_descendants B x).card = n-3 ∨ (bonsai_descendants B x).card ≤ n-6)
    (ha : bonsai_fringe_count A (n-3) = 1) (hb : bonsai_fringe_count B (n-3) = 1)
    (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (bonsai_descendants A x).card < 3 ∨ (bonsai_descendants B (e x)).card < 3 →
      ∀ y, A x y ↔ B (e x) (e y))
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (h4 : bonsai_hook_moment A (n-4) = bonsai_hook_moment B (n-4))
    (h5 : bonsai_hook_moment A (n-5) = bonsai_hook_moment B (n-5))
    (h6 : bonsai_hook_moment A (n-6) = bonsai_hook_moment B (n-6)) :
    let p := fun R : Fin n → Fin n → Prop =>
      (Finset.univ.filter (fun x => (bonsai_descendants R x).card = 4 ∧
        ((bonsai_descendants R x).filter (fun y => (bonsai_descendants R y).card = 1)).card = 1)).card
    p A = p B := by
  exact BonsaiLowRows.conclude hA hB hn ma mb ha hb e hsmall hc h4 h5 h6
