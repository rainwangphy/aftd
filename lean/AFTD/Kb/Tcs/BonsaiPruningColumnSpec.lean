import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPruningColumn
import AFTD.Kb.Tcs.BonsaiHookExcessBound
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# bonsai_pruning_column_spec

Topic: combinatorics   Node: 945bf6d85de8

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Explicit version of bonsai_hook_column_expansion for evaluating the column at −1. Experiments 66035 and 66051.

For an ancestor order with the given excess bound e through deficit k<n, its pruning column for j missed vertices has degree at most 2j+e. Multiplication by (1+X) to the power max(0,n−j−L−e), where L is the number of leaves, gives exactly the raw hook coefficients at j through deficit k.
-/

namespace BonsaiColumns
open Finset Polynomial
open scoped Classical
noncomputable section
variable {n k j e : ℕ} {A : Fin n → Fin n → Prop}
private abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private abbrev leaves (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun x => (D A x).card = 1
private def hull (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  univ.filter fun y => ∃ z ∈ S, A y z
private def tips (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  U.filter fun y => ∀ z ∈ U, A y z → y = z
private def strict (A : Fin n → Fin n → Prop) (x : Fin n) :=
  (D (fun y z => A z y) x).erase x

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem has_tip (hA : is_bonsai_ancestor_order A)
    {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) :
    ∃ y ∈ tips A U, A x y := by
  obtain ⟨y,hy,hh⟩ := exists_min_image (U ∩ D A x) (fun z => (D A z).card)
    ⟨x,mem_inter.mpr ⟨hx,self hA _⟩⟩
  obtain ⟨hu,hd⟩ := mem_inter.mp hy
  refine ⟨y,mem_filter.mpr ⟨hu,?_⟩,(bonsai_descendants_mem _ _ _).mp hd⟩
  intro z hz hyz
  apply bonsai_descendants_injective hA
  symm
  exact eq_of_subset_of_card_le (bonsai_descendants_nested hA hyz)
    (hh z (mem_inter.mpr ⟨hz,bonsai_descendants_nested hA
      ((bonsai_descendants_mem _ _ _).mp hd) ((bonsai_descendants_mem _ _ _).mpr hyz)⟩))

private theorem leaf_below (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    ∃ y ∈ leaves A (D A x), A x y := by
  obtain ⟨y,hy,hxy⟩ := has_tip hA (mem_univ x)
  have one : D A y = {y} := by
    ext z
    rw [mem_singleton]
    constructor
    · intro h
      exact ((mem_filter.mp hy).2 z (mem_univ _) ((bonsai_descendants_mem _ _ _).mp h)).symm
    · rintro rfl; exact self hA _
  exact ⟨y,mem_filter.mpr ⟨(bonsai_descendants_mem _ _ _).mpr hxy,by rw [one,card_singleton]⟩,hxy⟩

private theorem tip_max (hA : is_bonsai_ancestor_order A) {U : Finset (Fin n)}
    {x : Fin n} (hx : tips A U ⊆ D A x) :
    (tips A U).card ≤ (leaves A (D A x)).card := by
  choose f hf h using leaf_below hA
  apply card_le_card_of_injOn f
  · intro y hy
    exact mem_filter.mpr ⟨bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp
      (hx hy)) (mem_filter.mp (hf y)).1,(mem_filter.mp (hf y)).2⟩
  · intro y hy z hz he
    have hyz := h y
    rw [he] at hyz
    rcases hA.2.2.2.2 y z (f z) hyz (h z) with u|u
    · exact (mem_filter.mp hy).2 _ (mem_filter.mp hz).1 u
    · exact ((mem_filter.mp hz).2 _ (mem_filter.mp hy).1 u).symm

private theorem tip_min (hA : is_bonsai_ancestor_order A) {U : Finset (Fin n)}
    (hu : n - U.card = j) :
    bonsai_fringe_count A 1 ≤ (tips A U).card + j := by
  have incl : leaves A univ ⊆ tips A U ∪ Uᶜ := by
    intro x hx
    by_cases h : x ∈ U
    · refine mem_union.mpr (.inl (mem_filter.mpr ⟨h,?_⟩))
      intro z _ hz
      have he : {x} = D A x := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (self hA x)) (by rw [card_singleton,(mem_filter.mp hx).2])
      have hmem : z ∈ D A x := (bonsai_descendants_mem _ _ _).mpr hz
      rw [← he,mem_singleton] at hmem
      exact hmem.symm
    · exact mem_union.mpr (.inr (mem_compl.mpr h))
  have c := (card_le_card incl).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin,hu] at c
  exact c

private theorem sub_hull (hA : is_bonsai_ancestor_order A) (S : Finset (Fin n)) :
    S ⊆ hull A S := fun x hx => mem_filter.mpr ⟨mem_univ _,x,hx,hA.1 _⟩

private theorem hull_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    hull A S ⊆ hull A T := by
  intro x hx
  obtain ⟨_,z,hz,hxz⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,z,h hz,hxz⟩

private theorem tips_sub (hA : is_bonsai_ancestor_order A) (S : Finset (Fin n)) :
    tips A (hull A S) ⊆ S := by
  intro x hx
  obtain ⟨h,g⟩ := mem_filter.mp hx
  obtain ⟨_,z,hz,hxz⟩ := mem_filter.mp h
  rw [g _ (sub_hull hA S hz) hxz]
  exact hz

private theorem hull_eq (hA : is_bonsai_ancestor_order A)
    {S T : Finset (Fin n)} (hl : tips A (hull A S) ⊆ T) (hu : T ⊆ hull A S) :
    hull A T = hull A S := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨_,y,hy,hxy⟩ := mem_filter.mp hx
    obtain ⟨_,z,hz,hyz⟩ := mem_filter.mp (hu hy)
    exact mem_filter.mpr ⟨mem_univ _,z,hz,hA.2.2.1 _ _ _ hxy hyz⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := has_tip hA hx
    exact mem_filter.mpr ⟨mem_univ _,y,hl hy,hxy⟩

private theorem lost (hA : is_bonsai_ancestor_order A)
    {x : Fin n} {S : Finset (Fin n)} (hx : S ⊆ D A x) :
    (hull A S).card ≤ (hull A S ∩ D A x).card +
      ((D (fun y z => A z y) x).card - 1) := by
  have incl : hull A S ⊆ (hull A S ∩ D A x) ∪ strict A x := by
    intro y hy
    by_cases h : y ∈ D A x
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hy,h⟩))
    obtain ⟨_,z,hz,hyz⟩ := mem_filter.mp hy
    have hxy : ¬ A x y := fun a => h ((bonsai_descendants_mem _ _ _).mpr a)
    have p := (hA.2.2.2.2 x y z ((bonsai_descendants_mem _ _ _).mp (hx hz)) hyz).resolve_left hxy
    refine mem_union.mpr (.inr (mem_erase.mpr ⟨?_,(bonsai_descendants_mem _ _ _).mpr p⟩))
    rintro rfl
    exact hxy (hA.1 _)
  have c := (card_le_card incl).trans (card_union_le _ _)
  unfold strict at c
  rw [card_erase_of_mem ((bonsai_descendants_mem _ _ _).mpr (hA.1 x) :
    x ∈ D (fun y z => A z y) x)] at c
  exact c

private def fiber (A : Fin n → Fin n → Prop) (x : Fin n) (U : Finset (Fin n)) (i : ℕ) :=
  (univ.powersetCard (n-i)).filter fun S => S ⊆ D A x ∧ hull A S = U

private theorem fib_bounds (hA : is_bonsai_ancestor_order A) (ha : bonsai_hook_excess_bound A k e)
    {U S : Finset (Fin n)} {x : Fin n} {i : ℕ} (hi : i ≤ k) (hu : n-U.card = j)
    (hS : S ∈ fiber A x U i) :
    n-j-bonsai_fringe_count A 1-e ≤ (U ∩ D A x).card - (tips A U).card ∧
    n - (U ∩ D A x).card + ((U ∩ D A x).card - (tips A U).card -
        (n-j-bonsai_fringe_count A 1-e)) ≤ 2*j+e := by
  obtain ⟨hp,hs,rfl⟩ := mem_filter.mp hS
  have sc := (mem_powersetCard.mp hp).2
  have mx := card_le_card hs
  have bound := ha x (show n-k ≤ (D A x).card by omega)
  have h1 := tip_max hA ((tips_sub hA S).trans hs)
  have h2 := tip_min hA hu
  have h3 := lost hA hs
  have h4 := card_le_card (show tips A (hull A S) ⊆ hull A S ∩ D A x from
    subset_inter (filter_subset _ _) ((tips_sub hA S).trans hs))
  have h5 := card_le_univ (hull A S)
  have h6 := card_le_univ (hull A S ∩ D A x)
  rw [Fintype.card_fin] at h5 h6
  change (D (fun y z => A z y) x).card - 1 + (leaves A (D A x)).card ≤
    bonsai_fringe_count A 1 + e at bound
  omega

private theorem fib_count (hA : is_bonsai_ancestor_order A) (hk : k < n)
    {U S : Finset (Fin n)} {x : Fin n} {m : ℕ} (hs : S ∈ fiber A x U m)
    (i : ℕ) (hi : i ≤ k) :
    (fiber A x U i).card =
      if n - (U ∩ D A x).card ≤ i then
        ((U ∩ D A x).card - (tips A U).card).choose (i-(n - (U ∩ D A x).card))
      else 0 := by
  obtain ⟨_,hx,rfl⟩ := mem_filter.mp hs
  let W := hull A S ∩ D A x
  let M := tips A (hull A S)
  have mw : M ⊆ W := subset_inter (filter_subset _ _) ((tips_sub hA S).trans hx)
  have sub (Y : Finset (Fin n)) (h : Y ∈ fiber A x (hull A S) i) :
      Y ⊆ W ∧ M ⊆ Y ∧ Y.card = n-i := by
    obtain ⟨p,q,r⟩ := mem_filter.mp h
    exact ⟨subset_inter (r ▸ sub_hull hA Y) q,show tips A (hull A S) ⊆ Y by
      rw [← r]; exact tips_sub hA _, (mem_powersetCard.mp p).2⟩
  have wn : W.card ≤ n := by simpa using card_le_univ W
  change _ = if n-W.card ≤ i then (W.card-M.card).choose (i-(n-W.card)) else 0
  split
  next hu =>
    rw [← card_sdiff_of_subset mw,← card_powersetCard]
    refine card_bij' (fun Y _ => W \ Y) (fun Z _ => W \ Z) ?_ ?_ ?_ ?_
    · intro Y hY
      obtain ⟨a,b,c⟩ := sub _ hY
      exact mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_right W b,
        by rw [card_sdiff_of_subset a,c]; omega⟩
    · intro Z hZ
      obtain ⟨a,b⟩ := mem_powersetCard.mp hZ
      have zw : Z ⊆ W := a.trans sdiff_subset
      have mz : M ⊆ W \ Z := by
        intro y hy
        exact mem_sdiff.mpr ⟨mw hy,fun h => (mem_sdiff.mp (a h)).2 hy⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        sdiff_subset.trans inter_subset_right,hull_eq hA mz (sdiff_subset.trans inter_subset_left)⟩
      rw [card_sdiff_of_subset zw,b]
      omega
    · intro Y hY
      exact Finset.sdiff_sdiff_eq_self (sub _ hY).1
    · intro Z hZ
      exact Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hZ).1.trans sdiff_subset)
  next hu =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro Y hy
    obtain ⟨a,_,c⟩ := sub _ hy
    have l := card_le_card a
    omega

private def piece (A : Fin n → Fin n → Prop) (k e j : ℕ) (x : Fin n)
    (U : Finset (Fin n)) : Polynomial ℕ :=
  if ∃ i ≤ k, (fiber A x U i).Nonempty then
    X^(n-(U ∩ D A x).card) *
      (X+1)^((U ∩ D A x).card-(tips A U).card-(n-j-bonsai_fringe_count A 1-e))
  else 0

private theorem fib_poly (hA : is_bonsai_ancestor_order A) (hk : k < n)
    (ha : bonsai_hook_excess_bound A k e) (U : Finset (Fin n)) (hu : n-U.card = j)
    (x : Fin n) : (piece A k e j x U).natDegree ≤ 2*j+e ∧
      ∀ i : ℕ, i ≤ k → (fiber A x U i).card =
        (piece A k e j x U * (X + 1)^(n-j-bonsai_fringe_count A 1-e)).coeff i := by
  unfold piece
  by_cases h : ∃ m ≤ k, (fiber A x U m).Nonempty
  · rw [if_pos h]
    obtain ⟨m,hm,S,hs⟩ := h
    let d := n-j-bonsai_fringe_count A 1-e
    let a := n-(U ∩ D A x).card
    let b := (U ∩ D A x).card - (tips A U).card
    obtain ⟨h1,h2⟩ := fib_bounds hA ha hm hu hs
    constructor
    · apply natDegree_mul_le.trans
      rw [natDegree_X_pow,natDegree_pow,← C_1 (R:=ℕ),natDegree_X_add_C,mul_one]
      exact h2
    · intro i hi
      rw [fib_count hA hk hs i hi,mul_assoc,← pow_add,show b-d+d = b from Nat.sub_add_cancel h1,
        coeff_X_pow_mul',coeff_X_add_one_pow,Nat.cast_id]
  · rw [if_neg h]
    refine ⟨by simp,?_⟩
    intro i hi
    have z : fiber A x U i = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun y hy => h ⟨i,hi,y,hy⟩
    simp [z]

private def group (n j : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun U => n-U.card = j

private theorem column (A : Fin n → Fin n → Prop) (i j : ℕ) :
    (bonsai_hook_row A (n-i)).coeff j =
      ((∑ x, ∑ U ∈ group n j, (fiber A x U i).card : ℕ) : ℤ) := by
  let T := (univ : Finset (Fin n)).powersetCard (n-i)
  have eq (x : Fin n) :
      ∑ U ∈ group n j, (fiber A x U i).card =
        ∑ S ∈ T, if S ⊆ D A x ∧ n-(hull A S).card = j then 1 else 0 := by
    have hf (U : Finset (Fin n)) : fiber A x U i =
        (T.filter (fun S => S ⊆ D A x)).filter (fun S => hull A S = U) := by
      ext S
      simp [fiber,T,and_assoc]
    simp_rw [hf]
    rw [sum_card_fiberwise_eq_card_filter,sum_boole,Nat.cast_id]
    congr 1
    ext S
    simp [group,and_assoc]
  simp_rw [eq]
  rw [sum_comm,Nat.cast_sum]
  unfold bonsai_hook_row
  rw [finsetSum_coeff]
  refine sum_congr rfl ?_
  intro S _
  have m (p : DecidablePred (fun x => ∀ y ∈ S, ¬ A x y)) :
      @Finset.filter (Fin n) (fun x => ∀ y ∈ S, ¬ A x y) p univ = (hull A S)ᶜ := by
    ext x
    simp [hull]
  have c (x : Fin n) : S ⊆ D A x ↔ ∀ y ∈ S, A x y :=
    ⟨fun a y hy => (bonsai_descendants_mem _ _ _).mp (a hy),
     fun a y hy => (bonsai_descendants_mem _ _ _).mpr (a y hy)⟩
  rw [coeff_C_mul_X_pow,m,card_compl,Fintype.card_fin]
  by_cases h : j = n-(hull A S).card
  · rw [if_pos h]
    simp only [h,eq_self,and_true,sum_boole,Nat.cast_id]
    apply congrArg (fun H : Finset (Fin n) => (H.card : ℤ))
    ext x
    simp only [mem_filter,mem_univ,true_and,c]
  · simp [h,Ne.symm h]

private theorem result {n k e : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hk : k < n) (ha : bonsai_hook_excess_bound A k e)
    (j : ℕ) : (bonsai_pruning_column A k e j).natDegree ≤ 2*j+e ∧
      ∀ i : ℕ, i ≤ k → (bonsai_hook_row A (n-i)).coeff j =
        (((bonsai_pruning_column A k e j * (Polynomial.X + 1)^(n-j-bonsai_fringe_count A 1-e)).coeff i : ℕ) : ℤ) := by
  have eq : bonsai_pruning_column A k e j =
      ∑ x, ∑ U ∈ group n j, piece A k e j x U := by rfl
  rw [eq]
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
      natDegree_sum_le_of_forall_le _ _ fun U hu => (fib_poly hA hk ha U (mem_filter.mp hu).2 x).1
  · intro i hi
    rw [column]
    congr 1
    simp_rw [Finset.sum_mul,finsetSum_coeff]
    exact sum_congr rfl fun x _ => sum_congr rfl fun U hu => (fib_poly hA hk ha U (mem_filter.mp hu).2 x).2 i hi

end
end BonsaiColumns

theorem bonsai_pruning_column_spec {n k e : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hk : k < n) (ha : bonsai_hook_excess_bound A k e)
    (j : ℕ) : (bonsai_pruning_column A k e j).natDegree ≤ 2*j+e ∧
      ∀ i : ℕ, i ≤ k → (bonsai_hook_row A (n-i)).coeff j =
        (((bonsai_pruning_column A k e j * (Polynomial.X + 1)^(n-j-bonsai_fringe_count A 1-e)).coeff i : ℕ) : ℤ) := by
  exact BonsaiColumns.result hA hk ha j
