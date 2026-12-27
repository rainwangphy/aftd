import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneBound

/-!
# half_bundle_price_tree_reserve

Topic: fair_division   Node: 7714ae2951e8

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a forest in the sense of HalfTree.Forest covering all goods, delete any set D. A partial matching avoiding D earns at least the sum of item weights and the sum over zones of zone weight times cardinality minus one, less the loss HalfTrace.loss from deleted items and excess deleted counts in zones.
-/

noncomputable section
namespace HalfTree
open Finset HalfMenus HalfReserve HalfZone HalfTrace
variable {n m : ℕ} {f : Fin n → Fin m → ℝ} {w : Fin m → ℝ} {c : Price m}
  {R R' : Finset (Fin n)} {A B D : Bundle m} {F G : Finset (Bundle m)} {s t : ℝ}

set_option maxHeartbeats 1500000

def pays (f : Fin n → Fin m → ℝ) (R : Finset (Fin n)) (A : Bundle m) (s : ℝ) :=
  ∃ a, valid a ∧ (∀ i e, a i = some e → i ∈ R ∧ e ∈ A) ∧ s ≤ score f a

lemma pays_mono (h : pays f R A s) (hR : R ⊆ R') (hA : A ⊆ B) (h' : t ≤ s) :
    pays f R' B t := by
  obtain ⟨a,ha,hs,hf⟩ := h
  exact ⟨a,ha,fun i e he => ⟨hR (hs i e he).1,hA (hs i e he).2⟩,h'.trans hf⟩

lemma pays_zero : pays f R A 0 := by
  refine ⟨fun _ => none,by simp [valid],by simp,by simp [score,worth]⟩

lemma pays_one (f : Fin n → Fin m → ℝ) (i e) :
    pays f {i} {e} (f i e) := by
  let a j := if j = i then some e else none
  refine ⟨a,?_,?_,?_⟩
  · intro j k d hj hk
    by_cases h : j = i <;> by_cases h' : k = i <;> simp_all [a]
  · intro j d hj
    by_cases h : j = i <;> simp_all [a]
  · unfold score
    rw [sum_eq_single i]
    · simp [a,worth]
    · intro j _ hj
      simp [a,hj,worth]
    simp

lemma pays_add (h : pays f R A s) (h' : pays f R' B t)
    (hr : Disjoint R R') (hd : Disjoint A B) :
    pays f (R ∪ R') (A ∪ B) (s+t) := by
  obtain ⟨a,ha,hs,hf⟩ := h
  obtain ⟨b,hb,hs',hf'⟩ := h'
  let z i := if i ∈ R then a i else b i
  refine ⟨z,?_,?_,?_⟩
  · intro i j e hi hj
    unfold z at hi hj
    split at hi <;> split at hj
    · exact ha i j e hi hj
    · exact False.elim (disjoint_left.mp hd (hs i e hi).2 (hs' j e hj).2)
    · exact False.elim (disjoint_left.mp hd (hs j e hj).2 (hs' i e hi).2)
    exact hb i j e hi hj
  · intro i e hi
    unfold z at hi
    split at hi
    · exact ⟨mem_union_left _ (hs i e hi).1,mem_union_left _ (hs i e hi).2⟩
    exact ⟨mem_union_right _ (hs' i e hi).1,mem_union_right _ (hs' i e hi).2⟩
  · apply (add_le_add hf hf').trans
    unfold score
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ R
    · have hh : b i = none := by
        cases he : b i with
        | none => rfl
        | some e => exact False.elim (disjoint_left.mp hr hi (hs' i e he).1)
      simp [z,hi,hh,worth]
    have hh : a i = none := by
      cases he : a i with
      | none => rfl
      | some e => exact False.elim (hi (hs i e he).1)
    simp [z,hi,hh,worth]

/-- Each join is one background agent able to use one incident good on
each side of the cut, at the item price plus all ancestral cut prices. -/
inductive Tree (f : Fin n → Fin m → ℝ) (w : Fin m → ℝ) (c : Price m) :
    ℝ → Finset (Fin n) → Bundle m → Finset (Bundle m) → Prop where
  | leaf (t : ℝ) (e : Fin m) : Tree f w c t ∅ {e} ∅
  | join {t : ℝ} {R R' : Finset (Fin n)} {A B : Bundle m}
      {F G : Finset (Bundle m)} (i : Fin n) (x y : Fin m)
      (hi : i ∉ R ∪ R') (hr : Disjoint R R') (hd : Disjoint A B)
      (hx : x ∈ A) (hy : y ∈ B)
      (hfx : w x + (t+c (A ∪ B)) ≤ f i x)
      (hfy : w y + (t+c (A ∪ B)) ≤ f i y)
      (hl : Tree f w c (t+c (A ∪ B)) R A F)
      (hu : Tree f w c (t+c (A ∪ B)) R' B G) :
      Tree f w c t (insert i (R ∪ R')) (A ∪ B) (insert (A ∪ B) (F ∪ G))

def inside (F : Finset (Bundle m)) (A : Bundle m) : Prop :=
  ∀ Z ∈ F, Z.Nonempty ∧ Z ⊆ A

lemma tree_inside (h : Tree f w c t R A F) : inside F A := by
  induction h with
  | leaf => simp [inside]
  | @join t R S A B F G i x y hi hr hd hx hy hfx hfy hL hU ih iu =>
    intro Z hZ
    rcases mem_insert.mp hZ with rfl|hz
    · exact ⟨⟨x,mem_union_left _ hx⟩,Subset.refl _⟩
    rcases mem_union.mp hz with h|h
    · exact ⟨(ih _ h).1,(ih _ h).2.trans subset_union_left⟩
    exact ⟨(iu _ h).1,(iu _ h).2.trans subset_union_right⟩

lemma apart (ha : inside F A) (hb : inside G B) (hd : Disjoint A B) : Disjoint F G := by
  apply disjoint_left.mpr
  intro Z hZ hZ'
  obtain ⟨z,hz⟩ := (ha Z hZ).1
  exact disjoint_left.mp hd ((ha Z hZ).2 hz) ((hb Z hZ').2 hz)

def base (w : Fin m → ℝ) (t : ℝ) (A D : Bundle m) : ℝ :=
  ∑ e ∈ A \ D, (w e + t)

def credit (c : Price m) (D : Bundle m) (Z : Bundle m) : ℝ :=
  c Z * ((Z.card:ℝ)-1-((hits Z D - 1 : ℕ):ℝ))

def due (w : Fin m → ℝ) (c : Price m) (t : ℝ) (A D : Bundle m) (F : Finset (Bundle m)) :=
  base w t A D + ∑ Z ∈ F, credit c D Z

lemma unchanged (h : inside F A) (hd : Disjoint A D) (e : Fin m) :
    (∑ Z ∈ F, credit c (insert e D) Z) = ∑ Z ∈ F, credit c D Z := by
  refine sum_congr rfl fun Z hZ => ?_
  have hh : D ∩ Z = ∅ := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right (h Z hZ).2)
  have hu : insert e D ∩ Z ⊆ {e} := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    rcases mem_insert.mp ha with rfl|ha
    · simp
    exact False.elim (notMem_empty z (hh ▸ mem_inter.mpr ⟨ha,hb⟩ : z ∈ (∅ : Bundle m)))
  have he : (insert e D ∩ Z).card - 1 = 0 :=
    Nat.sub_eq_zero_of_le ((card_le_card hu).trans (by simp))
  simp [credit,hits,hh,he]

lemma add_pivot (h : inside F A) (hd : Disjoint A D) {e} (he : e ∈ A) :
    due w c t A D F = due w c t A (insert e D) F + (w e + t) := by
  have h1 : e ∈ A \ D := mem_sdiff.mpr ⟨he,disjoint_left.mp hd he⟩
  have h2 : A \ insert e D = (A \ D).erase e := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  unfold due base
  rw [unchanged h hd, h2, ← sum_erase_add _ _ h1]
  ring

lemma decompose (hA : inside F A) (hB : inside G B) (hd : Disjoint A B)
    {x y} (hx : x ∈ A) (hy : y ∈ B) (hit : ¬ Disjoint (A ∪ B) D) :
    due w c t (A ∪ B) D (insert (A ∪ B) (F ∪ G)) =
    due w c (t+c (A ∪ B)) A D F + due w c (t+c (A ∪ B)) B D G := by
  have fresh : A ∪ B ∉ F ∪ G := by
    intro h
    rcases mem_union.mp h with hf|hg
    · exact disjoint_left.mp hd ((hA _ hf).2 (mem_union_right _ hy)) hy
    exact disjoint_left.mp hd hx ((hB _ hg).2 (mem_union_left _ hx))
  have hk : 1 ≤ hits (A ∪ B) D := by
    apply card_pos.mpr
    obtain ⟨e,he,hD⟩ := not_disjoint_iff.mp hit
    exact ⟨e,mem_inter.mpr ⟨hD,he⟩⟩
  have hsize : ((A ∪ B).card:ℝ)-1-((hits (A ∪ B) D - 1 : ℕ):ℝ) =
      (((A ∪ B) \ D).card:ℝ) := by
    rw [Nat.cast_sub hk,Nat.cast_one]
    have hs := card_sdiff_add_card_inter (A ∪ B) D
    rw [inter_comm] at hs
    unfold hits
    have hs' := congrArg (fun k : ℕ => (k:ℝ)) hs
    rw [Nat.cast_add] at hs'
    linarith
  have hsplit : base w (t+c (A ∪ B)) A D + base w (t+c (A ∪ B)) B D =
      base w t (A ∪ B) D + c (A ∪ B)*(((A ∪ B) \ D).card:ℝ) := by
    have hd' : Disjoint (A \ D) (B \ D) := hd.mono sdiff_subset sdiff_subset
    have hu : (A ∪ B) \ D = (A \ D) ∪ (B \ D) := by ext; simp; tauto
    unfold base
    rw [← sum_union hd',← hu]
    simp only [← add_assoc, sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  unfold due
  rw [sum_insert fresh,sum_union (apart hA hB hd),
    show credit c D (A ∪ B) = _ from congrArg (fun z => c (A ∪ B)*z) hsize]
  linarith only [hsplit]

def certified (f : Fin n → Fin m → ℝ) (w : Fin m → ℝ) (c : Price m) (t : ℝ)
    (R : Finset (Fin n)) (A : Bundle m) (F : Finset (Bundle m)) :=
  ∀ D, ¬Disjoint A D → pays f R (A \ D) (due w c t A D F)

lemma augment (h : certified f w c t R A F) (hA : inside F A)
    (hd : Disjoint A D) {i e} (he : e ∈ A) (hi : i ∉ R)
    (he' : w e + t ≤ f i e) :
    pays f (insert i R) (A \ D) (due w c t A D F) := by
  have h1 := h (insert e D) (not_disjoint_iff.mpr ⟨e,he,mem_insert_self _ _⟩)
  have h2 : Disjoint (A \ insert e D) {e} := by simp
  have h3 := pays_add h1 (pays_one f i e) (by simp [hi]) h2
  apply pays_mono h3
  · intro j hj
    simp at hj ⊢
    tauto
  · intro x hx
    rcases mem_union.mp hx with ha|hb
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,
        fun hx => (mem_sdiff.mp ha).2 (mem_insert_of_mem hx)⟩
    rw [mem_singleton.mp hb]
    exact mem_sdiff.mpr ⟨he,disjoint_left.mp hd he⟩
  rw [add_pivot hA hd he]
  exact add_le_add le_rfl he'

lemma tree_pays (h : Tree f w c t R A F) : certified f w c t R A F := by
  induction h with
  | leaf t e =>
    intro D h
    have he : e ∈ D := by simpa using h
    apply pays_mono (pays_zero (f:=f) (R:=∅) (A:=({e}:Bundle m) \ D)) (Subset.refl _) (Subset.refl _)
    have h' : ({e}:Bundle m) \ D = ∅ := sdiff_eq_empty_iff_subset.mpr (by simp [he])
    simp [due,base,h']
  | @join t R S A B F G i x y hi hr hd hx hy hfx hfy hL hU ih iu =>
    intro D h
    have hA := tree_inside hL
    have hB := tree_inside hU
    rw [decompose hA hB hd hx hy h]
    have hiR : i ∉ R := fun hh => hi (mem_union_left _ hh)
    have hiS : i ∉ S := fun hh => hi (mem_union_right _ hh)
    have hd' : Disjoint (A \ D) (B \ D) := hd.mono sdiff_subset sdiff_subset
    have hu : (A \ D) ∪ (B \ D) ⊆ (A ∪ B) \ D := by
      intro z hz
      simp at hz ⊢
      tauto
    by_cases ht : Disjoint A D
    · have hu' : ¬Disjoint B D := fun h' => h (disjoint_union_left.mpr ⟨ht,h'⟩)
      have hr' : Disjoint (insert i R) S := by simp [hiS,hr]
      exact pays_mono (pays_add (augment ih hA ht hx hiR hfx) (iu D hu') hr' hd')
        (by intro j hj; simp at hj ⊢; tauto) hu le_rfl
    by_cases ht' : Disjoint B D
    · have hr' : Disjoint R (insert i S) := by simp [hiR,hr]
      exact pays_mono (pays_add (ih D ht) (augment iu hB ht' hy hiS hfy) hr' hd')
        (by intro j hj; simp at hj ⊢; tauto) hu le_rfl
    exact pays_mono (pays_add (ih D ht) (iu D ht') hr hd') (subset_insert _ _) hu le_rfl

lemma root_pays (h : Tree f w c 0 R A F) (hz : ∃ e ∈ A, w e = 0) (D : Bundle m) :
    pays f R (A \ D) (due w c 0 A D F) := by
  by_cases hh : Disjoint A D
  · obtain ⟨e,he,hw⟩ := hz
    have h' := tree_pays h (insert e D) (not_disjoint_iff.mpr ⟨e,he,mem_insert_self _ _⟩)
    apply pays_mono h' (Subset.refl _)
    · intro x hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun hD => (mem_sdiff.mp hx).2 (mem_insert_of_mem hD)⟩
    rw [add_pivot (tree_inside h) hh he,hw,zero_add,add_zero]
  exact tree_pays h D hh

/-- A collection of trees on separate sets of goods and distinct agents.
Each component has a free root good. -/
inductive Forest (f : Fin n → Fin m → ℝ) (w : Fin m → ℝ) (c : Price m) :
    Finset (Fin n) → Bundle m → Finset (Bundle m) → Prop where
  | nil : Forest f w c ∅ ∅ ∅
  | add {R R' : Finset (Fin n)} {A B : Bundle m} {F G : Finset (Bundle m)}
      (hr : Disjoint R R') (hd : Disjoint A B)
      (tr : Tree f w c 0 R A F) (hz : ∃ e ∈ A, w e = 0)
      (rest : Forest f w c R' B G) : Forest f w c (R ∪ R') (A ∪ B) (F ∪ G)

lemma forest_pays (h : Forest f w c R A F) (D : Bundle m) :
    inside F A ∧ pays f R (A \ D) (due w c 0 A D F) := by
  induction h with
  | nil =>
    exact ⟨by simp [inside],by simpa [due,base] using
      (pays_zero (R:=∅) (A:=∅) (f:=f))⟩
  | @add R S A B F G hr hd tr hz rest ih =>
    have hf := tree_inside tr
    constructor
    · intro Z hZ
      rcases mem_union.mp hZ with h|h
      · exact ⟨(hf Z h).1,(hf Z h).2.trans subset_union_left⟩
      exact ⟨(ih.1 Z h).1,(ih.1 Z h).2.trans subset_union_right⟩
    have hd' : Disjoint (A \ D) (B \ D) := hd.mono sdiff_subset sdiff_subset
    have hu : (A ∪ B) \ D = (A \ D) ∪ (B \ D) := by ext; simp; tauto
    rw [hu]
    apply pays_mono (pays_add (root_pays tr hz D) ih.2 hr hd') (Subset.refl _) (Subset.refl _)
    unfold due base
    rw [hu,sum_union hd',sum_union (apart hf ih.1 hd)]
    exact le_of_eq (by ring)

end HalfTree
end

open Finset HalfMenus HalfReserve HalfZone HalfTrace HalfTree
set_option maxHeartbeats 1600000

theorem half_bundle_price_tree_reserve
    {n m : ℕ} (f : Fin n → Fin m → ℝ) (w : Fin m → ℝ) (c : Price m)
    (R : Finset (Fin n)) (F : Finset (Bundle m)) (h : HalfTree.Forest f w c R univ F)
    (D : Bundle m) :
    ∃ a, valid a ∧ avoids a D ∧
      (∑ e, w e) + (∑ Z ∈ F, c Z * ((Z.card:ℝ)-1)) - loss F c w D ≤ score f a := by
  obtain ⟨a,ha,hs,hf⟩ := (HalfTree.forest_pays h D).2
  refine ⟨a,ha,fun i e he hh => (mem_sdiff.mp (hs i e hh).2).2 he,le_trans ?_ hf⟩
  have hh := sum_sdiff (subset_univ D) (f:=w)
  unfold due HalfTree.base credit loss
  simp only [add_zero,mul_sub (c _) (_ - 1),sum_sub_distrib]
  linarith only [hh]
