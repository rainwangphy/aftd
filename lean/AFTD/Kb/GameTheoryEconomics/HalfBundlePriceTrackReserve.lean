import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTreeReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition

/-!
# half_bundle_price_track_reserve

Topic: fair_division   Node: 9c6eca120877

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a track using distinct rows and goods where the edge prices equal row plus column potentials, and these sums are nonnegative everywhere, a single tree as in HalfTree.rates exists on those rows and goods. Six times the total zone value plus five times total item weight equals six times the row potential sum plus five times the column potential sum minus the track toll.
-/

noncomputable section
namespace HalfTree
open Finset HalfMenus HalfReserve HalfZone HalfTrace
variable {n m : ℕ} {f : Fin n → Fin m → ℝ} {w w' : Fin m → ℝ} {c c' : Price m}
  {R S : Finset (Fin n)} {A B D : Bundle m} {F G : Finset (Bundle m)} {s t : ℝ}
  {a : Fin n → ℝ}
set_option maxHeartbeats 1800000

lemma tree_change (h : Tree f w c t R A F)
    (hw : ∀ e ∈ A, w' e = w e) (hc : ∀ Z ∈ F, c' Z = c Z) :
    Tree f w' c' t R A F := by
  induction h with
  | leaf => exact Tree.leaf _ _
  | @join t R S A B F G i x y hi hr hd hx hy hfx hfy hL hU ih iu =>
    have he := hc _ (mem_insert_self _ _)
    refine Tree.join i x y hi hr hd hx hy ?_ ?_ ?_ ?_
    · rw [he,hw _ (mem_union_left _ hx)]
      exact hfx
    · rw [he,hw _ (mem_union_right _ hy)]
      exact hfy
    · rw [he]
      exact ih (fun e h => hw e (mem_union_left _ h))
        (fun Z h => hc Z (mem_insert_of_mem (mem_union_left _ h)))
    rw [he]
    exact iu (fun e h => hw e (mem_union_right _ h))
      (fun Z h => hc Z (mem_insert_of_mem (mem_union_right _ h)))

lemma forest_change (h : Forest f w c R A F)
    (hw : ∀ e ∈ A, w' e = w e) (hc : ∀ Z ∈ F, c' Z = c Z) :
    Forest f w' c' R A F := by
  induction h with
  | nil => exact Forest.nil
  | @add R S A B F G hr hd tr hz rest ih =>
    obtain ⟨e,he,he'⟩ := hz
    exact Forest.add hr hd (tree_change tr (fun e h => hw e (mem_union_left _ h))
      (fun Z h => hc Z (mem_union_left _ h)))
      ⟨e,he,(hw e (mem_union_left _ he)).trans he'⟩
      (ih (fun e h => hw e (mem_union_right _ h)) (fun Z h => hc Z (mem_union_right _ h)))

lemma union_lam (hF : inside F A) (hG : inside G B) (hd : Disjoint A B)
    (hl : lam F) (hr : lam G) : lam (F ∪ G) := by
  intro X hX Y hY
  rcases mem_union.mp hX with hX|hX <;> rcases mem_union.mp hY with hY|hY
  · exact hl _ hX _ hY
  · exact Or.inr (Or.inr (hd.mono (hF _ hX).2 (hG _ hY).2))
  · exact Or.inr (Or.inr (hd.symm.mono (hG _ hX).2 (hF _ hY).2))
  exact hr _ hX _ hY

def total (F : Finset (Bundle m)) (c : Price m) :=
  ∑ Z ∈ F, c Z * ((Z.card:ℝ)-1)

lemma concat_total (h : Disjoint F G) {d : Price m}
    (hc : ∀ Z ∈ F, d Z = c Z) (hc' : ∀ Z ∈ G, d Z = c' Z) :
    total (F ∪ G) d = total F c + total G c' := by
  unfold total
  rw [sum_union h]
  exact congrArg₂ (· + ·) (sum_congr rfl fun Z h => by rw [hc Z h])
    (sum_congr rfl fun Z h => by rw [hc' Z h])

def Shape (f : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (w : Fin m → ℝ)
    (s : ℝ) (R : Finset (Fin n)) (A : Bundle m) :=
  A.card = R.card + 1 ∧ ∃ F c, Tree f w c s R A F ∧ lam F ∧
    (∀ Z ∈ F, 2 ≤ Z.card ∧ 0 ≤ c Z) ∧ total F c = ∑ i ∈ R, (a i - s)

lemma base_shape (e : Fin m) : Shape f a w s ∅ {e} :=
  ⟨by simp, ∅,fun _ => 0,Tree.leaf _ _,by simp [lam],by simp,by simp [total]⟩

lemma splice {i : Fin n} {x y : Fin m} (hi : i ∉ R ∪ S)
    (hr : Disjoint R S) (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (hle : s ≤ a i) (hfx : w x + a i ≤ f i x) (hfy : w y + a i ≤ f i y)
    (hl : Shape f a w (a i) R A) (hu : Shape f a w (a i) S B) :
    Shape f a w s (insert i (R ∪ S)) (A ∪ B) := by
  obtain ⟨hA,F,c,tr,lamF,hF,eqF⟩ := hl
  obtain ⟨hB,G,d,tr',lamG,hG,eqG⟩ := hu
  have ins := tree_inside tr
  have ins' := tree_inside tr'
  have hfg := apart ins ins' hd
  have hsize : (A ∪ B).card = (R.card + S.card) + 2 := by
    rw [card_union_of_disjoint hd,hA,hB]; omega
  have hhF : A ∪ B ∉ F := fun h => disjoint_left.mp hd
    ((ins _ h).2 (mem_union_right _ hy)) hy
  have hhG : A ∪ B ∉ G := fun h => disjoint_left.mp hd hx
    ((ins' _ h).2 (mem_union_left _ hx))
  let k (Z : Bundle m) := if Z = A ∪ B then a i - s else if Z ∈ F then c Z else d Z
  have hh : k (A ∪ B) = a i - s := if_pos rfl
  have hk : s + k (A ∪ B) = a i := by rw [hh]; ring
  have kc (Z) (hZ : Z ∈ F) : k Z = c Z :=
    (if_neg (show Z ≠ A ∪ B from fun he => hhF (he ▸ hZ))).trans (if_pos hZ)
  have kd (Z) (hZ : Z ∈ G) : k Z = d Z :=
    (if_neg (show Z ≠ A ∪ B from fun he => hhG (he ▸ hZ))).trans
      (if_neg (disjoint_right.mp hfg hZ))
  refine ⟨by rw [card_insert_of_notMem hi,card_union_of_disjoint hr,hsize],
    insert (A ∪ B) (F ∪ G), k,?_,?_,?_,?_⟩
  · refine Tree.join i x y hi hr hd hx hy ?_ ?_ ?_ ?_ <;> rw [hk]
    · exact hfx
    · exact hfy
    · exact tree_change tr (fun _ _ => rfl) kc
    exact tree_change tr' (fun _ _ => rfl) kd
  · have sub (Z) (hZ : Z ∈ F ∪ G) : Z ⊆ A ∪ B := by
      rcases mem_union.mp hZ with h|h
      · exact (ins _ h).2.trans subset_union_left
      exact (ins' _ h).2.trans subset_union_right
    intro X hX Y hY
    rcases mem_insert.mp hX with h|h <;> rcases mem_insert.mp hY with j|j
    · rw [h,j]; exact Or.inl (Subset.refl _)
    · rw [h]; exact Or.inr (Or.inl (sub _ j))
    · rw [j]; exact Or.inl (sub _ h)
    exact union_lam ins ins' hd lamF lamG _ h _ j
  · intro Z hZ
    rcases mem_insert.mp hZ with h|h
    · rw [h,hh,hsize]; exact ⟨by omega,sub_nonneg.mpr hle⟩
    rcases mem_union.mp h with h|h
    · rw [kc _ h]; exact hF _ h
    rw [kd _ h]; exact hG _ h
  have hfresh : A ∪ B ∉ F ∪ G := by simp [hhF,hhG]
  have he : total (insert (A ∪ B) (F ∪ G)) k =
      k (A ∪ B) * (((A ∪ B).card:ℝ)-1) + total (F ∪ G) k :=
    sum_insert hfresh
  rw [he,hh,hsize,concat_total hfg kc kd,eqF,eqG,sum_insert hi,sum_union hr]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

variable {i j k : Fin n} {x y z u : Fin m}

lemma single (hx : x ≠ y) (hi : s ≤ a i)
    (h1 : w x + a i ≤ f i x) (h2 : w y + a i ≤ f i y) :
    Shape f a w s {i} {x,y} := by
  simpa using splice (R:=∅) (S:=∅) (A:={x}) (B:={y}) (by simp) (by simp)
    (by simp [hx]) (by simp) (by simp) hi h1 h2 (base_shape x) (base_shape y)

lemma double {i j : Fin n} (hij : i ≠ j) (hx : x ≠ y) (hxy : x ≠ z) (hy : y ≠ z)
    (hi : s ≤ a i) (hj : s ≤ a j)
    (h1 : w x + a i ≤ f i x) (h2 : w y + a i ≤ f i y)
    (h3 : w y + a j ≤ f j y) (h4 : w z + a j ≤ f j z) :
    Shape f a w s {i,j} {x,y,z} := by
  rcases le_total (a i) (a j) with h|h
  · simpa only [insert_union, singleton_union,empty_union,union_empty] using splice (R:=∅) (S:={j}) (A:={x}) (B:={y,z}) (by simp [hij]) (by simp)
      (by simp [hx,hxy]) (by simp) (by simp) hi h1 h2 (base_shape x) (single hy h h3 h4)
  have hp := splice (R:={i}) (S:=∅) (A:={x,y}) (B:={z}) (by simp [hij.symm]) (by simp)
    (by simp [hxy.symm,hy.symm]) (by simp) (by simp) hj h3 h4 (single hx h h1 h2) (base_shape z)
  simpa [pair_comm j i] using hp

lemma triple_shape (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u)
    (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u)
    (hi : s ≤ a i) (hj : s ≤ a j) (hk : s ≤ a k)
    (h1 : w x + a i ≤ f i x) (h2 : w y + a i ≤ f i y)
    (h3 : w y + a j ≤ f j y) (h4 : w z + a j ≤ f j z)
    (h5 : w z + a k ≤ f k z) (h6 : w u + a k ≤ f k u) :
    Shape f a w s {i,j,k} {x,y,z,u} := by
  by_cases h : a i ≤ a j ∧ a i ≤ a k
  · simpa only [insert_union, singleton_union,empty_union,union_empty] using splice (R:=∅) (S:={j,k}) (A:={x}) (B:={y,z,u}) (by simp [hij,hik]) (by simp)
      (by simp [hxy,hxz,hxu]) (by simp) (by simp) hi h1 h2 (base_shape x)
      (double hjk hyz hyu hzu h.1 h.2 h3 h4 h5 h6)
  by_cases g : a j ≤ a i ∧ a j ≤ a k
  · have hp := splice (R:={i}) (S:={k}) (A:={x,y}) (B:={z,u})
      (by simp [hij.symm,hjk]) (by simp [hik]) (by simp [hxz.symm,hxu.symm,hyz.symm,hyu.symm])
      (by simp) (by simp) hj h3 h4 (single hxy g.1 h1 h2) (single hzu g.2 h5 h6)
    simpa only [insert_union, singleton_union, insert_comm j i] using hp
  have hki : a k ≤ a i := by grind
  have hkj : a k ≤ a j := by grind
  have hp := splice (R:={i,j}) (S:=∅) (A:={x,y,z}) (B:={u})
    (by simp [hik.symm,hjk.symm]) (by simp) (by simp [hxu.symm,hyu.symm,hzu.symm]) (by simp) (by simp) hk h5 h6
    (double hij hxy hxz hyz hki hkj h1 h2 h3 h4) (base_shape u)
  simpa [insert_comm k i,pair_comm k j] using hp

open HalfForest

def floorCost (b : Fin m → ℝ) : Track (Fin n) (Fin m) → ℝ
  | .one _ x y => min (b x) (b y)
  | .two _ _ x y z => min (min (b x) (b y)) (b z)
  | .three _ _ _ x y z u => min (min (b x) (b y)) (min (b z) (b u))

lemma of_track (p : Track (Fin n) (Fin m)) (hn : (items p).1.Nodup)
    (hm : (items p).2.Nodup) (h : legal (fun i e => w e + a i ≤ f i e) p)
    (ha : ∀ i, 0 ≤ a i) :
    Shape f a w 0 (items p).1.toFinset (items p).2.toFinset := by
  cases p with
  | one i x y =>
    simp [items,Multiset.insert_eq_cons] at hm ⊢
    exact single hm (ha i) h.1 h.2
  | two i j x y z =>
    simp [items,Multiset.insert_eq_cons] at hn hm ⊢
    exact double hn (by tauto) (by tauto) (by tauto) (ha i) (ha j)
      h.1 h.2.1 h.2.2.1 h.2.2.2
  | three i j k x y z u =>
    simp [items,Multiset.insert_eq_cons] at hn hm ⊢
    exact triple_shape (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by tauto) (ha i) (ha j) (ha k)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

lemma bounds (b : Fin m → ℝ) (p : Track (Fin n) (Fin m))
    (hn : (items p).1.Nodup) (hm : (items p).2.Nodup) :
    (∀ e ∈ (items p).2.toFinset, floorCost b p ≤ b e) ∧
    (∃ e ∈ (items p).2.toFinset, b e = floorCost b p) ∧
    (items p).2.toFinset.card ≤ 4 ∧
    toll b p = (5 - ((items p).1.toFinset.card:ℝ)) * floorCost b p := by
  have hmin (x y : ℝ) : x = min x y ∨ y = min x y := by
    rcases le_total x y with h|h
    · exact Or.inl (min_eq_left h).symm
    · exact Or.inr (min_eq_right h).symm
  rw [Multiset.toFinset_card_of_nodup hn, Multiset.toFinset_card_of_nodup hm]
  cases p with
  | one _ x y =>
    simp [items,Multiset.insert_eq_cons,floorCost,toll,le_min_iff,min_le_left,min_le_right]
    all_goals norm_num <;> grind [min_def]
  | two _ _ x y z =>
    simp [items,Multiset.insert_eq_cons,floorCost,toll]
    all_goals norm_num <;> grind [min_def]
  | three _ _ _ x y z u =>
    simp [items,Multiset.insert_eq_cons,floorCost,toll]
    all_goals norm_num <;> grind [min_def]

def rates (f : Fin n → Fin m → ℝ) (R : Finset (Fin n)) (A : Bundle m) (l : ℝ) :=
  ∃ F c w, Tree f w c 0 R A F ∧ lam F ∧
    (∀ Z ∈ F, (2 ≤ Z.card ∧ Z.card ≤ 4) ∧ 0 ≤ c Z) ∧
    (∀ e ∈ A, 0 ≤ w e) ∧ (∃ e ∈ A, w e = 0) ∧
    6 * total F c + 5 * (∑ e ∈ A, w e) = l

end HalfTree
end
open Finset HalfMenus HalfForest HalfTree
set_option maxHeartbeats 2000000

theorem half_bundle_price_track_reserve
    {n m : ℕ} (f : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (p : Track (Fin n) (Fin m)) (hn : (items p).1.Nodup)
    (hm : (items p).2.Nodup) (hab : ∀ i e, 0 ≤ a i + b e)
    (hl : legal (fun i e => a i + b e = f i e) p) :
    HalfTree.rates f (items p).1.toFinset (items p).2.toFinset
      (6*(∑ i ∈ (items p).1.toFinset, a i) +
        5*(∑ e ∈ (items p).2.toFinset, b e) - toll b p) := by
  obtain ⟨h1,⟨e,he,he'⟩,hsize,ht⟩ := HalfTree.bounds b p hn hm
  let r := floorCost b p
  let w j := b j - r
  let u i := a i + r
  have h : legal (fun i j => w j + u i ≤ f i j) p := by
    have heq (j i) : w j + u i = a i + b j := by unfold w u; ring
    simp only [heq]
    cases p <;> simp only [legal] at hl ⊢ <;> exact by grind
  have hn' (i) : 0 ≤ u i := by unfold u r; rw [← he']; exact hab i e
  obtain ⟨hcard,F,c,tr,lam,hc,hval⟩ := HalfTree.of_track p hn hm h hn'
  refine ⟨F,c,w,tr,lam,fun Z hZ => ⟨⟨(hc _ hZ).1,
    (card_le_card (tree_inside tr _ hZ).2).trans hsize⟩,(hc _ hZ).2⟩,
    fun j hj => sub_nonneg.mpr (h1 _ hj),⟨e,he,sub_eq_zero.mpr he'⟩,?_⟩
  rw [hval,ht]
  simp only [w,u,r,sub_zero,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard,
    Nat.cast_add,Nat.cast_one]
  ring
