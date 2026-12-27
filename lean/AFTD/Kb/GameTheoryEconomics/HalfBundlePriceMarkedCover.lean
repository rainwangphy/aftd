import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBandReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTreeReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition

/-!
# half_bundle_price_marked_cover

Topic: fair_division   Node: 7cafda97b377

Provenance: helper lemma. OP-4146, two exceptional request menus. Extension of the laminar matching reserve argument to different row degrees.

For two request lotteries on finite goods with positive item caps b,d and 1/3 ≤ z=b+d ≤ 7/15, grant prices vanish at the empty set and satisfy the two-set cover inequality for the request bids. Suppose W caps disjoint grant prices plus any partial matching score f on the remaining goods. Cover all rows and goods exactly once by paths with one to three rows, each alternating between goods and rows with a good at each end, and mark one row per path. Assume α and β are nonnegative and fᵢⱼ=αᵢ+βⱼ on each path incidence. Write D=7/6−z, R=7/6−pairFee(z), H=7/6−groupFee(z). Charge each unmarked row 2(R−H)αᵢ and each path on k rows its least β times 2D−R, 3D−2H or 4D−3H according to k. If X plus all these charges is at most R times total α plus D times total β, then 6/7 of the sum of X and both expected bids is at most W.
-/

section
noncomputable section
namespace HalfTree
open Finset HalfMenus HalfReserve HalfZone HalfTrace HalfBand
variable {n m : ℕ} {f : Fin n → Fin m → ℝ} {w : Fin m → ℝ}
  {R S : Finset (Fin n)} {A B : Bundle m} {F : Finset (Bundle m)} {s : ℝ}
  {a : Fin n → ℝ}
set_option maxHeartbeats 2200000

def Strata (f : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (w : Fin m → ℝ)
    (s : ℝ) (R : Finset (Fin n)) (A : Bundle m) :=
  A.card = R.card + 1 ∧ ∃ F c, Tree f w c s R A F ∧ lam F ∧
    (∀ Z ∈ F, 2 ≤ Z.card ∧ 0 ≤ c Z) ∧ total F c = (∑ i ∈ R, (a i - s)) ∧
    (∀ i ∈ R, a i - s ≤ ∑ Z ∈ F, c Z) ∧
    (R.Nonempty → A ∈ F ∧ ∃ j ∈ R, c A = a j - s)

lemma base_strata (e : Fin m) : Strata f a w s ∅ {e} :=
  ⟨by simp, ∅,fun _ => 0,Tree.leaf _ _,by simp [lam],by simp,by simp [total],by simp,by simp⟩

lemma strata_join {i : Fin n} {x y : Fin m} (hi : i ∉ R ∪ S)
    (hr : Disjoint R S) (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (hle : s ≤ a i) (hfx : w x + a i ≤ f i x) (hfy : w y + a i ≤ f i y)
    (hl : Strata f a w (a i) R A) (hu : Strata f a w (a i) S B) :
    Strata f a w s (insert i (R ∪ S)) (A ∪ B) := by
  obtain ⟨hA,F,c,tr,lamF,hF,eqF,maxF,_⟩ := hl
  obtain ⟨hB,G,d,tr',lamG,hG,eqG,maxG,_⟩ := hu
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
    insert (A ∪ B) (F ∪ G), k,?_,?_,?_,?_,?_,?_⟩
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
  · have hfresh : A ∪ B ∉ F ∪ G := by simp [hhF,hhG]
    have he : total (insert (A ∪ B) (F ∪ G)) k =
        k (A ∪ B) * (((A ∪ B).card:ℝ)-1) + total (F ∪ G) k :=
      sum_insert hfresh
    rw [he,hh,hsize,concat_total hfg kc kd,eqF,eqG,sum_insert hi,sum_union hr]
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  · intro j hj
    rw [sum_insert (by simp [hhF,hhG]),hh,sum_union hfg,sum_congr (s₁:=F) (s₂:=F) rfl kc,
      sum_congr (s₁:=G) (s₂:=G) rfl kd]
    have nc : 0 ≤ ∑ Z ∈ F, c Z := sum_nonneg fun Z hz => (hF _ hz).2
    have nd : 0 ≤ ∑ Z ∈ G, d Z := sum_nonneg fun Z hz => (hG _ hz).2
    rcases mem_insert.mp hj with rfl|hj
    · linarith only [nc,nd]
    rcases mem_union.mp hj with h|h
    · linarith only [maxF _ h,nd]
    linarith only [maxG _ h,nc]
  · exact fun _ => ⟨mem_insert_self _ _,i,mem_insert_self _ _,hh⟩

variable {i j k : Fin n} {x y z u : Fin m}

lemma strata_one (hx : x ≠ y) (hi : s ≤ a i)
    (h1 : w x + a i ≤ f i x) (h2 : w y + a i ≤ f i y) :
    Strata f a w s {i} {x,y} := by
  simpa using strata_join (R:=∅) (S:=∅) (A:={x}) (B:={y}) (by simp) (by simp)
    (by simp [hx]) (by simp) (by simp) hi h1 h2 (base_strata x) (base_strata y)

lemma strata_two {i j : Fin n} (hij : i ≠ j) (hx : x ≠ y) (hxy : x ≠ z) (hy : y ≠ z)
    (hi : s ≤ a i) (hj : s ≤ a j)
    (h1 : w x + a i ≤ f i x) (h2 : w y + a i ≤ f i y)
    (h3 : w y + a j ≤ f j y) (h4 : w z + a j ≤ f j z) :
    Strata f a w s {i,j} {x,y,z} := by
  rcases le_total (a i) (a j) with h|h
  · simpa only [insert_union, singleton_union,empty_union,union_empty] using strata_join (R:=∅) (S:={j}) (A:={x}) (B:={y,z}) (by simp [hij]) (by simp)
      (by simp [hx,hxy]) (by simp) (by simp) hi h1 h2 (base_strata x) (strata_one hy h h3 h4)
  have hp := strata_join (R:={i}) (S:=∅) (A:={x,y}) (B:={z}) (by simp [hij.symm]) (by simp)
    (by simp [hxy.symm,hy.symm]) (by simp) (by simp) hj h3 h4 (strata_one hx h h1 h2) (base_strata z)
  simpa [pair_comm j i] using hp

lemma strata_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u)
    (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u)
    (hi : s ≤ a i) (hj : s ≤ a j) (hk : s ≤ a k)
    (h1 : w x + a i ≤ f i x) (h2 : w y + a i ≤ f i y)
    (h3 : w y + a j ≤ f j y) (h4 : w z + a j ≤ f j z)
    (h5 : w z + a k ≤ f k z) (h6 : w u + a k ≤ f k u) :
    Strata f a w s {i,j,k} {x,y,z,u} := by
  by_cases h : a i ≤ a j ∧ a i ≤ a k
  · simpa only [insert_union, singleton_union,empty_union,union_empty] using strata_join (R:=∅) (S:={j,k}) (A:={x}) (B:={y,z,u}) (by simp [hij,hik]) (by simp)
      (by simp [hxy,hxz,hxu]) (by simp) (by simp) hi h1 h2 (base_strata x)
      (strata_two hjk hyz hyu hzu h.1 h.2 h3 h4 h5 h6)
  by_cases g : a j ≤ a i ∧ a j ≤ a k
  · have hp := strata_join (R:={i}) (S:={k}) (A:={x,y}) (B:={z,u})
      (by simp [hij.symm,hjk]) (by simp [hik]) (by simp [hxz.symm,hxu.symm,hyz.symm,hyu.symm])
      (by simp) (by simp) hj h3 h4 (strata_one hxy g.1 h1 h2) (strata_one hzu g.2 h5 h6)
    simpa only [insert_union, singleton_union, insert_comm j i] using hp
  have hki : a k ≤ a i := by grind
  have hkj : a k ≤ a j := by grind
  have hp := strata_join (R:={i,j}) (S:=∅) (A:={x,y,z}) (B:={u})
    (by simp [hik.symm,hjk.symm]) (by simp) (by simp [hxu.symm,hyu.symm,hzu.symm]) (by simp) (by simp) hk h5 h6
    (strata_two hij hxy hxz hyz hki hkj h1 h2 h3 h4) (base_strata u)
  simpa [insert_comm k i,pair_comm k j] using hp

open HalfForest

lemma strata_of_track (p : Track (Fin n) (Fin m)) (hn : (items p).1.Nodup)
    (hm : (items p).2.Nodup) (h : legal (fun i e => w e + a i ≤ f i e) p)
    (ha : ∀ i, 0 ≤ a i) :
    Strata f a w 0 (items p).1.toFinset (items p).2.toFinset := by
  cases p with
  | one i x y =>
    simp [items,Multiset.insert_eq_cons] at hm ⊢
    exact strata_one hm (ha i) h.1 h.2
  | two i j x y z =>
    simp [items,Multiset.insert_eq_cons] at hn hm ⊢
    exact strata_two hn (by tauto) (by tauto) (by tauto) (ha i) (ha j)
      h.1 h.2.1 h.2.2.1 h.2.2.2
  | three i j k x y z u =>
    simp [items,Multiset.insert_eq_cons] at hn hm ⊢
    exact strata_three (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto) (by tauto) (by tauto) (ha i) (ha j) (ha k)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2


def net (u : ℝ) (F : Finset (Bundle m)) (c : Price m) :=
  7/6*total F c - ∑ Z ∈ F, c Z * tariff u Z.card

lemma bonus (u : ℝ) (lo : 1/3 ≤ u) (up : u ≤ 7/15) (c : Price m)
    (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ 0 ≤ c Z) :
    (7/6-groupFee u)*total F c + (groupFee u-pairFee u)*(2*(∑ Z ∈ F, c Z) - total F c)
        ≤ net u F c := by
  have h := sub_nonneg.mpr (HalfBand.order lo up)
  unfold net total
  rw [mul_sub (groupFee u-pairFee u)]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro Z hZ
  obtain ⟨hn,hc⟩ := hz Z hZ
  rw [tariff]
  split
  · rename_i he
    rw [he]
    norm_num
    linarith
  rename_i he
  have hn' : (3:ℝ) ≤ Z.card := by exact_mod_cast (show 3 ≤ Z.card by omega)
  linarith only [mul_nonneg (mul_nonneg h hc) (sub_nonneg.mpr hn')]

lemma bonus_full (u : ℝ) (lo : 1/3 ≤ u) (up : u ≤ 7/15) (c : Price m)
    (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ 0 ≤ c Z)
    (hA : A ∈ F) (hs : s ≤ c A) (hn : 3 ≤ A.card) :
    (7/6-groupFee u)*total F c + (groupFee u-pairFee u)*
      (2*(∑ Z ∈ F, c Z) - total F c + ((A.card:ℝ)-3)*s) ≤ net u F c := by
  have hh := bonus (F:=F.erase A) u lo up c (fun Z hZ => hz Z (mem_erase.mp hZ).2)
  have et : total (F.erase A) c + c A * ((A.card:ℝ)-1) = total F c :=
    sum_erase_add F _ hA
  have en : net u (F.erase A) c +
      (7/6-groupFee u)*c A*((A.card:ℝ)-1) = net u F c := by
    unfold net
    have ht := sum_erase_add F (fun Z => c Z * tariff u Z.card) hA
    rw [tariff,if_neg (show A.card ≠ 2 by omega)] at ht
    linarith only [et,ht]
  have hn' : (3:ℝ) ≤ A.card := by exact_mod_cast hn
  rw [← et,← en,← sum_erase_add F c hA]
  linarith only [hh,mul_nonneg (mul_nonneg (sub_nonneg.mpr (HalfBand.order lo up))
    (sub_nonneg.mpr hn')) (sub_nonneg.mpr hs)]

def marked (u : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (r : Fin n) (p : Track (Fin n) (Fin m)) :=
  let I := (items p).1.toFinset
  let G := (items p).2.toFinset
  let t := floorCost b p
  let D := 7/6-u
  let H := 7/6-groupFee u
  let V := 7/6-pairFee u
  let P := (G.card:ℝ)*D - (I.card:ℝ)*(if I.card = 1 then V else H)
  D*(∑ e ∈ G, b e) - P*t + H*(∑ i ∈ I, a i) + (V-H)*(2*a r-(∑ i ∈ I, a i))

def assigned (u : ℝ) (f : Fin n → Fin m → ℝ) (R : Finset (Fin n)) (A : Bundle m) (l : ℝ) :=
  ∃ F c w, Tree f w c 0 R A F ∧ lam F ∧
    (∀ Z ∈ F, (2 ≤ Z.card ∧ Z.card ≤ 4) ∧ 0 ≤ c Z) ∧
    (∀ e ∈ A, 0 ≤ w e) ∧ (∃ e ∈ A, w e = 0) ∧
    l ≤ net u F c + (7/6-u) * (∑ e ∈ A, w e)
end HalfTree
end
open Finset HalfMenus HalfForest HalfTree HalfBand
set_option maxHeartbeats 2400000

theorem half_bundle_price_marked_path
    {n m : ℕ} (f : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (u : ℝ) (lo : 1/3 ≤ u) (up : u ≤ 7/15)
    (p : Track (Fin n) (Fin m)) (hn : (items p).1.Nodup)
    (hm : (items p).2.Nodup) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ e, 0 ≤ b e) (i : Fin n) (hi : i ∈ (items p).1.toFinset)
    (hl : legal (fun i e => a i + b e = f i e) p) :
    assigned u f (items p).1.toFinset (items p).2.toFinset (marked u a b i p) := by
  obtain ⟨h1,⟨e,he,he'⟩,hsize,ht⟩ := HalfTree.bounds b p hn hm
  let r := floorCost b p
  let w j := b j - r
  let v i := a i + r
  have h : legal (fun i j => w j + v i ≤ f i j) p := by
    have heq (j i) : w j + v i = a i + b j := by unfold w v; ring
    simp only [heq]
    cases p <;> simp only [legal] at hl ⊢ <;> exact by grind
  have hn' (i) : 0 ≤ v i := by unfold v r; rw [← he']; exact add_nonneg (ha i) (hb e)
  obtain ⟨hcard,F,c,tr,lam,hc,hval,hmax,hfull⟩ := HalfTree.strata_of_track p hn hm h hn'
  refine ⟨F,c,w,tr,lam,fun Z hZ => ⟨⟨(hc _ hZ).1,
    (card_le_card (tree_inside tr _ hZ).2).trans hsize⟩,(hc _ hZ).2⟩,
    fun j hj => sub_nonneg.mpr (h1 _ hj),⟨e,he,sub_eq_zero.mpr he'⟩,?_⟩
  have hbonus := HalfTree.bonus u lo up c hc
  have hq := hmax i hi
  have hp := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (HalfBand.order lo up))
  rw [hval] at hbonus
  simp only [marked,w,v,r,sub_zero,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hbonus hp ⊢
  split
  · rename_i hone
    rw [hone] at hbonus
    rw [hone]
    norm_num at hbonus ⊢
    linarith only [hbonus,hp]
  rename_i hne
  have hs3 : 3 ≤ (items p).2.toFinset.card := by
    have hp' := card_pos.mpr (show (items p).1.toFinset.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨hz,j,_,hj⟩ := hfull ⟨i,hi⟩
  have hfloor : floorCost b p ≤ c (items p).2.toFinset := by
    rw [hj]
    unfold v r
    linarith only [ha j]
  have hstrong := HalfTree.bonus_full u lo up c hc hz hfloor hs3
  rw [hval,hcard] at hstrong
  simp only [v,r,sub_zero,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hstrong
  linarith only [hstrong,hp]
end

noncomputable section
namespace HalfTree
open Finset HalfMenus HalfReserve HalfZone HalfTrace HalfForest HalfBand
set_option maxHeartbeats 1800000
variable {n m : ℕ} {f : Fin n → Fin m → ℝ} {a : Fin n → ℝ} {b : Fin m → ℝ}
  {R S : Finset (Fin n)} {A B : Bundle m} {r s : ℝ}

def held (z : ℝ) (f : Fin n → Fin m → ℝ) (R : Finset (Fin n)) (A : Bundle m) (l : ℝ) :=
  ∃ F c w, Forest f w c R A F ∧ lam F ∧
    (∀ Z ∈ F, (2 ≤ Z.card ∧ Z.card ≤ 4) ∧ 0 ≤ c Z) ∧
    (∀ e ∈ A, 0 ≤ w e) ∧ l ≤ net z F c + (7/6-z) * (∑ e ∈ A, w e)

lemma combine_marks {z : ℝ} (h : assigned z f R A r) (h' : held z f S B s)
    (hr : Disjoint R S) (hd : Disjoint A B) : held z f (R ∪ S) (A ∪ B) (r+s) := by
  obtain ⟨F,c,w,tr,hl,hF,hw,hz,eq⟩ := h
  obtain ⟨G,d,v,fr,hl',hG,hv,eq'⟩ := h'
  have ins := tree_inside tr
  have ins' := (forest_pays fr ∅).1
  have hfg := apart ins ins' hd
  let k Z := if Z ∈ F then c Z else d Z
  let u e := if e ∈ A then w e else v e
  have kc (Z) (hZ : Z ∈ F) : k Z = c Z := if_pos hZ
  have kd (Z) (hZ : Z ∈ G) : k Z = d Z := if_neg (disjoint_right.mp hfg hZ)
  have uw (e) (he : e ∈ A) : u e = w e := if_pos he
  have uv (e) (he : e ∈ B) : u e = v e := if_neg (disjoint_right.mp hd he)
  obtain ⟨j,hz,hz'⟩ := hz
  refine ⟨F ∪ G,k,u,Forest.add hr hd (tree_change tr uw kc) ⟨j,hz,(uw j hz).trans hz'⟩
    (forest_change fr uv kd),union_lam ins ins' hd hl hl',?_,?_,?_⟩
  · intro Z hZ
    rcases mem_union.mp hZ with h|h
    · rw [kc _ h]; exact hF _ h
    rw [kd _ h]; exact hG _ h
  · intro e he
    rcases mem_union.mp he with h|h
    · rw [uw _ h]; exact hw _ h
    rw [uv _ h]; exact hv _ h
  have hn : net z (F ∪ G) k = net z F c + net z G d := by
    unfold net
    rw [concat_total hfg kc kd,sum_union hfg,
      sum_congr (s₁:=F) (s₂:=F) rfl (fun Z hZ =>
        congrArg (fun t => t*tariff z Z.card) (kc _ hZ)),
      sum_congr (s₁:=G) (s₂:=G) rfl (fun Z hZ =>
        congrArg (fun t => t*tariff z Z.card) (kd _ hZ))]
    ring
  rw [hn,sum_union hd,sum_congr (s₁:=A) (s₂:=A) rfl uw,
    sum_congr (s₁:=B) (s₂:=B) rfl uv]
  linarith only [eq,eq']

abbrev Mark (n m : ℕ) := Fin n × Track (Fin n) (Fin m)

def parts (p : Mark n m) := items p.2

def aligned (ok : Fin n → Fin m → Prop) (p : Mark n m) :=
  p.1 ∈ (parts p).1 ∧ legal ok p.2

def penalty (z : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) (p : Mark n m) :=
  let k := match p.2 with
    | .one .. => HalfBand.one z
    | .two .. => HalfBand.two z
    | .three .. => HalfBand.three z
  k * floorCost b p.2 + 2*(groupFee z-pairFee z)*(((parts p).1.map a).sum - a p.1)

lemma marked_debit (z : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) (p : Mark n m)
    (hn : (parts p).1.Nodup) (hm : (parts p).2.Nodup) :
    marked z a b p.1 p.2 =
      (7/6-pairFee z)*(∑ i ∈ (parts p).1.toFinset, a i) +
      (7/6-z)*(∑ e ∈ (parts p).2.toFinset, b e) - penalty z a b p := by
  have hv : (parts p).1.toFinset.val = (parts p).1 := by rw [Multiset.toFinset_val,hn.dedup]
  have hs : ((parts p).1.map a).sum = ∑ i ∈ (parts p).1.toFinset, a i := by
    change _ = ((parts p).1.toFinset.val.map a).sum
    rw [hv]
  unfold penalty
  rw [hs]
  simp only [marked,parts,Finset.card_def,
    Multiset.toFinset_val,(show (items p.2).1.Nodup from hn).dedup,
    (show (items p.2).2.Nodup from hm).dedup]
  rcases p with ⟨r,p⟩
  cases p <;> norm_num [items,Multiset.insert_eq_cons,HalfBand.one,HalfBand.two,HalfBand.three] <;> ring

lemma gather_marks (z : ℝ) (lo : 1/3 ≤ z) (up : z ≤ 7/15)
    (L : List (Mark n m)) (hn : (L.map parts).sum.1.Nodup)
    (hm : (L.map parts).sum.2.Nodup) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ e, 0 ≤ b e) (hl : ∀ p ∈ L, aligned (fun i e => a i + b e = f i e) p) :
    held z f (L.map parts).sum.1.toFinset (L.map parts).sum.2.toFinset
      ((7/6-pairFee z)*(∑ i ∈ (L.map parts).sum.1.toFinset, a i) +
       (7/6-z)*(∑ e ∈ (L.map parts).sum.2.toFinset, b e) - (L.map (penalty z a b)).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Prod.fst_zero,Prod.snd_zero,Multiset.toFinset_zero]
    exact ⟨∅,fun _ => 0,fun _ => 0,Forest.nil,by simp [lam],by simp,by simp,
      by simp [net,total]⟩
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,
      Multiset.nodup_add,Multiset.toFinset_add] at hn hm ⊢
    have hr := Multiset.disjoint_toFinset.mpr hn.2.2
    have hd := Multiset.disjoint_toFinset.mpr hm.2.2
    obtain ⟨hi,ht⟩ := hl p (by simp)
    have h := half_bundle_price_marked_path f a b z lo up p.2 hn.1 hm.1 ha hb p.1
      (Multiset.mem_toFinset.mpr hi) ht
    rw [marked_debit z a b p hn.1 hm.1] at h
    have h' := ih hn.2.1 hm.2.1 (fun q hq => hl q (List.mem_cons_of_mem p hq))
    rw [sum_union hr,sum_union hd]
    have hh := combine_marks h h' hr hd
    change held z f ((parts p).1.toFinset ∪ _) ((parts p).2.toFinset ∪ _) _ at hh
    convert hh using 1 <;> first | rfl | ring
end HalfTree
end

open Finset HalfTree HalfForest HalfMenus HalfReserve HalfTrace HalfZone HalfBand
set_option maxHeartbeats 1800000

theorem half_bundle_price_marked_cover
    {n m : ℕ} (b d W X : ℝ) (f : Fin n → Fin m → ℝ) (p q g h u v : Price m)
    (α : Fin n → ℝ) (β : Fin m → ℝ) (L : List (Mark n m))
    (hc : (L.map parts).sum = ((univ : Finset (Fin n)).val,(univ : Finset (Fin m)).val))
    (ha : ∀ i, 0 ≤ α i) (hβ : ∀ e, 0 ≤ β e)
    (hl : ∀ t ∈ L, aligned (fun i e => α i + β e = f i e) t)
    (hX : X + (L.map (penalty (b+d) α β)).sum ≤
      (7/6-pairFee (b+d))*(∑ i, α i) + (7/6-(b+d))*(∑ e, β e))
    (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b+d) (up : b+d ≤ 7/15)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * (X + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  have hsav := HalfTree.gather_marks (b+d) lo up L (by rw [hc]; exact Finset.nodup _)
    (by rw [hc]; exact Finset.nodup _) ha hβ hl
  rw [hc] at hsav
  have h' : held (b+d) f univ univ
      ((7/6-pairFee (b+d))*(∑ i, α i) + (7/6-(b+d))*(∑ e, β e) -
        (L.map (penalty (b+d) α β)).sum) := by simpa using hsav
  obtain ⟨F,c,w,hf,hL,hc',hw',he⟩ := h'
  refine half_bundle_price_band_reserve b d ((∑ e, w e)+HalfTree.total F c) W X
    p q g h u v F c w hb hd lo up hp hq hp' hq' hg0 hh0 hs ht hL
    (fun Z h => (hc' Z h).1) (fun Z h => (hc' Z h).2) (fun e => hw' e (mem_univ _)) ?_ ?_
  · unfold net at he
    linarith only [hX,he]
  intro A B hdis
  obtain ⟨a,ha,hav,hprice⟩ := half_bundle_price_tree_reserve f w c univ F hf (A ∪ B)
  exact le_trans (add_le_add (add_le_add hprice le_rfl) le_rfl) (hw _ _ _ hdis ha hav)
