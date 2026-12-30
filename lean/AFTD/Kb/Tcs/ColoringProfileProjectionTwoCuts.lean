import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionKernel
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching
import AFTD.Kb.Tcs.ColoringProfileProjectionTest
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_two_cuts

Topic: information   Node: 72437d52afde

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and the ordered block test. The growth formula in arXiv:2612.27023 and the bounded-size regime of arXiv:2612.29650, Theorem 11. Extends the earlier three-row projection by squarefree subset convolution. See state/campaigns/color3473/TwoProbes.md.

For any family F of subsets of Fin n and m new rows R, assume real 0<z<1, L+z<1, ColoringProjection.Safe F z E, and size upper bounds s on Fin (m+1) with |R j|z ≤ s(j.succ). If ColoringKernel.testTwo s 0 z E L holds, then ColoringProjection.Safe (F ∪ ColoringKernel.rows R) z L. This test for a query at position 0 quantifies over all fitting support counts k, corrections w satisfying cuts and classCuts, and their effective matching solutions. In addition to the single cuts, for every ordered pair of distinct classes U,V the sum of w(C)/(1−z)^(|C|−2) over families containing both is bounded by C_U C_V (1−z)/(1−z+C_V) with C_U=z k_U+E.
-/

namespace ColoringKernel
noncomputable section
open Finset ColoringProjection ColoringDiff ColoringScan
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : SetFn n}
  {z E : ℝ} {K : Finset (Fin n) → Fin n → SetFn n} {G D X Y : Finset (Fin n)}

def area (G D : Finset (Fin n)) (K : Finset (Fin n) → Fin n → SetFn n) (z : ℝ) (x : Fin n) :=
  ∑ s ∈ D.powerset, K G x s / (1-z)^s.card

lemma joint_price (zp : 0 < z) (zz : z < 1) (r : Rec F z W)
    (pos : ∀ T, 0 < W T) (k : kernel F z W K) {x y : Fin n} (ne : x ≠ y)
    (xd : x ∉ D) (yd : y ∉ D) :
    ∑ s ∈ D.powerset, ColoringKernel.weight K G (insert x (insert y s)) / (1-z)^s.card ≤
      area G D K z y * area G D K z x := by
  have p (A) (x) (B) : 0 ≤ K A x B := totalK zp r pos k B x 0 A
  let f := fun t u : Finset (Fin n) => (K G y t / (1-z)^t.card) * (K G x u / (1-z)^u.card)
  calc
    _ ≤ ∑ s ∈ D.powerset, ∑ t ∈ s.powerset, f t (s \ t) := by
      refine sum_le_sum fun s hs => ?_
      have u := notMem_mono (mem_powerset.mp hs) yd
      have v : x ∉ insert y s := by simp [ne,notMem_mono (mem_powerset.mp hs) xd]
      rw [wt_ins pos k v,recK pos k u,conv,sum_div]
      refine sum_le_sum fun t ht => ?_
      have a : 0 ≤ restrictK F K G x y t := by
        simp only [restrictK,mask]
        split
        · exact le_rfl
        unfold ColoringKernel.mask
        split
        · exact p _ _ _
        exact le_rfl
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self (K G y t) a) (p G x (s \ t))) (by positivity))
      have e : t.card + (s \ t).card = s.card := by
        rw [Nat.add_comm,card_sdiff_add_card_eq_card (mem_powerset.mp ht)]
      unfold f
      rw [div_mul_div_comm,← pow_add,e]
    _ = ∑ t ∈ D.powerset, ∑ u ∈ (D \ t).powerset, f t u := flip D f
    _ ≤ _ := by
      unfold area
      rw [sum_mul]
      refine sum_le_sum fun t _ => ?_
      rw [mul_sum]
      refine sum_le_sum_of_subset_of_nonneg (fun u h =>
        mem_powerset.mpr ((mem_powerset.mp h).trans sdiff_subset)) ?_
      intro u _ _
      exact mul_nonneg (div_nonneg (p _ _ _) (by positivity))
        (div_nonneg (p _ _ _) (by positivity))

lemma area_sum (zp : 0 < z) (zz : z < 1) (r : Rec F z W)
    (pos : ∀ T, 0 < W T) (k : kernel F z W K) (safe : Safe F z E)
    (gd : Disjoint G D) (xd : Disjoint X (G ∪ D)) :
    (∑ x ∈ X, area G D K z x) ≤ (X.card:ℝ)*z + E := by
  refine le_trans ?_ (cut_bound zp zz r pos k safe gd xd)
  apply le_of_eq
  refine sum_congr rfl fun x hx => ?_
  refine sum_congr rfl fun s hs => ?_
  rw [wt_ins pos k (notMem_mono ((mem_powerset.mp hs).trans subset_union_right)
    (disjoint_left.mp xd hx))]

lemma area_extra (zp : 0 < z) (zz : z < 1) (r : Rec F z W)
    (pos : ∀ T, 0 < W T) (k : kernel F z W K) (safe : Safe F z E)
    (gd : Disjoint G D) (xd : Disjoint X (G ∪ D)) (yd : Disjoint Y (G ∪ D)) (xy : Disjoint X Y) :
    (∑ x ∈ X, area G D K z x) + (∑ x ∈ X, ∑ y ∈ Y, ∑ s ∈ D.powerset,
      ColoringKernel.weight K G (insert x (insert y s)) / (1-z)^s.card) / (1-z)
    ≤ (X.card:ℝ)*z + E := by
  obtain ⟨yg,ye⟩ := disjoint_union_right.mp yd
  have o : Disjoint X (G ∪ (D ∪ Y)) := by
    rw [← union_assoc]
    exact disjoint_union_right.mpr ⟨xd,xy⟩
  have e : (D ∪ Y) \ Y = D := by
    ext x
    simp only [mem_sdiff,mem_union]
    have a : x ∈ Y → x ∉ D := fun h => disjoint_left.mp ye h
    grind
  refine le_trans ?_ (cut_bound zp zz r pos k safe (disjoint_union_right.mpr ⟨gd,yg.symm⟩) o)
  rw [sum_div,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  let f := fun s : Finset (Fin n) => ColoringKernel.weight K G (insert x s) / (1-z)^s.card
  have nn (s) : 0 ≤ f s := div_nonneg (wt_good zp r pos k _ 0 _) (by positivity)
  have a : area G D K z x = ∑ s ∈ D.powerset, f s := by
    refine sum_congr rfl fun s hs => ?_
    unfold f
    rw [wt_ins pos k (notMem_mono ((mem_powerset.mp hs).trans subset_union_right)
      (disjoint_left.mp xd hx))]
  have l := cut_letter Y (D ∪ Y) f subset_union_right
  rw [e,← sum_filter] at l
  have b : (∑ y ∈ Y, ∑ s ∈ D.powerset, ColoringKernel.weight K G (insert x (insert y s)) /
      (1-z)^s.card) / (1-z) = ∑ y ∈ Y, ∑ s ∈ D.powerset, f (insert y s) := by
    rw [sum_div]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_div]
    refine sum_congr rfl fun s hs => ?_
    unfold f
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) (disjoint_left.mp ye hy)),
      pow_succ,div_div]
  rw [a,b,← l]
  have dj : Disjoint D.powerset ((D ∪ Y).powerset.filter fun s => (s ∩ Y).card = 1) := by
    refine disjoint_left.mpr fun s hs h => ?_
    have q := (mem_filter.mp h).2
    rw [disjoint_iff_inter_eq_empty.mp (ye.symm.mono_left (mem_powerset.mp hs)),card_empty] at q
    omega
  rw [← sum_union dj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => nn s)
  exact union_subset (fun s hs => mem_powerset.mpr
    ((mem_powerset.mp hs).trans subset_union_left)) (filter_subset ..)

end
end ColoringKernel

open Finset ColoringProjection ColoringKernel ColoringDiff in
theorem coloring_profile_projection_two_probes {n : ℕ} {F : Finset (Finset (Fin n))}
    {W : SetFn n} {z E : ℝ} {K : Finset (Fin n) → Fin n → SetFn n}
    {G D X Y : Finset (Fin n)}
    (zp : 0 < z) (zz : z < 1) (r : Rec F z W) (safe : Safe F z E)
    (k : ColoringKernel.kernel F z W K) (gd : Disjoint G D)
    (xd : Disjoint X (G ∪ D)) (yd : Disjoint Y (G ∪ D)) (xy : Disjoint X Y) :
    ∑ x ∈ X, ∑ y ∈ Y, ∑ s ∈ D.powerset,
      ColoringKernel.weight K G (insert x (insert y s)) / (1-z)^s.card ≤
      ((X.card:ℝ)*z + E) * ((Y.card:ℝ)*z + E) * (1-z) / (1-z+((Y.card:ℝ)*z + E)) := by
  have pos (T) := (safe W r T).1
  have a := ColoringKernel.area_sum zp zz r pos k safe gd xd
  have b := ColoringKernel.area_sum zp zz r pos k safe gd yd
  have nn (s : Finset (Fin n)) : 0 ≤ ∑ x ∈ s, ColoringKernel.area G D K z x :=
    sum_nonneg fun x _ => sum_nonneg fun t _ =>
      div_nonneg (totalK zp r pos k t x 0 G) (by positivity)
  let J := ∑ x ∈ X, ∑ y ∈ Y, ∑ s ∈ D.powerset,
      ColoringKernel.weight K G (insert x (insert y s)) / (1-z)^s.card
  let C := (Y.card:ℝ)*z + E
  let A := ∑ x ∈ X, ColoringKernel.area G D K z x
  have h : J ≤ A * C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left b (nn X))
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [mul_comm]
    exact joint_price zp zz r pos k (fun e => disjoint_left.mp xy hx (e.symm ▸ hy))
      (fun h => disjoint_left.mp xd hx (mem_union_right _ h))
      (fun h => disjoint_left.mp yd hy (mem_union_right _ h))
  have e : A + J/(1-z) ≤ (X.card:ℝ)*z + E :=
    area_extra zp zz r pos k safe gd xd yd xy
  have nc : 0 ≤ C := (nn Y).trans b
  have rz := sub_pos.mpr zz
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg rz nc)).mpr
  have ee := (div_le_iff₀ rz).mp (le_sub_iff_add_le'.mpr e)
  change J * (1-z+C) ≤ ((X.card:ℝ)*z + E) * C * (1-z)
  linarith only [mul_le_mul_of_nonneg_right ee nc, mul_le_mul_of_nonneg_right h rz.le]




namespace ColoringKernel
noncomputable section
open Finset ColoringDiff ColoringProjection ColoringScan
variable {n m : ℕ} {J : Fin m → Finset (Fin n)} {G D X Y : Finset (Fin n)}
  {z E L : ℝ} {h : SetFn n} {F : Finset (Finset (Fin n))} {W V : SetFn n}

def classCuts (z E : ℝ) (k : Finset (Fin m) → ℕ) (w : Family m → ℝ) : Prop :=
  ∀ U V, U ≠ V →
    (∑ C, if U ∈ C then (if V ∈ C then w C / (1-z)^(C.card-2) else 0) else 0) ≤
    ((k U : ℝ)*z+E) * ((k V : ℝ)*z+E)*(1-z)/(1-z+((k V : ℝ)*z+E))

lemma two_letter (f : SetFn n) (xd : X ⊆ D) (yd : Y ⊆ D) (xy : Disjoint X Y) :
    (∑ t ∈ D.powerset, if (t ∩ X).card = 1 then
       (if (t ∩ Y).card = 1 then f t else 0) else 0) =
      ∑ x ∈ X, ∑ y ∈ Y, ∑ s ∈ ((D \ X) \ Y).powerset, f (insert x (insert y s)) := by
  have e : Y ⊆ D \ X := fun y h => mem_sdiff.mpr ⟨yd h,disjoint_right.mp xy h⟩
  rw [cut_letter X D _ xd]
  apply sum_congr rfl
  intro x hx
  have eq (t : Finset (Fin n)) : insert x t ∩ Y = t ∩ Y := by
    ext y
    have b := disjoint_left.mp xy hx
    simp only [mem_inter,mem_insert]
    grind
  simpa only [eq] using cut_letter Y (D \ X) (fun s => f (insert x s)) e

lemma reduce_two (zz : z < 1) (touch : touchAll J D) (di : Disjoint G D)
    (pos : ∀ t, 0 ≤ h t)
    (bound : ∀ A O P, Disjoint G A → Disjoint O (G ∪ A) → Disjoint P (G ∪ A) → Disjoint O P →
        ∑ x ∈ O, ∑ y ∈ P, ∑ t ∈ A.powerset, h (insert x (insert y t)) / (1-z)^t.card ≤
        ((O.card:ℝ)*z+E)*((P.card:ℝ)*z+E)*(1-z)/(1-z+((P.card:ℝ)*z+E))) :
    classCuts z E (numbers J D) (bucket J D (surplus J z h)) := by
  intro U V ne
  let X := D.filter (fun x => hits J {x} = U)
  let Y := D.filter (fun x => hits J {x} = V)
  let A := (D \ X) \ Y
  let u := surplus J z h
  have xd : X ⊆ D := filter_subset ..
  have yd : Y ⊆ D := filter_subset ..
  have xy : Disjoint X Y := disjoint_left.mpr fun _ a b =>
    ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have bt := bucket_sum J D u (fun C =>
    if U ∈ C then (if V ∈ C then (1:ℝ) / (1-z)^(C.card-2) else 0) else 0)
  simp only [mul_ite,mul_zero,← mul_div_assoc,mul_one] at bt
  rw [bt]
  have eq : (∑ t ∈ D.powerset, if U ∈ classes J t then (if V ∈ classes J t then
      u t / (1-z)^((classes J t).card-2) else 0) else 0) =
      ∑ t ∈ D.powerset, if (t ∩ X).card = 1 then (if (t ∩ Y).card = 1 then
        u t / (1-z)^(t.card-2) else 0) else 0 := by
    refine sum_congr rfl fun t ht => ?_
    by_cases b : u t = 0
    · simp [b]
    have c := surplus_clean b
    have q (B) : (t ∩ D.filter (fun x => hits J {x} = B)).card = 1 ↔ B ∈ classes J t := by
      have r := classify_cut touch (mem_powerset.mp ht) c {B}
      simp only [mem_singleton] at r
      rw [← r]
      by_cases g : B ∈ classes J t
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr g),card_singleton]
        simp [g]
      rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr g)]
      simp [g]
    unfold X Y
    simp only [q U,q V,classes_card touch (mem_powerset.mp ht) c]
  rw [eq,two_letter _ xd yd xy]
  have xs : Disjoint X A := disjoint_left.mpr fun _ hx ha =>
    (mem_sdiff.mp (mem_sdiff.mp ha).1).2 hx
  have ys : Disjoint Y A := disjoint_left.mpr fun _ hy ha => (mem_sdiff.mp ha).2 hy
  have ax := disjoint_union_right.mpr ⟨di.symm.mono_left xd,xs⟩
  have ay := disjoint_union_right.mpr ⟨di.symm.mono_left yd,ys⟩
  have da : Disjoint G A := di.mono_right (sdiff_subset.trans sdiff_subset)
  refine le_trans ?_ (bound A X Y da ax ay xy)
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun t ht => ?_
  have xt := notMem_mono (mem_powerset.mp ht) (disjoint_left.mp xs hx)
  have yt := notMem_mono (mem_powerset.mp ht) (disjoint_left.mp ys hy)
  have a : x ∉ insert y t := by
    have d : x ≠ y := fun e => (disjoint_left.mp xy hx) (e.symm ▸ hy)
    simp [xt,d]
  have f : (insert x (insert y t)).card = t.card + 2 := by
    rw [card_insert_of_notMem a,card_insert_of_notMem yt]
  have s : (insert x (insert y t)).card ≠ 1 := by omega
  simp only [u,surplus,if_neg s,sub_zero]
  rw [f,Nat.add_sub_cancel]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold ok
  split
  · exact le_rfl
  exact pos _

def testTwo (s : Fin m → ℝ) (i : Fin m) (z E L : ℝ) : Prop :=
  ∀ (k : Finset (Fin m) → ℕ) (w : Family m → ℝ) (P : SetFn m),
    cuts z E k w → classCuts z E k w →
    (∀ j, j ≠ i → through (nominal k z) j ≤ s j) →
    matching (effective z k w) P →
    (1-L-through (nominal k z) i) * P (univ.erase i) ≤ P univ

lemma transferTwo {i : Fin m} {s : Fin m → ℝ} (zp : 0 < z) (zz : z < 1)
    (r : Rec F z W) (safe : Safe F z E) (p : Rec (F ∪ rows J) z V)
    (ht : testTwo s i z E L) (hs : ∀ j, j ≠ i → ((J j).card:ℝ)*z ≤ s j)
    (A : Finset (Fin n)) (d : Disjoint A (J i)) :
    (1-L-((J i).card:ℝ)*z) * V A ≤ V (A ∪ J i) := by
  let D := (A ∪ J i).filter fun x => ∃ j, x ∈ J j
  let G := (A ∪ J i) \ D
  have sub : J i ⊆ D := fun x hx => mem_filter.mpr ⟨mem_union_right A hx,⟨i,hx⟩⟩
  have di : Disjoint G D := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have touch : touchAll J D := fun _ h => (mem_filter.mp h).2
  have off (x) (hx : x ∈ G) (j) : x ∉ J j :=
    fun m => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,⟨j,m⟩⟩)
  have w (U) := (safe W r U).1
  obtain ⟨K,kern⟩ := kernel_exists F z w
  let h := ColoringKernel.weight K G
  have pos (t) : 0 ≤ h t := wt_good zp r w kern t 0 G
  have h1 (x) : h {x} = z * ratio F W G x :=
    (wt_ins w kern (notMem_empty x)).trans (baseK kern w x)
  have a' : markedRec (moment F z W G) h := by
    intro s x hx
    rw [root kern hx]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [show h = ColoringKernel.weight K G from rfl,wt_ins w kern (notMem_mono (mem_powerset.mp ht) hx)]
  have mat := projecting r w p off di touch a'
  have ge (x) : z ≤ h {x} := by
    rw [h1]
    exact le_mul_of_one_le_right zp.le (ratio_ge zp r w G x)
  let k := numbers J D
  have good := projected_cuts zz touch di pos ge
    (fun _ _ d e => cut_bound zp zz r w kern safe d e)
  have extra := reduce_two zz touch di pos
    (fun _ _ _ d e f a => coloring_profile_projection_two_probes zp zz r safe kern d e f a)
  have eq (j) : through (nominal k z) j = ((D ∩ J j).card:ℝ)*z := by
    have e : nominal k z = single J D (fun _ => z) :=
      funext fun U => (single_const J D z U).symm
    rw [e,single_through]
  have hs' (j) (hj : j ≠ i) : through (nominal k z) j ≤ s j := by
    rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le) (hs j hj)
  rw [bucket_eq J D z h] at mat
  have a := ht k _ _ good extra hs' mat
  have top : act J D univ = D := by ext x; simp [act]
  have full : G ∪ D = A ∪ J i := sdiff_union_of_subset (filter_subset ..)
  have small : G ∪ (D \ J i) = A := by
    ext x
    have v := @sub x
    have a' : x ∈ A → x ∉ J i := fun hx => disjoint_left.mp d hx
    have b : x ∈ G ∪ D ↔ x ∈ A ∪ J i := by rw [full]
    simp only [mem_union,mem_sdiff] at b ⊢
    grind
  rw [eq,inter_eq_right.mpr sub,act_erase,top,full,small,← mul_div_assoc] at a
  exact (div_le_div_iff_of_pos_right (w G)).mp a

end
end ColoringKernel

open Finset ColoringKernel ColoringProjection in
theorem coloring_profile_projection_two_cuts {n m : ℕ} {F : Finset (Finset (Fin n))}
    {z E L : ℝ} (R : Fin m → Finset (Fin n)) (zp : 0 < z) (zz : z < 1)
    (cap : L+z < 1) (safe : Safe F z E)
    (s : Fin (m+1) → ℝ) (size : ∀ j, ((R j).card:ℝ)*z ≤ s j.succ)
    (ht : ColoringKernel.testTwo s 0 z E L) : Safe (F ∪ rows R) z L := by
  obtain ⟨W,_,r⟩ := coloring_profile_indep_recurrence F z
  intro V v
  refine safe_of_query v cap ?_
  intro A Q d
  obtain ⟨U,_,p⟩ := coloring_profile_indep_recurrence (insert Q (F ∪ rows R)) z
  have id : F ∪ rows (withQuery R Q) = insert Q (F ∪ rows R) := by
    rw [withQuery_rows]
    ext
    simp [or_left_comm]
  have p' : Rec (F ∪ rows (withQuery R Q)) z U := id.symm ▸ (show Rec _ _ _ from p)
  have size' (j : Fin (m+1)) (hj : j ≠ 0) : (((withQuery R Q) j).card:ℝ)*z ≤ s j := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simpa [withQuery] using size j
  have h := ColoringKernel.transferTwo zp zz r safe p' ht size' A (by simpa [withQuery] using d)
  obtain ⟨sm,full⟩ := query_value v p d
  simp only [withQuery,Fin.cons_zero,sm,full] at h
  linarith only [h]
