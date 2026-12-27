import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileThreeNested
import AFTD.Kb.Tcs.ColoringProfileTripleEval
import AFTD.Kb.Tcs.ColoringProfileTripleRealize
import AFTD.Kb.Tcs.ColoringProfileTripleScalar
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileExistsRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# coloring_profile_greedy_clipping_failure

Topic: information   Node: 9c1ce8ed2b41

Provenance: original. Related work: OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. Experiment 82413. Strengthening proposed and refuted in IN-2886 after experiments 82326, 82328 and 82336. Auxiliary tests also refute taking all counts, ordering by size or clipping only the final count (82296, 82321, 82387).

There are a natural n, a family A indexed by Fin 3 of finite subsets of Fin n, and a real z with all the following properties. For all i we have 0 ≤ i, |A i| ≤ |A 0| and 2 ≤ |A i|. A is injective and Finset.univ.biUnion A = Finset.univ. Let U i denote (Finset.Iio i).biUnion A, the union of the rows strictly before i. For every i < j with i ≠ 0, the number of letters of A j in U i is at most the number of letters of A i in U i. For every i ≠ 0 having a later index, some j < i satisfies A i ∩ U i ⊆ A j. The size function s = (fun i => (A i).card) equals ![1152,1152,1020]. The sizes of A 1 ∩ U 1 and A 2 ∩ U 2 are 1 and 362 respectively. The real z satisfies IsGraphIndepRadius for the covered graph of Finset.univ.image A. For every load function k from Fin 3 to the natural numbers, if ColoringAnchor.valid s k 0 holds and k i ≤ |A i ∩ U i| for all i ≠ 0, then 0 < ColoringAnchor.cost s k 0 z. In both predicates the size function comes first, the load function k second and the anchor index 0 third.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

lemma ColoringGap.raw (a b c r k : ℕ) (z : ℝ) :
    let u := 1 - ((b-r : ℕ) : ℝ) * z
    let v := 1 - ((c-k : ℕ) : ℝ) * z
    ColoringAnchor.cost ![a,b,c] ![a,r,k] 0 z = u*v -
      z * (∑ j : Fin a, (if j.val < r then (1 : ℝ) else u) * (if j.val < k then (1 : ℝ) else v)) := by
  intro u v
  unfold ColoringAnchor.cost
  simp only [Fin.prod_univ_three]
  change (1 - ((a-a : ℕ) : ℝ) * z) * u * v -
    z * (∑ j : Fin a, (if j.val < a then (1 : ℝ) else 1 - ((a-a : ℕ) : ℝ) * z) *
      (if j.val < r then (1 : ℝ) else u) * (if j.val < k then (1 : ℝ) else v)) = _
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, ite_self, one_mul]

set_option autoImplicit false
set_option relaxedAutoImplicit false
open ColoringAnchor in
set_option maxHeartbeats 1400000 in
theorem coloring_profile_size_order_failure :
    ColoringTri.val 0 1 1 0 6 3 0 (4/29) < 0 ∧
      ∀ (i : ℕ), i ≤ 2 → ∀ z : ℝ, 0 ≤ z → z ≤ 4/29 →
        0 < ColoringAnchor.cost ![7,4,2] ![7,0,i] 0 z := by
  refine ⟨by norm_num [ColoringTri.val], ?_⟩
  intro i hi z _ hz
  have u : 0 ≤ 4-29*z := by linarith
  have h : 0 < 1-4*z := by linarith
  interval_cases i
  · apply lt_of_lt_of_eq (mul_pos h (show 0 < (1-2*z)*(1-7*z) from mul_pos (by linarith) (by linarith)))
    (rw [ColoringGap.raw]; repeat rw [Fin.sum_univ_succ]) <;> norm_num [Fin.prod_univ_succ,Fin.sum_univ_zero]
    <;> ring
  · apply lt_of_lt_of_eq (mul_pos h (show 0 < 1-8*z+6*z^2 by nlinarith only [u,sq_nonneg (4-29*z)]))
    (rw [ColoringGap.raw]; repeat rw [Fin.sum_univ_succ]) <;> norm_num [Fin.prod_univ_succ,Fin.sum_univ_zero]
    <;> ring
  · apply lt_of_lt_of_eq (mul_pos h (show 0 < 1-7*z by linarith))
    (rw [ColoringGap.raw]; repeat rw [Fin.sum_univ_succ]) <;> norm_num [Fin.prod_univ_succ,Fin.sum_univ_zero]
    <;> ring

open ColoringAnchor in
set_option maxHeartbeats 1400000 in
theorem coloring_profile_late_clipping_failure :
    ColoringTri.val 0 1 1 3 1 0 2 (5/33) < 0 ∧
      ∀ (i : ℕ), i ≤ 2 → ∀ z : ℝ, 0 ≤ z → z ≤ 5/33 →
        0 < ColoringAnchor.cost ![5,4,4] ![5,3,i] 0 z := by
  refine ⟨by norm_num [ColoringTri.val], ?_⟩
  intro i hi z _ hz
  have u : 0 ≤ 5-33*z := by linarith
  interval_cases i <;> (rw [ColoringGap.raw]; repeat rw [Fin.sum_univ_succ]) <;> norm_num [Fin.prod_univ_succ,Fin.sum_univ_zero] <;>
    nlinarith only [u,sq_nonneg (5-33*z),pow_nonneg u 3]

set_option autoImplicit false
set_option relaxedAutoImplicit false

open ColoringAnchor in
theorem coloring_profile_reuse_obstruction :
    ColoringTri.val 0 1 1 1 0 0 0 (1/3) = 0 ∧
    (∀ z : ℝ, 0 ≤ z → z < 1/3 → 0 < ColoringTri.val 0 1 1 1 0 0 0 z) ∧
    ColoringAnchor.cost ![2,2,2] ![2,1,2] 0 (1/3) = 1/9 ∧
    0 < ColoringAnchor.cost ![2,2,2] ![2,1,2] 0 (1/3) ∧
    ColoringAnchor.cost ![2,2,2] ![2,1,1] 0 (1/3) = -1/27 ∧
    ColoringAnchor.cost ![2,2,2] ![2,1,1] 0 (1/3) < 0 := by
  have a : ColoringAnchor.cost ![2,2,2] ![2,1,2] 0 (1/3) = 1/9 := by
    rw [ColoringGap.raw]
    norm_num [Fin.sum_univ_two]
  have b : ColoringAnchor.cost ![2,2,2] ![2,1,1] 0 (1/3) = -1/27 := by
    rw [ColoringGap.raw]
    norm_num [Fin.sum_univ_two]
  refine ⟨by norm_num [ColoringTri.val], ?_, a, by rw [a]; norm_num,
    b, by rw [b]; norm_num⟩
  intro z _ hz
  norm_num [ColoringTri.val]
  linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringGap
noncomputable section

def x0 : ℝ := 1457 + 1/730

lemma orig : ColoringTri.val 0 361 1 1 1150 790 658 x0⁻¹ < 0 := by
  norm_num [ColoringTri.val, x0]

/-- At x0 the integer minimum occurs at 357. For larger x every
fixed k gives a larger quadratic factor. -/
lemma lower (x : ℝ) (hx : x0 ≤ x) (k : ℕ) :
    10961/2 ≤ (x-1152+k)*(x-1020+k)-x*k := by
  have hdisc : 0 ≤ ((k:ℝ)-357)*((k:ℝ)-358+1/730) := by
    rcases (show k ≤ 356 ∨ k = 357 ∨ 358 ≤ k by omega) with hk | rfl | hk
    · have h : (k:ℝ) ≤ 356 := by exact_mod_cast hk
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · norm_num
    · have h : (358:ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg (by linarith) (by linarith)
  have hk : (0:ℝ) ≤ k := by positivity
  unfold x0 at hx
  have hm := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ x + (1457+1/730) - 2172 + (k:ℝ) by linarith)
  nlinarith only [hm, hdisc]

lemma gap (x : ℝ) (hx : x0 ≤ x) (r k : ℕ) (hr : r ≤ 1) :
    0 < (if k = 0 then (x-1020)*((x-1152+r)^2-x*r)
         else (x-1152+r)*((x-1152+k)*(x-1020+k)-x*k)-x*r*(1152-r)) := by
  have hx' : 1457 ≤ x := by unfold x0 at hx; linarith
  have cases_r : r = 0 ∨ r = 1 := by omega
  split
  · apply mul_pos (by linarith)
    rcases cases_r with rfl | rfl <;> norm_num <;>
      nlinarith only [hx', sq_nonneg (x-1457)]
  have h := lower x hx k
  rcases cases_r with rfl | rfl
  · norm_num
    exact mul_pos (by linarith) (by linarith)
  · norm_num
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ x-1152+1 by linarith)
    nlinarith only [hx', hp]

end
end ColoringGap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringGap
open Finset

lemma prefixSum {n k : ℕ} (hk : k ≤ n) (c : ℝ) :
    (∑ j : Fin n, if j.val < k then c else 0) = (k : ℝ) * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right hk, nsmul_eq_mul]

lemma sumTwo {n r k : ℕ} (hr : r ≤ 1) (hrn : r ≤ n) (hk : k ≤ n) (u v : ℝ) :
    (∑ j : Fin n, (if j.val < r then (1 : ℝ) else u) *
      (if j.val < k then (1 : ℝ) else v)) =
      n * (u*v) + k * (u*(1-v)) + r * ((1-u)*(if k = 0 then v else 1)) := by
  calc
    _ = ∑ j : Fin n, (u*v + (if j.val < k then u*(1-v) else 0) +
        (if j.val < r then (1-u)*(if k = 0 then v else 1) else 0)) := by
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> first | omega | ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, prefixSum hk, prefixSum hrn,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma costThree (a b r k : ℕ) (hr : r ≤ 1) (hra : r ≤ a) (hk : k ≤ a) (z : ℝ) :
    let u := 1 - ((a-r : ℕ) : ℝ) * z
    let v := 1 - ((b-k : ℕ) : ℝ) * z
    ColoringAnchor.cost ![a,a,b] ![a,r,k] 0 z = u*v -
      z * (a * (u*v) + k * (u*(1-v)) + r * ((1-u)*(if k = 0 then v else 1))) := by
  intro u v
  unfold ColoringAnchor.cost
  simp only [Fin.prod_univ_three]
  change (1 - ((a-a : ℕ) : ℝ) * z) * u * v -
    z * (∑ j : Fin a, (if j.val < a then (1 : ℝ) else 1 - ((a-a : ℕ) : ℝ) * z) *
      (if j.val < r then (1 : ℝ) else u) * (if j.val < k then (1 : ℝ) else v)) = _
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, ite_self, one_mul]
  rw [sumTwo hr hra hk u v]

set_option maxHeartbeats 500000 in
lemma scale (x : ℝ) (hx : 0 < x) (r k : ℕ) (hr : r ≤ 1) (hk : k ≤ 362) :
    x^3 * ColoringAnchor.cost ![1152,1152,1020] ![1152,r,k] 0 x⁻¹ =
      (if k = 0 then (x-1020)*((x-1152+r)^2-x*r)
       else (x-1152+r)*((x-1152+k)*(x-1020+k)-x*k)-x*r*(1152-r)) := by
  have hra : r ≤ 1152 := by omega
  have hka : k ≤ 1152 := by omega
  have hkb : k ≤ 1020 := by omega
  have eq := costThree 1152 1020 r k hr hra hka x⁻¹
  dsimp only at eq
  rw [eq, Nat.cast_sub hra, Nat.cast_sub hkb]
  push_cast
  by_cases e : k = 0
  · simp only [if_pos e]
    subst k
    simp only [Nat.cast_zero]
    field_simp
    ring
  · simp only [if_neg e]
    field_simp
    ring

end ColoringGap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringGap
open Finset ColoringRealize
set_option maxHeartbeats 1400000

lemma boxes :
    ∃ (n : ℕ) (X Y Z : Finset (Fin n)), 0 < n ∧
      X ∪ Y ∪ Z = univ ∧ (X ∩ Y ∩ Z).card = 0 ∧
      ((Y ∩ Z) \ X).card = 361 ∧ ((X ∩ Z) \ Y).card = 1 ∧
      ((X ∩ Y) \ Z).card = 1 ∧ (X \ (Y ∪ Z)).card = 1150 ∧
      (Y \ (X ∪ Z)).card = 790 ∧ (Z \ (X ∪ Y)).card = 658 := by
  let X := block 2961 0 2 ∪ block 2961 363 1150
  let Y := block 2961 0 1 ∪ block 2961 2 361 ∪ block 2961 1513 790
  let Z := block 2961 1 362 ∪ block 2961 2303 658
  refine ⟨2961,X,Y,Z,by omega,?_,ColoringRealize.count 0 (by omega) ?_,
    ColoringRealize.count 2 (by omega) ?_,ColoringRealize.count 1 (by omega) ?_,
    ColoringRealize.count 0 (by omega) ?_,ColoringRealize.count 363 (by omega) ?_,
    ColoringRealize.count 1513 (by omega) ?_,ColoringRealize.count 2303 (by omega) ?_⟩
  · ext x
    have hx := x.isLt
    simp only [X,Y,Z,mem_union,mem_block,mem_univ,iff_true]
    omega
  all_goals
    intro x
    simp only [X,Y,Z,mem_union,mem_inter,mem_sdiff,mem_block]
    omega

end ColoringGap

set_option maxHeartbeats 1300000 in
open Finset ColoringRows in
theorem coloring_profile_gap_rows :
    ∃ (n : ℕ) (A : Fin 3 → Finset (Fin n)), 0 < n ∧
      (∀ i, (0 : Fin 3) ≤ i) ∧
      (∀ i, (A i).card ≤ (A 0).card) ∧ (∀ i, 2 ≤ (A i).card) ∧
      Function.Injective A ∧ univ.biUnion A = univ ∧
      (∀ i j, i < j → i ≠ 0 →
        (A j ∩ (Iio i).biUnion A).card ≤ (A i ∩ (Iio i).biUnion A).card) ∧
      (∀ i, i ≠ 0 → (∃ j, i < j) → ∃ j, j < i ∧ A i ∩ (Iio i).biUnion A ⊆ A j) ∧
      (fun i => (A i).card) = ![1152,1152,1020] ∧
      (A 1 ∩ (Iio (1 : Fin 3)).biUnion A).card = 1 ∧
      (A 2 ∩ (Iio (2 : Fin 3)).biUnion A).card = 362 ∧
      ∀ z : ℝ,
        let G := coloring_profile_covered_graph (univ.image A)
        letI : DecidableRel G.Adj := Classical.decRel _
        (graph_indep_poly G).eval (-z) =
          (1-1150*z)*(1-790*z)*(1-658*z) -
          z*(361*(1-1150*z)+(1-790*z)+(1-658*z)) := by
  obtain ⟨n,X,Y,Z,pos,full,h,a,b,c,p,q,r⟩ := ColoringGap.boxes
  let A : Fin 3 → Finset (Fin n) := ![X,Y,Z]
  obtain ⟨sx,sy,sz⟩ := ColoringRows.tripleSize X Y Z
  rw [p,h,b,c] at sx
  rw [q,h,a,c] at sy
  rw [r,h,a,b] at sz
  have pre1 : (Iio (1 : Fin 3)).biUnion A = X := by
    rw [show Iio (1 : Fin 3) = {0} by decide]
    ext w
    simp [mem_biUnion,A,Fin.exists_fin_succ]
  have pre2 : (Iio (2 : Fin 3)).biUnion A = X ∪ Y := by
    rw [show Iio (2 : Fin 3) = {0,1} by decide]
    ext w
    simp [mem_biUnion,A,Fin.exists_fin_succ]
  have xy : (X ∩ Y).card = 1 := by
    have := card_sdiff_add_card_inter (X ∩ Y) Z
    omega
  have xz : (X ∩ Z).card = 1 := by
    have t := card_sdiff_add_card_inter (X ∩ Z) Y
    rw [inter_assoc X Z Y,inter_comm Z Y,← inter_assoc X Y Z] at t
    omega
  have one : (A 1 ∩ (Iio (1 : Fin 3)).biUnion A).card = 1 := by
    rw [pre1,inter_comm]
    exact xy
  have two : (A 2 ∩ (Iio (2 : Fin 3)).biUnion A).card = 362 := by
    rw [pre2]
    change (Z ∩ (X ∪ Y)).card = 362
    have := card_sdiff_add_card_inter Z (X ∪ Y)
    omega
  refine ⟨n,A,pos,?_,?_,?_,ColoringRows.inject X Y Z
    (by omega) (by omega) (by omega),?_,?_,?_,?_,one,two,?_⟩
  · intro i
    omega
  · intro i
    fin_cases i <;> norm_num [A,sx,sy,sz]
  · intro i
    fin_cases i <;> norm_num [A,sx,sy,sz]
  · rw [ColoringRows.union3]
    exact full
  · intro i j ij hi
    obtain ⟨rfl,rfl⟩ : i = 1 ∧ j = 2 := by omega
    rw [one,pre1,inter_comm]
    exact xz.le
  · rintro i hi ⟨j,ij⟩
    obtain rfl : i = 1 := by omega
    refine ⟨0,by decide,?_⟩
    rw [pre1]
    exact fun _ hu => (mem_inter.mp hu).2
  · funext i
    fin_cases i <;> norm_num [A,sx,sy,sz]
  intro z
  have im : univ.image A = {X,Y,Z} := ColoringRows.image3 A
  rw [im]
  have ev := coloring_profile_triple_eval X Y Z full z
  dsimp only at ev ⊢
  rw [h,a,b,c,p,q,r] at ev
  norm_num at ev
  exact ev

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset in
set_option maxHeartbeats 900000 in
theorem coloring_profile_greedy_clipping_failure :
    ∃ (n : ℕ) (A : Fin 3 → Finset (Fin n)) (z : ℝ),
      (∀ i, (0 : Fin 3) ≤ i) ∧
      (∀ i, (A i).card ≤ (A 0).card) ∧ (∀ i, 2 ≤ (A i).card) ∧
      Function.Injective A ∧ univ.biUnion A = univ ∧
      (∀ i j, i < j → i ≠ 0 →
        (A j ∩ (Iio i).biUnion A).card ≤ (A i ∩ (Iio i).biUnion A).card) ∧
      (∀ i, i ≠ 0 → (∃ j, i < j) → ∃ j, j < i ∧ A i ∩ (Iio i).biUnion A ⊆ A j) ∧
      (fun i => (A i).card) = ![1152,1152,1020] ∧
      (A 1 ∩ (Iio (1 : Fin 3)).biUnion A).card = 1 ∧
      (A 2 ∩ (Iio (2 : Fin 3)).biUnion A).card = 362 ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z ∧
      ∀ k, ColoringAnchor.valid (fun i => (A i).card) k 0 →
        (∀ i, i ≠ 0 → k i ≤ (A i ∩ (Iio i).biUnion A).card) →
        0 < ColoringAnchor.cost (fun i => (A i).card) k 0 z := by
  obtain ⟨n,A,hn,first,top,size,inj,cov,most,parent,sz,v,w,ev⟩ :=
    coloring_profile_gap_rows
  obtain ⟨z,hz⟩ := coloring_profile_exists_radius hn (univ.image A)
  refine ⟨n,A,z,first,top,size,inj,cov,most,parent,sz,v,w,hz,?_⟩
  have h0 : 0 < ColoringGap.x0 := by unfold ColoringGap.x0; norm_num
  have ub : z ≤ ColoringGap.x0⁻¹ := by
    by_contra! h
    have pos := hz.2.2 _ (inv_pos.mpr h0).le h
    have b := lt_of_lt_of_eq pos (ev ColoringGap.x0⁻¹)
    have neg := ColoringGap.orig
    norm_num only [ColoringTri.val,Nat.cast_ofNat,Nat.cast_zero,zero_add,one_mul] at neg
    exact (not_lt_of_ge neg.le) b
  have lb : ColoringGap.x0 ≤ z⁻¹ := (le_inv_comm₀ h0 hz.1).mpr ub
  intro k valid lim
  rw [sz] at valid ⊢
  have e : k 0 = 1152 := valid.1
  have r : k 1 ≤ 1 := (lim 1 (by decide)).trans_eq v
  have t : k 2 ≤ 362 := (lim 2 (by decide)).trans_eq w
  have eq : k = ![1152,k 1,k 2] := by
    funext i
    fin_cases i
    · exact e
    · rfl
    · rfl
  have b := ColoringGap.gap _ lb _ (k 2) r
  have d := ColoringGap.scale _ (inv_pos.mpr hz.1) _ _ r t
  rw [inv_inv] at d
  rw [eq]
  exact pos_of_mul_pos_right (b.trans_eq d.symm) (pow_pos (inv_pos.mpr hz.1) 3).le
