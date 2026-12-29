import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences

/-!
# coloring_profile_projection_triple

Topic: information   Node: 5915a3b33fa6

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Use the nonnegative higher differences of the two-letter covariance to sum its one-letter increments. An exact deletion identity bounds each increment below by the third cumulant times z/(1−z). Demote Z and Y in succession.

For a row family F with 0<z<1, suppose W satisfies the signed recurrence Rec and is positive on every set. Suppose G,Z are disjoint and Y is disjoint from G∪Z. For any X, the increase of charge on X on adding Z then Y to the ordinary set G, times (1−z)², is at least (1−z) times the sum of cross terms on Y,X and Z,X at G plus the third cumulant summed over X,Y,Z at G and scaled by z³. Joint ratios are zero for conflicting letters and otherwise are the ratio after deleting the union of their neighborhoods.
-/

namespace ColoringDiff
open ColoringProjection ColoringScan Finset
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : SetFn n} {z : ℝ}
  {G A B : Finset (Fin n)}

lemma total.val {f : SetFn n} (hf : total f) (G) : 0 ≤ f G := hf 0 G
lemma total.mono {f : SetFn n} (hf : total f) {G A : Finset (Fin n)}
    (sub : G ⊆ A) : f G ≤ f A := by
  have a := (hf.restrict (A \ G)).2.val A
  rwa [show A \ (A \ G) = G by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨sub h, fun t => t.2 h⟩⟩,sub_nonneg] at a

lemma total.lower {f : SetFn n} (hf : total f) (gd : Disjoint G A) :
    ∑ x ∈ A, (f (insert x G) - f G) ≤ f (G ∪ A) - f G := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    obtain ⟨xg,ga⟩ := disjoint_insert_right.mp gd
    have cmp := (hf.drop x).mono
      (show insert x G ⊆ insert x (G ∪ A) from insert_subset_insert x subset_union_left)
    have no : x ∉ G ∪ A := by simp [xg,hx]
    simp only [diff,erase_insert xg,erase_insert no] at cmp
    rw [sum_insert hx,union_insert]
    linarith only [cmp,ih ga]

def two (F : Finset (Finset (Fin n))) (W : SetFn n) (G : Finset (Fin n)) (x y : Fin n) :=
  if y ∈ N F x then 0 else W ((G \ N F x) \ N F y) / W G

def three (F : Finset (Finset (Fin n))) (W : SetFn n) (G : Finset (Fin n)) (x y w : Fin n) :=
  if y ∈ N F x ∨ w ∈ N F x ∨ w ∈ N F y then 0
  else W (((G \ N F x) \ N F y) \ N F w) / W G

def third (F : Finset (Finset (Fin n))) (W : SetFn n) (G : Finset (Fin n)) (x y w : Fin n) :=
  three F W G x y w - ratio F W G x * two F W G y w -
    ratio F W G y * two F W G x w - ratio F W G w * two F W G x y +
    2 * ratio F W G x * ratio F W G y * ratio F W G w

lemma two_symm (F : Finset (Finset (Fin n))) (W : SetFn n) (G : Finset (Fin n)) (x y : Fin n) :
    two F W G x y = two F W G y x := by
  have eq : y ∈ N F x ↔ x ∈ N F y := ⟨covNeighbor,covNeighbor⟩
  simp only [two,eq,show (G \ N F x) \ N F y = (G \ N F y) \ N F x by
    ext i; simp only [mem_sdiff]; tauto]

lemma split_two (r : Rec F z W) (pos : ∀ S, 0 < W S) {w : Fin n} (hw : w ∉ G)
    (x y : Fin n) :
    (1-z*ratio F W G w) * two F W (insert w G) x y =
      two F W G x y - z * three F W G x y w := by
  by_cases h : y ∈ N F x
  · simp [two,three,h]
  rw [covDen r pos hw,two,two,if_neg h,if_neg h,covCancel (pos G) (pos (insert w G))]
  by_cases hx : w ∈ N F x
  · rw [covDrop G hx]
    simp [three,hx]
  rw [covKeep G hx]
  by_cases hy : w ∈ N F y
  · rw [covDrop _ hy]
    simp [three,hy]
  rw [covKeep _ hy,r.2 _ _ (fun ha => hw (mem_sdiff.mp (mem_sdiff.mp ha).1).1)]
  simp only [three,h,hx,hy,or_self,if_false,sub_div,mul_div_assoc]


lemma covTwo (F : Finset (Finset (Fin n))) (W : SetFn n) (G : Finset (Fin n)) (x y : Fin n) :
    covar F W G x y = ratio F W G x * ratio F W G y - two F W G x y := rfl

set_option maxHeartbeats 700000 in
lemma third_lower (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    {w : Fin n} (hw : w ∉ G) (x y : Fin n) :
    z * third F W G x y w ≤
    (1-z)*(covar F W (insert w G) x y - covar F W G x y) := by
  have mon := covMonotone zp r pos (insert w G) G (subset_insert _ _)
  have den := covDenPos r pos hw
  have cmp : 1-z*ratio F W G w ≤ 1-z := by
    linarith only [mul_le_mul_of_nonneg_left (ratio_ge zp r pos G w) zp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr (mon.2 x y)))
  have a := covIncrease r pos hw x
  have b := covIncrease r pos hw y
  rw [covTwo,two_symm _ _ _ w x] at a
  rw [covTwo,two_symm _ _ _ w y] at b
  have gap := mul_nonneg (mul_nonneg den.le (sub_nonneg.mpr (mon.1 x))) (sub_nonneg.mpr (mon.1 y))
  rw [third,covTwo,covTwo]
  linarith only [gap,congrArg (fun t => t * ratio F W G y) a,
    congrArg (fun t => t * ratio F W G x) b,split_two r pos hw x y]

lemma cov_batch (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (ga : Disjoint G A) (x y : Fin n) :
    z * ∑ w ∈ A, third F W G x y w ≤
      (1-z)*(covar F W (G ∪ A) x y - covar F W G x y) := by
  have hc := cov_of_ratio pos ∅ (total_ratio zp r pos ∅) x y
  simp only [sdiff_empty] at hc
  have h := mul_le_mul_of_nonneg_left (hc.lower ga) (sub_nonneg.mpr zl.le)
  refine le_trans ?_ h
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun w hw => third_lower zp r pos (disjoint_right.mp ga hw) x y

def triple (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ) (G X Y Z : Finset (Fin n)) :=
  z * ∑ x ∈ X, z * ∑ y ∈ Y, z * ∑ w ∈ Z, third F W G x y w

lemma batch (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (ga : Disjoint G A) (X Y : Finset (Fin n)) :
    triple F W z G X Y A ≤ (1-z)*(cross F W z (G ∪ A) X Y - cross F W z G X Y) := by
  rw [cross_reverse _ _ _ _ X Y,cross_reverse _ _ _ _ X Y]
  unfold triple cross
  rw [← mul_sub,mul_left_comm,← sum_sub_distrib,mul_sum _ _ (1-z)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) zp.le
  rw [← mul_sub,mul_left_comm,← sum_sub_distrib,mul_sum _ _ (1-z)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) zp.le
  have eq (V : Finset (Fin n)) : covar F W V y x = covar F W V x y := by
    rw [covTwo,covTwo,two_symm _ _ _ y x,mul_comm]
  rw [eq,eq]
  exact cov_batch zp zl r pos ga x y

end
end ColoringDiff

open Finset ColoringProjection ColoringDiff in
theorem coloring_profile_projection_triple {n : ℕ} {F : Finset (Finset (Fin n))}
    {z : ℝ} {W : Finset (Fin n) → ℝ} {G X Y Z : Finset (Fin n)}
    (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (gz : Disjoint G Z) (gy : Disjoint (G ∪ Z) Y) :
    (1-z)*(cross F W z G Y X + cross F W z G Z X) + triple F W z G X Y Z ≤
      (1-z)^2 * (charge F W z (G ∪ Z ∪ Y) X - charge F W z G X) := by
  have a := mul_le_mul_of_nonneg_left (demote (O := X) zp r pos gz) (sub_nonneg.mpr zl.le)
  have b := mul_le_mul_of_nonneg_left (demote (O := X) zp r pos gy) (sub_nonneg.mpr zl.le)
  have c := batch zp zl r pos gz X Y
  rw [cross_reverse _ _ _ _ X Y,cross_reverse _ _ _ _ X Y] at c
  linarith only [a,b,c]
