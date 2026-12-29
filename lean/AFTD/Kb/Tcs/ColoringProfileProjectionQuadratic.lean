import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionTriple
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_quadratic

Topic: information   Node: e099e98a8a89

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Restrict away the retained query and use monotonicity of the ratio difference from the iterated difference theorem. Insert each new ordinary letter with its original normalized covariance. An induction keeps a quadratic lower bound on each retained ratio, and a freely chosen linearization parameter combines the individual squares.

Let F be a finite set of rows on Fin n. At activity 0<z<1 suppose W satisfies ColoringProjection.Rec F z W and is positive on every subset. For disjoint base G and set D and any set O, let C be ColoringProjection.cross F W z G D O. Write Y(A) for ColoringProjection.charge F W z A O. If U>0 and |O|z+Y(G)≤U, then C+(zC+C²/U)/(2(1−z))≤Y(G∪D)−Y(G).
-/

namespace ColoringGain
open Finset ColoringProjection ColoringScan ColoringDiff
noncomputable section

def poly (z t : ℝ) := 2*(1-z)+(2-z)*t+t^2

lemma advance {z p a T : ℝ} (zp : 0 < z) (small : z ≤ p) (pl : p < 1)
    (an : 0 ≤ a) (ap : a ≤ p) (tn : 0 ≤ T) :
    (1-p)*poly z (T+a) ≤ (1-p+a)*poly z T := by
  have lhs : 0 ≤ 2*(1-z)*p-(1-p)*(z+a) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add small ap) (sub_nonneg.mpr pl.le)
    linarith only [h,mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ p by linarith only [zp,small])]
  have c : 0 ≤ (2*p-z)*T :=
    mul_nonneg (by linarith only [zp,small]) tn
  unfold poly
  linarith only [mul_nonneg an (add_nonneg (add_nonneg lhs c) (sq_nonneg T))]

variable {n : ℕ} {F : Finset (Finset (Fin n))} {G D O : Finset (Fin n)}
  {W : Finset (Fin n) → ℝ} {z : ℝ}

def gap (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (G : Finset (Fin n)) (y x : Fin n) :=
  if x ∈ N F y then ratio F W G x else ratio F W G x - ratio F W (G \ N F y) x

lemma factor (pos : ∀ S, 0 < W S) (G : Finset (Fin n)) (x y : Fin n) :
    covar F W G x y = ratio F W G y * gap F W G y x := by
  have e : covar F W G x y = covar F W G y x := by
    rw [covTwo,covTwo,two_symm F W G x y,mul_comm]
  rw [e]
  by_cases h : x ∈ N F y
  · rw [covar,if_pos h,sub_zero,gap,if_pos h]
  rw [covFactor pos G h,gap,if_neg h]

lemma gapTotal (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S) (x y : Fin n) :
    total (fun S => gap F W S y x) := by
  have h := total_ratio zp r pos ∅ x
  simp only [sdiff_empty] at h
  by_cases a : x ∈ N F y
  · simp only [gap,if_pos a]
    exact h
  simp only [gap,if_neg a]
  exact (h.restrict (N F y)).2

lemma gapUpper (pos : ∀ S, 0 < W S) (G : Finset (Fin n)) (x y : Fin n) :
    gap F W G y x ≤ ratio F W G x := by
  unfold gap
  split
  · exact le_rfl
  exact sub_le_self _ (covRatioPos F pos _ _).le

lemma rise {A : Finset (Fin n)} {f : Fin n} (zp : 0 < z) (r : Rec F z W)
    (pos : ∀ S, 0 < W S) (sub : G ⊆ A) (fa : f ∉ A) (y : Fin n) :
    (1-z*ratio F W G f+z*gap F W G y f)*ratio F W A y ≤
      (1-z*ratio F W G f)*ratio F W (insert f A) y := by
  have e := covIncrease r pos fa y
  rw [factor pos] at e
  have c := (covMonotone zp r pos A G sub).1 f
  have d := (covMonotone zp r pos (insert f A) A (subset_insert _ _)).1 y
  have low := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((gapTotal zp r pos f y).mono sub) (covRatioPos F pos A y).le) zp.le
  have up := mul_nonneg (mul_nonneg zp.le (sub_nonneg.mpr c)) (sub_nonneg.mpr d)
  linarith only [low,e,up]

set_option maxHeartbeats 900000 in
lemma growth (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (pos : ∀ S, 0 < W S) (gd : Disjoint G D) (y : Fin n) :
    ratio F W G y * poly z (z * ∑ x ∈ D, gap F W G y x) ≤
      (2*(1-z))*ratio F W (G ∪ D) y := by
  induction D using Finset.induction_on with
  | empty => simp [poly,mul_comm]
  | @insert f D fd ih =>
    obtain ⟨fg,gd'⟩ := disjoint_insert_right.mp gd
    have fresh : f ∉ G ∪ D := by simp [fg,fd]
    let p := z*ratio F W G f
    let a := z*gap F W G y f
    let T := z*∑ x ∈ D, gap F W G y x
    have pd : 0 < 1-p := covDenPos r pos fg
    have small : z ≤ p := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ratio_ge zp r pos G f) zp.le
    have an : 0 ≤ a := mul_nonneg zp.le ((gapTotal zp r pos f y).val G)
    have ap : a ≤ p := mul_le_mul_of_nonneg_left (gapUpper pos G f y) zp.le
    have tn : 0 ≤ T := mul_nonneg zp.le
      (sum_nonneg fun x _ => (gapTotal zp r pos x y).val G)
    have cmp := advance zp small (sub_pos.mp pd) an ap tn
    have hi := rise zp r pos (show G ⊆ G ∪ D from subset_union_left) fresh y
    change (1-p+a)*ratio F W (G ∪ D) y ≤ (1-p)*ratio F W (insert f (G ∪ D)) y at hi
    rw [sum_insert fd,union_insert,mul_add,add_comm (z*gap F W G y f)]
    apply (mul_le_mul_iff_right₀ pd).mp
    have h₁ := mul_le_mul_of_nonneg_left cmp (covRatioPos F pos G y).le
    have h₂ := mul_le_mul_of_nonneg_left (ih gd') (add_nonneg pd.le an)
    have h₃ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*(1-z) by linarith only [zl])
    unfold T a at h₁
    unfold a at h₂
    linarith only [h₁,h₂,h₃]

lemma gain_one (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (pos : ∀ S, 0 < W S) (gd : Disjoint G D) (y : Fin n) (v : ℝ) :
    (2-z+2*v)*(z * ∑ x ∈ D, covar F W G x y) - v^2 * ratio F W G y ≤
      2*(1-z)*(ratio F W (G ∪ D) y-ratio F W G y) := by
  have b := growth zp zl r pos gd y
  simp only [factor pos,← mul_sum]
  unfold poly at b
  linarith only [b,mul_nonneg (covRatioPos F pos G y).le
    (sq_nonneg ((z * ∑ x ∈ D, gap F W G y x) - v))]

lemma gain (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (pos : ∀ S, 0 < W S) (gd : Disjoint G D) (O : Finset (Fin n)) (v : ℝ) :
    (2-z+2*v)*cross F W z G D O - v^2 * ((O.card:ℝ)*z + charge F W z G O) ≤
      2*(1-z)*(charge F W z (G ∪ D) O-charge F W z G O) := by
  have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := O)
    (fun y _ => gain_one zp zl r pos gd y v)) zp.le
  simp only [sum_sub_distrib,← mul_sum] at h
  simp only [ColoringProjection.charge,cross,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  linarith only [h]

end
end ColoringGain

open Finset ColoringProjection in
theorem coloring_profile_projection_quadratic {n : ℕ} {F : Finset (Finset (Fin n))}
    {G D O : Finset (Fin n)} {W : Finset (Fin n) → ℝ} {z U : ℝ}
    (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (gd : Disjoint G D) (up : 0 < U)
    (bd : (O.card:ℝ)*z + charge F W z G O ≤ U) :
    let C := cross F W z G D O
    C+(z*C+C^2/U)/(2*(1-z)) ≤ charge F W z (G ∪ D) O-charge F W z G O := by
  intro C
  have h := ColoringGain.gain zp zl r pos gd O (C/U)
  have cap := mul_le_mul_of_nonneg_left bd (sq_nonneg (C/U))
  have a : (C/U)^2 * U = C^2/U := by field_simp
  have b : (C/U)*C = C^2/U := by field_simp
  rw [a] at cap
  rw [← le_sub_iff_add_le',div_le_iff₀ (show 0 < 2*(1-z) by linarith only [zl])]
  unfold C at *
  linarith only [h,cap,b]
