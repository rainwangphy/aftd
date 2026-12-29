import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionTriple
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_cuts

Topic: information   Node: 7bcb955620bd

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. At a putative earlier zero qz, propagate the old budget with the factor q². Keep the charges of the seven classes, the three singleton covariances, the total of the opposite covariances, and the third cumulant. Project both ways across each row cut, then divide each correction by q. The resulting twelve numbers give a strictly negative residual at the original activity, since otherwise enlarging the three positive factors and shrinking every penalty gives strict positivity at qz. Experiments 89961 and 89986 explain the need for the reverse constraints.

Let F be a finite family of rows on Fin n with Budget z F E for 0<z≤1/2. Add any three rows R,S,T and let r be a covered-graph independence radius. With lengths equal to cardinals times z, let pᵢ be the length in just row i among these three, bᵢ in the other two only and h in all three. Suppose pᵢ+E<1 for each i and r<z. Then there are nonnegative xᵢ,yᵢ,Cᵢ,e,U,K for i=1,2,3 with xᵢ,yᵢ,e vanishing when pᵢ,bᵢ,h respectively vanish. Put Pᵢ=pᵢ+xᵢ, Dᵢ=1−Pᵢ and ε=1−z. For cyclic i,j,k we have Cᵢ≤PⱼPₖ, K≤PⱼCⱼ+PₖCₖ, U≤Σ(bᵢ+yᵢ)Pᵢ, e+Σ(xᵢ+yᵢ)≤E, Cⱼ+Cₖ+U+K≤ε(E−e−xᵢ−yⱼ−yₖ), Cⱼ+Cₖ+U≤ε(E−e−yᵢ−xⱼ−xₖ). Also if 3z≤1 then ε(Cⱼ+Cₖ+U)+K≤ε²(E−e−xᵢ−yⱼ−yₖ). Finally ∏Dᵢ is strictly less than Σ Dᵢ(bᵢ+yᵢ+Cᵢ)+h+e+U+K.
-/

namespace ColoringDiff
open ColoringScan ColoringProjection Finset
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : SetFn n} {z : ℝ}
  {G X Y Z : Finset (Fin n)}

lemma adj (F : Finset (Finset (Fin n))) (x y : Fin n) :
    y ∈ N F x ↔ x ∈ N F y := ⟨covNeighbor,covNeighbor⟩

lemma third_swap (F : Finset (Finset (Fin n))) (W : SetFn n)
    (G : Finset (Fin n)) (x y w : Fin n) :
    third F W G x y w = third F W G y x w := by
  have a : three F W G x y w = three F W G y x w := by
    have h : (G \ N F x) \ N F y = (G \ N F y) \ N F x := by
      ext i; simp only [mem_sdiff]; tauto
    simp only [three,h,adj F x y,or_comm,or_left_comm]
  rw [third,third,a,two_symm _ _ _ x y]
  ring

lemma third_swap_last (F : Finset (Finset (Fin n))) (W : SetFn n)
    (G : Finset (Fin n)) (x y w : Fin n) :
    third F W G x y w = third F W G x w y := by
  have a : three F W G x y w = three F W G x w y := by
    have h : ((G \ N F x) \ N F y) \ N F w = ((G \ N F x) \ N F w) \ N F y := by
      ext i; simp only [mem_sdiff]; tauto
    simp only [three,h,adj F y w,or_left_comm]
  rw [third,third,a,two_symm _ _ _ y w]
  ring

lemma triple_swap (F : Finset (Finset (Fin n))) (W : SetFn n)
    (z : ℝ) (G X Y Z : Finset (Fin n)) :
    triple F W z G X Y Z = triple F W z G Y X Z := by
  unfold triple
  simp only [← mul_sum]
  rw [sum_comm]
  refine congrArg (fun a : ℝ => z*(z*(z*a))) (sum_congr rfl fun y _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun w _ => third_swap _ _ _ x y w)

lemma triple_swap_last (F : Finset (Finset (Fin n))) (W : SetFn n)
    (z : ℝ) (G X Y Z : Finset (Fin n)) :
    triple F W z G X Y Z = triple F W z G X Z Y := by
  unfold triple
  refine congrArg (fun a : ℝ => z*a) (sum_congr rfl fun x _ => ?_)
  rw [← mul_sum,← mul_sum,sum_comm]
  exact congrArg (fun a : ℝ => z*(z*a)) (sum_congr rfl fun w _ =>
    sum_congr rfl fun y _ => third_swap_last _ _ _ x y w)


lemma third_pos (zp : 0 < z) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    (G : Finset (Fin n)) (x y w : Fin n) : 0 ≤ third F W G x y w := by
  have hit (a b : Fin n) (h : a ∈ N F x) : 0 ≤ third F W G x a b := by
    have e : third F W G x a b = ratio F W G x * covar F W G a b +
        ratio F W G a * covar F W G x b := by
      rw [third,covTwo,covTwo,show three F W G x a b = 0 by simp [three,h],
        show two F W G x a = 0 by simp [two,h]]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg (covRatioPos F pos G x).le (covar_nonneg zp r pos _ _ _))
      (mul_nonneg (covRatioPos F pos G a).le (covar_nonneg zp r pos _ _ _))
  by_cases hy : y ∈ N F x
  · exact hit y w hy
  by_cases hw : w ∈ N F x
  · rw [third_swap_last]
    exact hit w y hw
  have small := covMonotone zp r pos G (G \ N F x) sdiff_subset
  have pair_id (a : Fin n) (h : a ∉ N F x) :
      ratio F W G x * ratio F W (G \ N F x) a = two F W G x a := by
    rw [two,if_neg h,ratio,ratio,covCancel (pos _) (pos _)]
  have tri_id : ratio F W G x * two F W (G \ N F x) y w = three F W G x y w := by
    by_cases h : w ∈ N F y
    · simp [two,three,h]
    simp only [two,three,h,hy,hw,or_self,if_false,ratio,covCancel (pos _) (pos _)]
  have e : third F W G x y w = ratio F W G x *
      (covar F W G y w - covar F W (G \ N F x) y w +
        (ratio F W G y - ratio F W (G \ N F x) y) *
        (ratio F W G w - ratio F W (G \ N F x) w)) := by
    rw [third,covTwo,covTwo,← tri_id,← pair_id y hy,← pair_id w hw]
    ring
  rw [e]
  exact mul_nonneg (covRatioPos F pos _ _).le
    (add_nonneg (sub_nonneg.mpr (small.2 y w))
      (mul_nonneg (sub_nonneg.mpr (small.1 y)) (sub_nonneg.mpr (small.1 w))))

lemma triple_pos (zp : 0 < z) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    (G X Y Z : Finset (Fin n)) : 0 ≤ triple F W z G X Y Z :=
  mul_nonneg zp.le (sum_nonneg fun x _ => mul_nonneg zp.le
    (sum_nonneg fun y _ => mul_nonneg zp.le (sum_nonneg fun w _ => third_pos zp r pos G x y w)))

end
end ColoringDiff

namespace ColoringDiff
open ColoringProjection Finset
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : SetFn n} {z E q : ℝ}

lemma quad (zp : 0 < z) (bd : Budget z F E) (qp : 0 < q) (qb : q ≤ 1) :
    0 ≤ E ∧ Budget (q*z) F (q^2*E) := by
  induction bd with
  | empty => rw [mul_zero]; exact ⟨le_rfl,Budget.empty⟩
  | @add F R E L bd al ih =>
    obtain ⟨ss,sl,ls,grid⟩ := al
    have b := grid 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at b
    have ln : 0 ≤ L := by
      by_contra! neg
      exact (not_lt.mpr (ih.1.trans b)) (mul_neg_of_pos_of_neg (sub_pos.mpr ss) neg)
    have sz := mul_le_mul_of_nonneg_right qb (show 0 ≤ (R.card:ℝ)*z by positivity)
    have q2 : q^2 ≤ q := by nlinarith
    have step := mul_le_mul_of_nonneg_right q2 ln
    refine ⟨ln,Budget.add ih.2 ⟨?_,?_,?_,?_⟩⟩
    · linarith only [sz,ss]
    · linarith only [sz,sl,mul_le_mul_of_nonneg_right qb ln,step]
    · linarith only [mul_le_mul_of_nonneg_left ls qp.le,step]
    intro j hj
    have lo : 0 ≤ (R.card:ℝ)*z - (j:ℝ)*z :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) zp.le)
    linarith only [mul_le_mul_of_nonneg_left (grid j hj) (sq_nonneg q),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr qb) lo) (mul_nonneg (sq_nonneg q) ln)]

lemma projectRaw {a T K : ℝ} (qp : 0 < q) (qb : q < 1) (zp : 0 < z)
    (zl : 2*z ≤ 1) (en : 0 ≤ E) (an : 0 ≤ a) (kn : 0 ≤ K)
    (cut : (1-q*z)*T + K ≤ (1-q*z)^2*(q^2*E-a)) :
    T+K ≤ (1-z)*(q*E-a) := by
  have less : 0 < 1-q*z := by nlinarith [mul_le_mul_of_nonneg_right qb.le zp.le]
  have sub : T+K ≤ (1-q*z)*(q^2*E-a) := by
    apply (mul_le_mul_iff_right₀ less).mp
    linarith only [cut,mul_nonneg (mul_nonneg qp.le zp.le) kn]
  have j : 0 ≤ 1-z-q*z := by linarith only [zl,mul_le_mul_of_nonneg_right qb.le zp.le]
  linarith only [sub,mul_nonneg (mul_nonneg (sub_nonneg.mpr qb.le) qp.le) (mul_nonneg j en),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr qb.le) zp.le) an]

end
end ColoringDiff
namespace ColoringDiff
open ColoringProjection Finset
noncomputable section
variable {z E : ℝ}

lemma scaling {d e f a b c x y w t q : ℝ} (dp : 0 < d) (ep : 0 < e) (fp : 0 < f)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (wn : 0 ≤ w) (tn : 0 ≤ t) (ql : q < 1)
    (ub : d*x + e*y + f*w + t ≤ q*(d*e*f)) :
    0 < (d+a)*(e+b)*(f+c) - (d+a)*x - (e+b)*y - (f+c)*w - t := by
  have lt := ub.trans_lt (mul_lt_of_lt_one_left (show 0 < d*e*f by positivity) ql)
  have hx : x < e*f := by
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith only [lt,tn,mul_nonneg ep.le yn,mul_nonneg fp.le wn]
  have hy : y < d*f := by
    apply lt_of_mul_lt_mul_left _ ep.le
    linarith only [lt,tn,mul_nonneg dp.le xn,mul_nonneg fp.le wn]
  have hw : w < d*e := by
    apply lt_of_mul_lt_mul_left _ fp.le
    linarith only [lt,tn,mul_nonneg dp.le xn,mul_nonneg ep.le yn]
  linarith only [lt,mul_le_mul_of_nonneg_left hx.le an,mul_le_mul_of_nonneg_left hy.le bn,
    mul_le_mul_of_nonneg_left hw.le cn,show 0 ≤ (a*b*f+a*e*c+d*b*c+a*b*c) by positivity]


lemma projectExact {q a T K : ℝ} (qp : 0 < q) (qb : q < 1) (zp : 0 < z)
    (zl : 3*z ≤ 1) (en : 0 ≤ E) (an : 0 ≤ a) (cn : 0 ≤ T)
    (cut : (1-q*z)*T + K ≤ (1-q*z)^2*(q^2*E-a)) :
    (1-z)*T+K ≤ (1-z)^2*(q*E-a) := by
  have p : 0 ≤ 1-z := by linarith
  have d := mul_nonneg (sub_nonneg.mpr qb.le) zp.le
  have f : 0 ≤ 1-2*z-2*q*z+z^2*(1+q+q^2) := by
    have u : 0 ≤ 2-z*(2+q) := by linarith only [zl,d,zp]
    linarith only [mul_nonneg d u,mul_nonneg p (sub_nonneg.mpr zl)]
  have h : 0 ≤ 2-z-q*z := by linarith only [zl,d,zp]
  linarith only [cut,mul_nonneg d cn,
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr qb.le) qp.le) en) f,
    mul_nonneg (mul_nonneg d h) an]
end
end ColoringDiff

namespace ColoringDiff
open ColoringScan ColoringProjection Finset
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : SetFn n} {z E q : ℝ}
  {G X Y Z A B C H : Finset (Fin n)}

lemma cross_nn (zp : 0 < z) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    (G X Y : Finset (Fin n)) : 0 ≤ cross F W z G X Y :=
  mul_nonneg zp.le (sum_nonneg fun y _ => mul_nonneg zp.le
    (sum_nonneg fun x _ => covar_nonneg zp r pos G x y))

lemma charge_le (zp : 0 < z) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    {D : Finset (Fin n)} (sub : G ⊆ D) :
    charge F W z G X ≤ charge F W z D X := by
  have a := charge_mono (G := G) (D := D) (O := X) zp r pos
  rw [union_eq_right.mpr sub] at a
  exact a

lemma lift_cross (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    {D : Finset (Fin n)} (sub : G ∪ Y ⊆ D) (d : Disjoint G Y) :
    cross F W z G Y X ≤ (1-z) * (charge F W z D X - charge F W z G X) := by
  exact (demote zp r pos d).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (charge_le zp r pos sub) le_rfl) (sub_nonneg.mpr zl.le))

lemma lift_three (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    (gz : Disjoint G Z) (gy : Disjoint (G ∪ Z) Y) (ga : Disjoint (G ∪ Z ∪ Y) A) :
    (1-z)*(cross F W z G Y X + cross F W z G Z X + cross F W z G A X)
      + triple F W z G X Y Z ≤ (1-z)^2 *
        (charge F W z (G ∪ Z ∪ Y ∪ A) X - charge F W z G X) := by
  have b : cross F W z G A X ≤ cross F W z (G ∪ Z ∪ Y) A X :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ => (covMonotone zp r pos _ G
        (subset_union_left.trans subset_union_left)).2 y x) zp.le) zp.le
  have l := b.trans (demote zp r pos ga)
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr zl.le),
    coloring_profile_projection_triple (X := X) zp zl r pos gz gy]


lemma old_bound (zp : 0 < z) (r : Rec F z W) (safe : Safe F z E)
    (dx : Disjoint G X) : charge F W z G X ≤ E := by
  have sub : X ⊆ univ \ G := fun x hx => mem_sdiff.mpr ⟨mem_univ x,disjoint_right.mp dx hx⟩
  refine le_trans ?_ (safe W r G).2
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub fun y _ _ =>
    sub_nonneg.mpr (ratio_ge zp r (fun U => (safe W r U).1) G y)) zp.le

set_option maxHeartbeats 1500000 in
lemma cut (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (safe : Safe F z E)
    (gz : Disjoint G Z) (gy : Disjoint (G ∪ Z) Y) (ga : Disjoint (G ∪ Z ∪ Y) A)
    (dx : Disjoint (G ∪ Z ∪ Y ∪ A) (H ∪ X ∪ B ∪ C))
    (hx : Disjoint H X) (xb : Disjoint (H ∪ X) B) (bc : Disjoint (H ∪ X ∪ B) C) :
    (1-z)*(cross F W z G Y X + cross F W z G Z X + cross F W z G A X +
      cross F W z G Y B + cross F W z G Z C) + triple F W z G X Y Z ≤
      (1-z)^2*(E - charge F W z G H - charge F W z G X - charge F W z G B -
        charge F W z G C) := by
  have pos := fun U => (safe W r U).1
  let D := G ∪ Z ∪ Y ∪ A
  have sy : G ∪ Y ⊆ D := by
    unfold D
    intro i
    simp only [mem_union]
    tauto
  have sz : G ∪ Z ⊆ D := subset_union_left.trans subset_union_left
  have ub := old_bound zp r safe dx
  rw [split_charge bc,split_charge xb,split_charge hx] at ub
  have h : charge F W z G H ≤ charge F W z D H :=
    charge_le zp r pos (subset_union_left.trans sy)
  have b := lift_cross (X := B) zp zl r pos sy (disjoint_union_left.mp gy).1
  have c := lift_cross (X := C) zp zl r pos sz gz
  have x := lift_three (X := X) zp zl r pos gz gy ga
  unfold D at b c h
  linarith only [x,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr zl.le),
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr zl.le),
    mul_le_mul_of_nonneg_left h (sq_nonneg (1-z)),mul_le_mul_of_nonneg_left ub (sq_nonneg (1-z))]

lemma all_charge (zp : 0 < z) (r : Rec F z W) (safe : Safe F z E)
    (d : Disjoint G (H ∪ X ∪ B ∪ C ∪ A ∪ Y ∪ Z))
    (hx : Disjoint H X) (xb : Disjoint (H ∪ X) B) (bc : Disjoint (H ∪ X ∪ B) C)
    (ca : Disjoint (H ∪ X ∪ B ∪ C) A) (ay : Disjoint (H ∪ X ∪ B ∪ C ∪ A) Y)
    (yz : Disjoint (H ∪ X ∪ B ∪ C ∪ A ∪ Y) Z) :
    charge F W z G H + charge F W z G X + charge F W z G B +
      charge F W z G C + charge F W z G A + charge F W z G Y + charge F W z G Z ≤ E := by
  have ub := old_bound zp r safe d
  rwa [split_charge yz,split_charge ay,split_charge ca,split_charge bc,
    split_charge xb,split_charge hx] at ub

lemma cross_union (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ) (G D : Finset (Fin n))
    (d : Disjoint Y Z) :
    cross F W z G D (Y ∪ Z) = cross F W z G D Y + cross F W z G D Z := by
  rw [cross,cross,cross,sum_union d,mul_add]

lemma reverse_cut (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (safe : Safe F z E)
    (gm : Disjoint G (X ∪ B ∪ C))
    (dx : Disjoint (G ∪ (X ∪ B ∪ C)) (H ∪ A ∪ Y ∪ Z))
    (xb : Disjoint X B) (bc : Disjoint (X ∪ B) C)
    (ha : Disjoint H A) (ay : Disjoint (H ∪ A) Y) (yz : Disjoint (H ∪ A ∪ Y) Z) :
    cross F W z G X Y + cross F W z G X Z + cross F W z G A X +
      cross F W z G B Y + cross F W z G C Z ≤ (1-z)*(E - charge F W z G H -
      charge F W z G A - charge F W z G Y - charge F W z G Z) := by
  have pos := fun U => (safe W r U).1
  have nn := cross_nn zp r pos G
  have ub := old_bound zp r safe dx
  have b := (demote (O := H ∪ A ∪ Y ∪ Z) zp r pos gm).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub ub le_rfl) (sub_nonneg.mpr zl.le))
  rw [split_charge yz,split_charge ay,split_charge ha,cross_reverse,
    cross_union _ _ _ _ _ bc,cross_union _ _ _ _ _ xb,
    cross_reverse _ _ _ _ _ X,cross_reverse _ _ _ _ _ B,cross_reverse _ _ _ _ _ C] at b
  simp only [cross_union _ _ _ _ _ yz,cross_union _ _ _ _ _ ay,cross_union _ _ _ _ _ ha] at b
  rw [cross_reverse _ _ _ _ A X]
  linarith only [b,nn X H,nn B H,nn B A,nn B Z,nn C H,nn C A,nn C Y]


def onecut (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ)
    (G X Y Z A B C : Finset (Fin n)) :=
    cross F W z G X Y + cross F W z G X Z +
    cross F W z G A X + cross F W z G B Y + cross F W z G C Z

def piece (F : Finset (Finset (Fin n))) (W : SetFn n) (z : ℝ)
    (G X B C : Finset (Fin n)) :=
    charge F W z G X + charge F W z G B + charge F W z G C

set_option maxHeartbeats 1400000 in
lemma one_raw (zp : 0 < z) (zl : 2*z ≤ 1) (qp : 0 < q) (ql : q < 1)
    (r : Rec F (q*z) W) (safe : Safe F (q*z) (q^2*E)) (en : 0 ≤ E)
    (R S T : Finset (Fin n)) :
    let G := base R S T
    let X := solo R S T
    let Y := solo S R T
    let Z := solo T R S
    let A := pair R S T
    let B := pair S R T
    let C := pair T R S
    let H := core R S T
    onecut F W (q*z) G X Y Z A B C + triple F W (q*z) G X Y Z ≤
      (1-z) * (q*E-charge F W (q*z) G H-piece F W (q*z) G X B C) ∧
    charge F W (q*z) G H + piece F W (q*z) G X B C + piece F W (q*z) G A Y Z ≤ q*E ∧
    onecut F W (q*z) G X Y Z A B C ≤
      (1-z) * (q*E-charge F W (q*z) G H-piece F W (q*z) G A Y Z) ∧
    (3*z ≤ 1 → (1-z)*onecut F W (q*z) G X Y Z A B C + triple F W (q*z) G X Y Z ≤
      (1-z)^2 * (q*E-charge F W (q*z) G H-piece F W (q*z) G X B C)) := by
  intro G X Y Z A B C H
  have pp := mul_pos qp zp
  have ll : q*z < 1 := by nlinarith [mul_le_mul_of_nonneg_right ql.le zp.le]
  have pos := fun U => (safe W r U).1
  have nn := fun U => nonneg_charge pp r pos G U

  have gz : Disjoint G Z := by
    rw [disjoint_left]; intro i
    simp only [G,Z,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have gy : Disjoint (G ∪ Z) Y := by
    rw [disjoint_left]; intro i
    simp only [G,Z,Y,base,solo,mem_sdiff,mem_union,mem_univ]; tauto
  have ga : Disjoint (G ∪ Z ∪ Y) A := by
    rw [disjoint_left]; intro i
    simp only [G,Z,Y,A,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have dx : Disjoint (G ∪ Z ∪ Y ∪ A) (H ∪ X ∪ B ∪ C) := by
    rw [disjoint_left]; intro i
    simp only [G,Z,Y,A,H,X,B,C,base,solo,pair,core,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have hx : Disjoint H X := by
    rw [disjoint_left]; intro i
    simp only [H,X,core,solo,mem_sdiff,mem_union,mem_inter]; tauto
  have xb : Disjoint (H ∪ X) B := by
    rw [disjoint_left]; intro i
    simp only [H,X,B,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have bc : Disjoint (H ∪ X ∪ B) C := by
    rw [disjoint_left]; intro i
    simp only [H,X,B,C,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have dxAll : Disjoint G (H ∪ X ∪ B ∪ C ∪ A ∪ Y ∪ Z) := by
    rw [disjoint_left]; intro i
    simp only [G,H,X,B,C,A,Y,Z,base,core,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have ca : Disjoint (H ∪ X ∪ B ∪ C) A := by
    rw [disjoint_left]; intro i
    simp only [H,X,B,C,A,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have ay : Disjoint (H ∪ X ∪ B ∪ C ∪ A) Y := by
    rw [disjoint_left]; intro i
    simp only [H,X,B,C,A,Y,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have yz : Disjoint (H ∪ X ∪ B ∪ C ∪ A ∪ Y) Z := by
    rw [disjoint_left]; intro i
    simp only [H,X,B,C,A,Y,Z,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto

  have gm : Disjoint G (X ∪ B ∪ C) := by
    rw [disjoint_left]; intro i
    simp only [G,X,B,C,base,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have rx : Disjoint (G ∪ (X ∪ B ∪ C)) (H ∪ A ∪ Y ∪ Z) := by
    rw [disjoint_left]; intro i
    simp only [G,H,X,B,C,A,Y,Z,base,core,solo,pair,mem_sdiff,mem_union,mem_inter,mem_univ]; tauto
  have sx : Disjoint X B := (disjoint_union_left.mp xb).2
  have sc : Disjoint (X ∪ B) C := by
    rw [disjoint_left]; intro i
    simp only [X,B,C,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have ha : Disjoint H A := by
    rw [disjoint_left]; intro i
    simp only [H,A,core,pair,mem_sdiff,mem_inter]; tauto
  have sy : Disjoint (H ∪ A) Y := by
    rw [disjoint_left]; intro i
    simp only [H,A,Y,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have sz : Disjoint (H ∪ A ∪ Y) Z := by
    rw [disjoint_left]; intro i
    simp only [H,A,Y,Z,core,solo,pair,mem_sdiff,mem_union,mem_inter]; tauto
  have u := reverse_cut pp ll r safe gm rx sx sc ha sy sz
  have a := cut pp ll r safe gz gy ga dx hx xb bc
  have b := all_charge pp r safe dxAll hx xb bc ca ay yz
  rw [cross_reverse _ _ _ _ Y X,cross_reverse _ _ _ _ Z X,
    cross_reverse _ _ _ _ Y B,cross_reverse _ _ _ _ Z C] at a
  refine ⟨?_,?_,?_,?_⟩
  · unfold onecut piece
    rw [← sub_add_eq_sub_sub]
    apply projectRaw qp ql zp zl en (add_nonneg (nn H)
      (add_nonneg (add_nonneg (nn X) (nn B)) (nn C))) (triple_pos pp r pos _ _ _ _)
    linarith only [a]
  · unfold piece
    linarith only [b,mul_le_mul_of_nonneg_right (show q^2 ≤ q by nlinarith) en]
  · unfold onecut piece
    rw [← sub_add_eq_sub_sub]
    refine (le_of_eq (add_zero _).symm).trans (projectRaw (K := 0) qp ql zp zl en (add_nonneg (nn H)
      (add_nonneg (add_nonneg (nn A) (nn Y)) (nn Z))) le_rfl ?_)
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ll.le)]
  · intro zs
    unfold onecut piece
    rw [← sub_add_eq_sub_sub]
    have cn := cross_nn pp r pos G
    apply projectExact qp ql zp zs en (add_nonneg (nn H)
      (add_nonneg (add_nonneg (nn X) (nn B)) (nn C)))
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (cn X Y) (cn X Z)) (cn A X)) (cn B Y)) (cn C Z))
    linarith only [a]
lemma three_bound (zp : 0 < z) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    (G : Finset (Fin n)) (x y w : Fin n) :
    three F W G x y w ≤ ratio F W G x * two F W G y w := by
  have nn : 0 ≤ two F W G y w := by
    unfold two
    split
    · exact le_rfl
    · exact (div_pos (pos _) (pos _)).le
  unfold three
  split
  · exact mul_nonneg (covRatioPos F pos G x).le nn
  next h =>
    have eq : ((G \ N F x) \ N F y) \ N F w = ((G \ N F y) \ N F w) \ N F x := by
      ext i; simp only [mem_sdiff]; tauto
    have a := (covMonotone zp r pos G ((G \ N F y) \ N F w)
      (sdiff_subset.trans sdiff_subset)).1 x
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a nn)
    rw [eq,mul_comm,two,if_neg (show w ∉ N F y by tauto),ratio,covCancel (pos _) (pos _)]

lemma triple_cap (zp : 0 < z) (r : Rec F z W) (pos : ∀ D, 0 < W D)
    (G X Y Z : Finset (Fin n)) :
    triple F W z G X Y Z ≤
      mass F W z G Y * cross F W z G X Z + mass F W z G Z * cross F W z G X Y := by
  have a : joint F W z G X Y Z ≤ mass F W z G X * both F W z G Y Z := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun w _ =>
        three_bound zp r pos G x y w) zp.le) zp.le) zp.le) (le_of_eq ?_)
    simp only [mass,both,← mul_sum,← sum_mul]
    ring
  rw [cost_third,cost_both,cost_both,cost_both]
  rw [cost_both] at a
  linarith only [a]

lemma scaled_cap (zp : 0 < z) (qp : 0 < q) (ql : q < 1) (r : Rec F (q*z) W)
    (pos : ∀ D, 0 < W D) (G X Y Z : Finset (Fin n)) :
    triple F W (q*z) G X Y Z / q ≤
      ((Y.card:ℝ)*z+charge F W (q*z) G Y/q)*(cross F W (q*z) G X Z/q) +
      ((Z.card:ℝ)*z+charge F W (q*z) G Z/q)*(cross F W (q*z) G X Y/q) := by
  have a := triple_cap (mul_pos qp zp) r pos G X Y Z
  rw [cost_mass,cost_mass] at a
  have cc := triple_pos (mul_pos qp zp) r pos G X Y Z
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_right ql.le cc]

lemma pair_cap (zp : 0 < z) (qp : 0 < q) (ql : q < 1) (r : Rec F (q*z) W)
    (pos : ∀ D, 0 < W D) (G X Y : Finset (Fin n)) :
    cross F W (q*z) G X Y / q ≤
      ((X.card:ℝ)*z + charge F W (q*z) G X/q) * ((Y.card:ℝ)*z + charge F W (q*z) G Y/q) := by
  have nn : 0 ≤ both F W (q*z) G X Y := by
    unfold both
    refine mul_nonneg (mul_pos qp zp).le (sum_nonneg fun x _ =>
      mul_nonneg (mul_pos qp zp).le (sum_nonneg fun y _ => ?_))
    unfold two
    split
    · exact le_rfl
    · exact (div_pos (pos _) (pos _)).le
  rw [cost_both,cost_mass,cost_mass] at nn
  have cc := cross_nn (mul_pos qp zp) r pos G X Y
  field_simp
  linarith only [nn,mul_le_mul_of_nonneg_right ql.le cc]

lemma empty_charge (zp : 0 < z) (W : SetFn n) (F : Finset (Finset (Fin n))) (q : ℝ)
    (G X : Finset (Fin n)) (h : (X.card:ℝ)*z = 0) :
    charge F W (q*z) G X / q = 0 := by
  have ex : X = ∅ := card_eq_zero.mp (by exact_mod_cast (mul_eq_zero.mp h).resolve_right zp.ne')
  simp [ex,ColoringProjection.charge]

lemma violation {p₁ p₂ p₃ b₁ b₂ b₃ h x₁ x₂ x₃ a b c U : ℝ}
    (qp : 0 < q) (ql : q < 1)
    (x1 : 0 ≤ x₁) (x2 : 0 ≤ x₂) (x3 : 0 ≤ x₃)
    (a1 : 0 ≤ a) (a2 : 0 ≤ b) (a3 : 0 ≤ c) (n : 0 ≤ U)
    (hn : 0 ≤ h) (b1 : 0 ≤ b₁) (b2 : 0 ≤ b₂) (b3 : 0 ≤ b₃)
    (s1 : 0 ≤ p₁) (s2 : 0 ≤ p₂) (s3 : 0 ≤ p₃)
    (p1 : p₁ + E < 1) (p2 : p₂ + E < 1) (p3 : p₃ + E < 1)
    (xx : x₁+x₂+x₃ ≤ q*E)
    (bad : (1-(q*p₁+x₁))*(1-(q*p₂+x₂))*(1-(q*p₃+x₃)) -
      (1-(q*p₁+x₁))*(q*b₁+a) - (1-(q*p₂+x₂))*(q*b₂+b) -
      (1-(q*p₃+x₃))*(q*b₃+c) - (q*h+U) = 0) :
    (1-p₁-x₁/q)*(1-p₂-x₂/q)*(1-p₃-x₃/q) <
      (1-p₁-x₁/q)*(b₁+a/q) + (1-p₂-x₂/q)*(b₂+b/q) +
      (1-p₃-x₃/q)*(b₃+c/q) + (h+U/q) := by
  by_contra! ub
  have x := div_nonneg x1 qp.le
  have y := div_nonneg x2 qp.le
  have w := div_nonneg x3 qp.le
  have t : x₁/q+x₂/q+x₃/q ≤ E := by
    rw [← add_div,← add_div,div_le_iff₀ qp,mul_comm]
    exact xx
  have dp : 0 < 1-p₁-x₁/q := by linarith only [p1,t,y,w]
  have ep : 0 < 1-p₂-x₂/q := by linarith only [p2,t,x,w]
  have fp : 0 < 1-p₃-x₃/q := by linarith only [p3,t,x,y]
  have an := mul_nonneg (sub_nonneg.mpr ql.le) (add_nonneg (s1) x)
  have bn := mul_nonneg (sub_nonneg.mpr ql.le) (add_nonneg (s2) y)
  have cn := mul_nonneg (sub_nonneg.mpr ql.le) (add_nonneg (s3) w)
  have scale (p a : ℝ) : 1-p-a/q+(1-q)*(p+a/q)=1-(q*p+a) := by field_simp; ring
  have endpt := scaling dp ep fp an bn cn
    (show 0 ≤ q*b₁+a by positivity) (show 0 ≤ q*b₂+b by positivity)
    (show 0 ≤ q*b₃+c by positivity) (show 0 ≤ q*h+U by positivity) ql (by
      have qa (v t : ℝ) : q*v+t=q*(v+t/q) := by rw [mul_add,mul_div_cancel₀ _ qp.ne']
      rw [qa,qa,qa,qa]
      apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ub qp.le)
      ring)
  rw [scale,scale,scale,bad] at endpt
  exact lt_irrefl _ endpt

end
end ColoringDiff

open ColoringProjection ColoringDiff Finset in
set_option maxHeartbeats 3000000 in
theorem coloring_profile_projection_cuts {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (zl : 2*z ≤ 1) (bd : Budget z F E)
    (small : r < z) :
    let p₁ := ((solo R S T).card:ℝ)*z
    let p₂ := ((solo S R T).card:ℝ)*z
    let p₃ := ((solo T R S).card:ℝ)*z
    let b₁ := ((pair R S T).card:ℝ)*z
    let b₂ := ((pair S R T).card:ℝ)*z
    let b₃ := ((pair T R S).card:ℝ)*z
    let h := ((core R S T).card:ℝ)*z
    p₁ + E < 1 → p₂ + E < 1 → p₃ + E < 1 →
    ∃ x₁ x₂ x₃ y₁ y₂ y₃ C₁ C₂ C₃ e U K : ℝ,
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ 0 ≤ y₁ ∧ 0 ≤ y₂ ∧ 0 ≤ y₃ ∧
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ e ∧ 0 ≤ U ∧ 0 ≤ K ∧
      (p₁ = 0 → x₁ = 0) ∧ (p₂ = 0 → x₂ = 0) ∧ (p₃ = 0 → x₃ = 0) ∧
      (b₁ = 0 → y₁ = 0) ∧ (b₂ = 0 → y₂ = 0) ∧ (b₃ = 0 → y₃ = 0) ∧
      (h = 0 → e = 0) ∧
      C₁ ≤ (p₂+x₂)*(p₃+x₃) ∧ C₂ ≤ (p₁+x₁)*(p₃+x₃) ∧ C₃ ≤ (p₁+x₁)*(p₂+x₂) ∧
      U ≤ (b₁+y₁)*(p₁+x₁) + (b₂+y₂)*(p₂+x₂) + (b₃+y₃)*(p₃+x₃) ∧
      e+x₁+x₂+x₃+y₁+y₂+y₃ ≤ E ∧
      C₂+C₃+U+K ≤ (1-z)*(E-e-x₁-y₂-y₃) ∧
      C₁+C₃+U+K ≤ (1-z)*(E-e-x₂-y₁-y₃) ∧
      C₁+C₂+U+K ≤ (1-z)*(E-e-x₃-y₁-y₂) ∧
      C₂+C₃+U ≤ (1-z)*(E-e-y₁-x₂-x₃) ∧
      C₁+C₃+U ≤ (1-z)*(E-e-y₂-x₁-x₃) ∧
      C₁+C₂+U ≤ (1-z)*(E-e-y₃-x₁-x₂) ∧
      (3*z ≤ 1 →
        (1-z)*(C₂+C₃+U)+K ≤ (1-z)^2*(E-e-x₁-y₂-y₃) ∧
        (1-z)*(C₁+C₃+U)+K ≤ (1-z)^2*(E-e-x₂-y₁-y₃) ∧
        (1-z)*(C₁+C₂+U)+K ≤ (1-z)^2*(E-e-x₃-y₁-y₂)) ∧
      K ≤ (p₂+x₂)*C₂ + (p₃+x₃)*C₃ ∧
      K ≤ (p₁+x₁)*C₁ + (p₃+x₃)*C₃ ∧
      K ≤ (p₁+x₁)*C₁ + (p₂+x₂)*C₂ ∧
      (1-p₁-x₁)*(1-p₂-x₂)*(1-p₃-x₃) <
        (1-p₁-x₁)*(b₁+y₁+C₁) + (1-p₂-x₂)*(b₂+y₂+C₂) +
        (1-p₃-x₃)*(b₃+y₃+C₃) + (h+e+U+K) := by
  intro p₁ p₂ p₃ b₁ b₂ b₃ h p1 p2 p3
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have ql : q < 1 := (div_lt_one zp).mpr small
  have eq : q*z = r := div_mul_cancel₀ r zp.ne'
  have pp := mul_pos qp zp
  obtain ⟨en,low⟩ := quad zp bd qp ql.le
  have safe := safe_budget pp (by rw [eq]; exact small.trans (by linarith)) low
  obtain ⟨V,ev,hv⟩ := coloring_profile_indep_recurrence (insert T (insert S (insert R F))) (q*z)
  have zero : V univ = 0 := by rw [ev,eq]; exact hr.2.1
  obtain ⟨W,_,hw⟩ := coloring_profile_indep_recurrence F (q*z)
  have wr : Rec F (q*z) W := hw
  have vr : Rec (insert T (insert S (insert R F))) (q*z) V := hv
  have pos := fun U => (safe W wr U).1
  have val := coloring_profile_projection_expansion R S T wr vr pos
  have pay := one_raw zp zl qp ql wr safe en
  have a := pay R S T
  have b := pay S R T
  have c := pay T R S
  have gb : base S R T = base R S T := by rw [base,base,union_comm S R]
  have gc : base T R S = base R S T := by simp only [base,union_comm,union_left_comm]
  have hb : core S R T = core R S T := by rw [core,core,inter_comm S R]
  have hc : core T R S = core R S T := by simp only [core,inter_comm,inter_left_comm]
  have sx (i j k : Finset (Fin n)) : solo i k j = solo i j k := by rw [solo,solo,union_comm k j]
  have px (i j k : Finset (Fin n)) : pair i k j = pair i j k := by rw [pair,pair,inter_comm k j]
  simp only [onecut,piece] at a
  simp only [gb,hb,sx T R S,px T R S,onecut,piece] at b
  simp only [gc,hc,sx R S T,sx S R T,px R S T,px S R T,onecut,piece] at c
  let G := base R S T
  let X := solo R S T
  let Y := solo S R T
  let Z := solo T R S
  let A := pair R S T
  let B := pair S R T
  let C := pair T R S
  let H := core R S T
  rw [cross_reverse _ _ _ _ Y X,triple_swap _ _ _ _ Y X Z] at b
  rw [cross_reverse _ _ _ _ Z X,cross_reverse _ _ _ _ Z Y,triple_swap _ _ _ _ Z X Y,triple_swap_last _ _ _ _ X Z Y] at c
  have m := nonneg_charge pp wr pos G
  have d := cross_nn pp wr pos G
  have hn : 0 ≤ h := by unfold h; positivity
  have bn1 : 0 ≤ b₁ := by unfold b₁; positivity
  have bn2 : 0 ≤ b₂ := by unfold b₂; positivity
  have bn3 : 0 ≤ b₃ := by unfold b₃; positivity

  have s1 : 0 ≤ p₁ := by unfold p₁; positivity
  have s2 : 0 ≤ p₂ := by unfold p₂; positivity
  have s3 : 0 ≤ p₃ := by unfold p₃; positivity
  have extra := add_nonneg (add_nonneg (d A X) (d B Y)) (d C Z)
  have kn := triple_pos pp wr pos G X Y Z
  have bound := (show charge F W (q*z) G X + charge F W (q*z) G Y + charge F W (q*z) G Z ≤ q*E by
    linarith only [a.2.1,m H,m A,m B,m C])
  have emp := empty_charge zp W F q G
  have cap := pair_cap zp qp ql wr pos G
  have pct {j : ℝ} (hj : 0 ≤ j) := div_nonneg hj qp.le
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,pct (m X),pct (m Y),pct (m Z),pct (m A),pct (m B),
    pct (m C),pct (d Y Z),pct (d X Z),pct (d X Y),pct (m H),pct extra,pct kn,
    emp X,emp Y,emp Z,emp A,emp B,emp C,emp H,cap Y Z,cap X Z,cap X Y,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [add_div,add_div]
    exact add_le_add (add_le_add (cap A X) (cap B Y)) (cap C Z)
  · field_simp
    linarith only [a.2.1]
  · field_simp
    linarith only [a.1]
  · field_simp
    linarith only [b.1]
  · field_simp
    linarith only [c.1]
  · field_simp
    linarith only [a.2.2.1]
  · field_simp
    linarith only [b.2.2.1]
  · field_simp
    linarith only [c.2.2.1]
  · intro zs
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp only [mul_comm z q]
    · linarith only [a.2.2.2 zs]
    · linarith only [b.2.2.2 zs]
    · linarith only [c.2.2.2 zs]
  · exact scaled_cap zp qp ql wr pos G X Y Z
  · have u := scaled_cap zp qp ql wr pos G Y X Z
    rw [triple_swap,cross_reverse _ _ _ _ Y X] at u
    exact u
  · have u := scaled_cap zp qp ql wr pos G Z X Y
    rw [triple_swap,triple_swap_last,cross_reverse _ _ _ _ Z X,cross_reverse _ _ _ _ Z Y] at u
    exact u
  have bad := violation qp ql (m X) (m Y) (m Z) (add_nonneg (m A) (d Y Z))
    (add_nonneg (m B) (d X Z)) (add_nonneg (m C) (d X Y)) (add_nonneg (add_nonneg (m H) extra) kn)
    hn bn1 bn2 bn3 s1 s2 s3 p1 p2 p3 bound (by
      simp only [zero,zero_div,pen,cost_mass] at val
      dsimp only [G,X,Y,Z,A,B,C,H,p₁,p₂,p₃,b₁,b₂,b₃,h]
      linarith only [val])
  simpa only [add_div,add_assoc] using bad
