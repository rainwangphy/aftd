import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_nonhit

Topic: information   Node: ca1307f72ae5

Provenance: helper lemma. OP-4256, IN-3087. For coloring_profile_projection_adjacent on the way to coloring_profile_nested_shared_optimum. Growth formula in arXiv:2612.27023 Theorem IV.13, bounded channel sizes in arXiv:2612.29650 Theorem 11. Reuse whole-row deletion from OP-3937. Keep the old charge outside R with coefficient c−1. Use both demotion bounds and price the mesh loss by the actual cross term. Apply the grid correction to the derivative divided by c. When cd exceeds one, the zero-load test pays for the negative coefficient of the outside charge.

Let F be an old row family, R a new row and G the ordinary letters. Suppose 0<z<1, Safe F z E, and W and V satisfy the signed recurrences before and after inserting R. Write s=|R|z<1. Assume c≥1, cz≤1, A+c(1−s)≤1, A+cs≤1 and E+jz≤(1−s+jz)(A+cjz) for each integer 0≤j≤|R|. Let T=G∖R, Q the complement of G, D=G∩R, O=Q∖R and k=|Q∩R|z. Use ColoringProjection.charge and cross. Put d=1−|D|z−charge(F,W,z,T,D). Then V(G)>0, d>0, and (1−z)d times the sum of the new charge on Q at G and (c−1) times the old charge on O at T, less A+(c−1)k inside the parentheses, is at most (c−1)z times the old cross term on D,O at T.
-/

namespace ColoringProjection
open Finset
set_option maxHeartbeats 1400000

lemma tilt_grid {z s A c E x y : ℝ} {k : ℕ}
    (zp : 0 < z) (ss : s < 1) (ks : (k:ℝ)*z ≤ s) (one : 1 ≤ c)
    (low : A+c*(1-s) ≤ 1) (high : A+c*s ≤ 1)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (total : x+y ≤ E)
    (grid : ∀ j : ℕ, j ≤ k →
      E+(j:ℝ)*z ≤ (1-s+(j:ℝ)*z)*(A+c*((j:ℝ)*z))) :
    let a := (k:ℝ)*z
    let d := 1-s+a-x
    E+a + (1-c*z)*min x y ≤ d*(A+c*a) + x + (1-c*d)*y := by
  intro a d
  have cp : 0 < c := by linarith only [one]
  have t := grid 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero] at t
  have an : 0 ≤ A := by
    by_contra! h
    have u : 0 < 1-s := sub_pos.mpr ss
    exact (not_lt.mpr ((add_nonneg xn yn).trans (total.trans t))) (mul_neg_of_pos_of_neg u h)
  have cap : 0 ≤ 1-(A+c*a) := by
    have lt := mul_le_mul_of_nonneg_left ks cp.le
    unfold a
    linarith only [lt,high]
  let m := min x y
  have mp : 0 ≤ m := le_min xn yn
  have mx : m ≤ x := min_le_left _ _
  have my : m ≤ y := min_le_right _ _
  have core : E+a + (1-c*z)*m ≤
      (1-s+a-m)*(A+c*a)+m+(1-c*(1-s+a-m))*m := by
    let b := A+c*(1-s+2*a)-1
    have bd : b/c ≤ 2*((k:ℝ)*z)+z := (div_le_iff₀ cp).mpr (by
      unfold b a
      linarith only [low,mul_nonneg cp.le zp.le])
    obtain ⟨u,hu,mc⟩ := correction zp mp bd
    have gap := grid (k-u) (Nat.sub_le _ _)
    rw [Nat.cast_sub hu] at gap
    have pay := mul_le_mul_of_nonneg_left mc cp.le
    have be : c*(b/c) = b := mul_div_cancel₀ _ cp.ne'

    unfold b at pay
    unfold b at be
    unfold a at pay be ⊢
    linarith only [gap,pay,congrArg (fun t => t * m) be,congrArg (fun t => t * ((u:ℝ)*z)) be]
  change E + a + (1 - c*z)*m ≤ _
  rcases le_total y x with h|h
  · rw [show m = y from min_eq_right h] at core ⊢
    unfold d
    linarith only [core,mul_nonneg (sub_nonneg.mpr h) cap,
      mul_nonneg (mul_nonneg cp.le (sub_nonneg.mpr h)) yn]
  rw [show m = x from min_eq_left h] at core ⊢
  change E+a+(1-c*z)*x ≤ d*(A+c*a)+x+(1-c*d)*x at core
  by_cases pos : c*d ≤ 1
  · linarith only [core,mul_nonneg (sub_nonneg.mpr pos) (sub_nonneg.mpr h)]
  have q : 0 ≤ a-x := by
    unfold d at pos
    apply nonneg_of_mul_nonneg_right _ cp
    linarith only [pos,low,an]
  have ea : c*E ≤ A := by
    linarith only [mul_le_mul_of_nonneg_left t cp.le,
      mul_le_mul_of_nonneg_right low an,sq_nonneg A]
  have dn : 0 ≤ d := nonneg_of_mul_nonneg_right (by linarith only [pos]) cp
  have room : 0 ≤ E+a-y := by linarith only [q,xn,total]
  linarith only [mul_nonneg (show 0 ≤ c*d-1 by linarith only [pos]) room,
    mul_le_mul_of_nonneg_left ea dn,mul_nonneg (mul_nonneg cp.le zp.le) xn]
end ColoringProjection

namespace ColoringProjection
set_option maxHeartbeats 1300000

lemma tilt_cut {z c E H x y C : ℝ} (zp : 0 < z) (zl : z < 1)
    (one : 1 ≤ c) (cz : c*z ≤ 1)
    (paid : H+x+y ≤ E)
    (a : C ≤ (1-z)*(E-H-y)) (b : C ≤ (1-z)*(E-H-x)) :
    (1-z)*(H+x+y-E) + (1-c*z)*C ≤ (1-z)*((1-c*z)*min x y) := by
  have v : C ≤ (1-z)*(E-H-x-y+min x y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,show E-H-x-y+x = E-H-y by ring]
      exact a
    rw [min_eq_right h,sub_add_cancel]
    exact b
  have m := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr cz)
  have rest := mul_nonneg (mul_nonneg (mul_nonneg
    (sub_nonneg.mpr zl.le) (show 0 ≤ c by linarith only [one])) zp.le) (sub_nonneg.mpr paid)
  linarith only [m,rest]

end ColoringProjection

set_option maxHeartbeats 1700000

open ColoringProjection Finset in
theorem coloring_profile_projection_nonhit {n : ℕ} {F : Finset (Finset (Fin n))}
    {R G : Finset (Fin n)} {z E A c : ℝ} {W V : Finset (Fin n) → ℝ}
    (zp : 0 < z) (zl : z < 1) (old : Safe F z E)
    (r : Rec F z W) (r' : Rec (insert R F) z V)
    (ss : (R.card:ℝ)*z < 1)
    (one : 1 ≤ c) (cz : c*z ≤ 1)
    (low : A+c*(1-(R.card:ℝ)*z) ≤ 1) (high : A+c*((R.card:ℝ)*z) ≤ 1)
    (grid : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z))) :
    let T := G \ R
    let Q := univ \ G
    let D := G ∩ R
    let O := Q \ R
    let k := ((Q ∩ R).card:ℝ)*z
    let d := 1-((D.card:ℝ)*z+charge F W z T D)
    0 < V G ∧ 0 < d ∧
      (1-z)*d*(charge (insert R F) V z G Q + (c-1)*charge F W z T O - (A+(c-1)*k))
          ≤ (c-1)*z*cross F W z T D O := by
  intro T Q D O k d
  let I := Q ∩ R
  have ok := old W r
  have pos (S) := (ok S).1
  obtain ⟨gd,go,gi,doo,di,io,full,card⟩ := partitions G R
  change Disjoint T D at gd
  change Disjoint T O at go
  change Disjoint T I at gi
  change Disjoint D O at doo
  change Disjoint D I at di
  change Disjoint I O at io
  change univ \ T = I ∪ D ∪ O at full
  change I.card + D.card = R.card at card
  have mm := projected zp zl r ok gd doo di io full
  have nn := projected zp zl r ok go doo.symm io.symm di.symm
    (by rw [full,union_right_comm])
  rw [cross_reverse] at nn
  have paid := (ok T).2
  have sep : Disjoint (I ∪ D) O := disjoint_union_left.mpr ⟨io,doo⟩
  rw [full,split_charge sep,split_charge di.symm] at paid
  have cut : (I.card:ℝ)*z + (D.card:ℝ)*z = (R.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,card]
  have xn := nonneg_charge zp r pos T D
  have yn := nonneg_charge zp r pos T O
  have hn := nonneg_charge zp r pos T I
  have ip : 0 ≤ (I.card:ℝ)*z := by positivity
  have dp : 0 ≤ (D.card:ℝ)*z := by positivity
  have small : E < 1 - (R.card:ℝ)*z := by
    have t := grid 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero] at t
    have b : A < 1 := by
      have cp : 0 < c := by linarith only [one]
      linarith only [low,mul_pos cp (sub_pos.mpr ss)]
    exact t.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left b (sub_pos.mpr ss))
  have rem : 0 < d := by
    unfold d
    linarith only [cut,paid,ip,small,hn,yn]
  have pp : 0 < V G := by
    rw [eval_row r r' pos]
    exact mul_pos rem (pos T)
  refine ⟨pp,rem,?_⟩
  have ev := eval_queries r r' pos G pp
  change d*charge (insert R F) V z G Q =
      charge F W z T I+k*((D.card:ℝ)*z+charge F W z T D)+d*charge F W z T O+
      cross F W z T D O at ev
  have cmp := tilt_grid (k := I.card) zp ss (by linarith only [cut,dp]) one low high
    xn yn (E := E) (by linarith only [paid,hn]) (fun j hj => grid j (hj.trans (by omega)))
  dsimp only at cmp
  rw [show 1-(R.card:ℝ)*z+(I.card:ℝ)*z-charge F W z T D = d by
    unfold d; linarith only [cut]] at cmp
  have loss := tilt_cut zp zl one cz paid mm nn
  have use := mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr zl.le)
  have mul := congrArg (fun u => (1-z)*u) ev
  rw [show (D.card:ℝ)*z+charge F W z T D = 1-d by unfold d; ring] at mul
  change (1-z)*d*(charge (insert R F) V z G Q + (c-1)*charge F W z T O -
        (A+(c-1)*((I.card:ℝ)*z))) ≤ _
  change (1-z)*(d*charge (insert R F) V z G Q) =
    (1-z)*(charge F W z T I+((I.card:ℝ)*z)*(1-d)+d*charge F W z T O+
      cross F W z T D O) at mul
  linarith only [mul,loss,use]
