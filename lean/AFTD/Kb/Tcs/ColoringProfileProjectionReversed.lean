import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionWide
import AFTD.Kb.Tcs.ColoringProfileProjectionIntersection
import AFTD.Kb.Tcs.ColoringProfileProjectionCredit
import AFTD.Kb.Tcs.ColoringProfileProjectionExposed
import AFTD.Kb.Tcs.ColoringProfileProjectionSharpScale
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionTriple
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionLower

/-!
# coloring_profile_projection_reversed

Topic: information   Node: d49f3d173341

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Above three residual grid steps use the tangent planes and clique estimate. For two steps keep the minimum charge, absence of conflict or a gain from a charged pair at both demotions. For three steps use the corrected cubic tangent at the actual singleton counts. Grid spacing leaves eleven patterns on the positive residual range, with exact polynomial inequalities on a triangle. The zero residual uses the first-row clique. See experiments 91923, 91938, 91944.

Take a ColoringProjection.Budget E at positive z for a finite row family F. Append rows R,S,T and denote the radius of the resulting covered graph by r. Write s,t,u for z times their respective sizes and assume 2z≤s≤t≤u<1. For all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤t assume E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). Suppose some nonnegative integer multiple j of z satisfies j+z≤s. Write x=1−s+j, y=1−t+j and w=1−u+j. Assume 1−z<y+w<1, x+yw<1−z and x+z+(y+z)(w+z)>1. Then z≤r.
-/

namespace ColoringPin
noncomputable section

def Refund (q w a b : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ a ≤ b ∧ (1-w*(1-q))*b ≤ a

namespace Refund
variable {q w a b u c d p z H h T j Y x y C E X : ℝ}
lemma same (q : ℝ) (an : 0 ≤ a) : Refund q 0 a a :=
  ⟨an,an,le_rfl,by simp⟩

lemma time (qp : 0 < q) (qu : q < 1) : Refund q 1 q 1 :=
  ⟨qp.le,zero_le_one,qu.le,by linarith⟩

lemma fraction (_qp : 0 < q) (qu : q < 1) (pn : 0 ≤ p)
    (pl : p < 1) (rate : p ≤ w*(1-p)) :
    Refund q w (1/(1-q*p)) (1/(1-p)) := by
  have den := sub_pos.mpr pl
  have lo : 1-p ≤ 1-q*p := by linarith only [mul_le_mul_of_nonneg_right qu.le pn]
  have de := den.trans_le lo
  refine ⟨(one_div_pos.mpr de).le,(one_div_pos.mpr den).le,one_div_le_one_div_of_le den lo,?_⟩
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ den de]
  have wn : 0 ≤ w := nonneg_of_mul_nonneg_left (pn.trans rate) den
  have a := mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr qu.le)
  linarith only [a,mul_nonneg (mul_nonneg wn pn) (sq_nonneg (1-q))]

lemma mul (f : Refund q w a b) (g : Refund q u c d) : Refund q (w+u) (a*c) (b*d) := by
  obtain ⟨an,bn,ab,ha⟩ := f
  obtain ⟨cn,dn,cd,hc⟩ := g
  refine ⟨mul_nonneg an cn,mul_nonneg bn dn,mul_le_mul ab cd cn bn,?_⟩
  linarith only [mul_le_mul_of_nonneg_right ha dn,mul_le_mul_of_nonneg_left hc bn,
    mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)]

lemma weaken (f : Refund q w a b) (qu : q < 1) (wu : w ≤ u) : Refund q u a b := by
  obtain ⟨an,bn,ab,ha⟩ := f
  refine ⟨an,bn,ab,?_⟩
  linarith only [ha,mul_nonneg (mul_nonneg (sub_nonneg.mpr wu) (sub_nonneg.mpr qu.le)) bn]

lemma add (f : Refund q w a b) (g : Refund q w c d) : Refund q w (a+c) (b+d) := by
  obtain ⟨an,bn,ab,ha⟩ := f
  obtain ⟨cn,dn,cd,hc⟩ := g
  exact ⟨add_nonneg an cn,add_nonneg bn dn,add_le_add ab cd,by linarith only [ha,hc]⟩

lemma restore (f : Refund q 5 a b) (v : Limit z E j X Y T d)
    (r : PaidPair q z j Y T d H x y C)
    (test : q^2*a+q*(1-q)*(T-j) < q^2*d^2/4) : b < d^2/4 := by
  by_contra! h
  have z1 : z ≤ 1/3 := by linarith only [v.toFrame.zl]
  have nn : 0 ≤ 1-5*(1-q) := by linarith only [r.range v |>.2.2.2,z1]
  have f1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h nn).trans f.2.2.2)
    (sq_nonneg q)
  have small : 5*d^2/4 ≤ T-j := by
    linarith only [v.lj,v.zp,mul_self_le_mul_self v.dp.le v.dz.le,
      mul_le_mul_of_nonneg_left z1 v.zp.le]
  have cmp : q*(5*d^2/4) ≤ T-j := by
    linarith only [mul_le_mul_of_nonneg_right r.qu.le (show 0 ≤ 5*d^2/4 by positivity),small]
  linarith only [test,f1,mul_le_mul_of_nonneg_left cmp (mul_pos r.qp (sub_pos.mpr r.qu)).le]

lemma half (qp : 0 < q) (qu : q < 1) (pn : 0 ≤ p) (ph : 3*p ≤ 1) :
    Refund q (1/2) (1/(1-q*p)) (1/(1-p)) :=
  fraction qp qu pn (by linarith only [ph]) (by linarith only [ph])

lemma hit (qp : 0 < q) (qu : q < 1) (pn : 0 ≤ p) (ph : 3*p ≤ 1)
    (zn : 0 ≤ z) (zh : 3*z ≤ 1) :
    Refund q 5 (q^2*z^3*p/((1-q*p)^2*(1-q*(p+z)))) (z^3*p/((1-p)^2*(1-(p+z)))) := by
  have t := time qp qu
  have f := half qp qu pn ph
  have g : Refund q 2 (1/(1-q*(p+z))) (1/(1-(p+z))) :=
    fraction qp qu (add_nonneg pn zn) (by linarith only [ph,zh]) (by linarith only [ph,zh])
  have h := (((t.mul t).mul (same q (show 0 ≤ z^3*p by positivity))).mul ((f.mul f).mul g))
  convert h.weaken qu (show (1:ℝ)+1+0+(1/2+1/2+2) ≤ 5 by norm_num) using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow] <;> ring
end Refund
end
end ColoringPin

namespace ColoringPin
noncomputable section

variable {z E j X Y T d q H x y C : ℝ}

namespace Limit
variable (v : Limit z E j X Y T d)
include v

lemma two_bound (y2 : Y = 2*z) :
    d ≤ 2*z^2/(2-3*z) ∧ (1-z)*d ≤ z*(1-z-(T-Y+z)) := by
  have c := v.db
  rw [y2] at c
  have zl := v.toFrame.zl
  have db : d*(2-3*z) ≤ 2*z^2 := by linarith only [c]
  refine ⟨(le_div_iff₀ (by linarith only [zl])).mpr db,?_⟩
  rcases le_or_gt z (3/10) with lo|lo
  · have poly : 0 ≤ 2-9*z+8*z^2 := by
      linarith only [sq_nonneg (z-3/10),lo]
    have h : (1-z)*d ≤ z*(1-2*z) := by
      apply (mul_le_mul_iff_right₀ (show 0 < 2-3*z by linarith only [zl])).mp
      linarith only [mul_le_mul_of_nonneg_left db (show 0 ≤ 1-z by linarith only [zl]),
        mul_nonneg v.zp.le poly]
    linarith only [h,mul_lt_mul_of_pos_left v.gz v.zp]
  have td : d ≤ 1-3*z := by linarith only [v.tu,v.dg,y2]
  linarith only [mul_le_mul_of_nonneg_left td (show 0 ≤ 1-z by linarith only [zl]),
    mul_le_mul_of_nonneg_left v.tu v.zp.le,congrArg (fun a : ℝ => z*a) y2,
    lo,mul_lt_mul_of_pos_right zl v.zp]

lemma tiny (y2 : Y = 2*z) :
    d^2/4 ≤ z^3/(1-z) ∧ d^2/4 ≤ z^3*z/((1-z)^2*(1-(z+z))) := by
  have zl := v.toFrame.zl
  have zp := v.zp
  have a : d ≤ 2*z^2 := by
    have t := (le_div_iff₀ (show 0 < 2-3*z by linarith only [zl])).mp (v.two_bound y2).1
    linarith only [t,mul_pos v.dp (show 0 < 1-3*z by linarith only [zl])]
  have b : d^2/4 ≤ z^3*z := by
    linarith only [mul_self_le_mul_self v.dp.le a]
  have first : d^2/4 ≤ z^3 := by
    linarith only [b,mul_nonneg (pow_nonneg zp.le 3) (show 0 ≤ 1-z by linarith only [zl])]
  have e : 0 < 1-z := by linarith only [zl]
  have u : 0 < 1-(z+z) := by linarith only [zl]
  have tiny : (1-z)^2*(1-(z+z)) ≤ 1 := by
    have h := mul_self_le_mul_self e.le (show 1-z ≤ 1 by linarith only [zp])
    linarith only [mul_le_mul_of_nonneg_right h u.le,zp]
  constructor
  · rw [le_div_iff₀ e]
    linarith only [first,mul_nonneg (sq_nonneg d) zp.le]
  rw [le_div_iff₀ (mul_pos (pow_pos e 2) u)]
  linarith only [b,mul_le_mul_of_nonneg_left tiny (sq_nonneg d)]

end Limit

namespace PaidPair
variable (v : Limit z E j X Y T d) (b : PaidPair q z j Y T d H x y C)
include v b

lemma compatible (bound : q*z*C ≤ x*y) : z*(1-z-(T-Y+z)) < (1-z)*d := by
  obtain ⟨m,hx,hy,_⟩ := b.range v
  have xp := m.trans_le (min_le_left _ _)
  have yp := m.trans_le (min_le_right _ _)
  have qp := b.qp
  have qu := b.qu
  have zp := v.zp
  have eps := b.eps v
  have pos : 0 < q^2*z*(T-Y+z-d)+q*(1-q)*(T-j) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sq_nonneg q) zp.le)
      (sub_nonneg.mpr v.dg)) (mul_pos (mul_pos qp (sub_pos.mpr qu)) (sub_pos.mpr v.jt))
  have gap : (1-q*(T+z))*x + q*(Y-z)*y + x*y < C := by
    linarith only [b.paid,b.deficit,pos]
  have t : 0 ≤ 1-q*(T+z) := by
    linarith only [qp,qu,mul_le_mul_of_nonneg_left v.tu qp.le,
      mul_le_mul_of_nonneg_left v.bg qp.le,mul_pos qp zp]
  have δ : z*(1-q*(z+(T-Y+z))) < (1-q*z)*d := by
    apply (mul_lt_mul_iff_right₀ (mul_pos qp (mul_pos xp yp))).mp
    have a := mul_le_mul_of_nonneg_left hy.le (mul_nonneg t xp.le)
    have c := mul_le_mul_of_nonneg_left hx.le
      (mul_nonneg (mul_nonneg qp.le (zp.le.trans v.bg)) yp.le)
    linarith only [mul_lt_mul_of_pos_left gap (mul_pos (mul_pos qp zp) (mul_pos qp v.dp)),
      mul_le_mul_of_nonneg_left bound (mul_pos qp v.dp).le,
      mul_le_mul_of_nonneg_left a (mul_pos qp zp).le,mul_le_mul_of_nonneg_left c (mul_pos qp zp).le]
  linarith only [δ,mul_pos (mul_pos zp (sub_pos.mpr qu))
    (show 0 < z+(T-Y+z)-d by linarith only [zp,v.dg])]

lemma unpaid (un : (q*z)^2 ≤ (1-q*z)*spare q (cash z j Y T d) H x y) :
    z^3/(1-z) < d^2/4 := by
  have qp := b.qp
  have zp := v.zp
  have st := Refund.time qp b.qu
  have fr := Refund.half qp b.qu zp.le v.toFrame.zl.le
  have h : Refund q 5 (q*z^3/(1-q*z)) (z^3/(1-z)) := by
    convert ((st.mul (Refund.same q (pow_nonneg zp.le 3))).mul fr).weaken b.qu
      (show (1:ℝ)+0+1/2 ≤ 5 by norm_num) using 1 <;> ring
  apply Refund.restore h v b
  have low : q^2*(q*z^3/(1-q*z)) ≤ q*z*spare q (cash z j Y T d) H x y := by
    rw [← mul_div_assoc,div_le_iff₀ (b.eps v)]
    linarith only [mul_le_mul_of_nonneg_left un (mul_pos qp zp).le]
  have a := b.combined v (P := 0) (by simpa only [add_zero] using b.dx)
    (by simpa only [add_zero] using b.dy)
  linarith only [a,low]

lemma direct {p : ℝ} (pn : 0 ≤ p) (ph : 3*p ≤ 1)
    (a : C+(q*z)^3*(q*p)/((1-q*p)^2*(1-(q*p+q*z))) ≤ (1-q*z)*(q^2*cash z j Y T d-H-x))
    (c : C+(q*z)^3*(q*p)/((1-q*p)^2*(1-(q*p+q*z))) ≤ (1-q*z)*(q^2*cash z j Y T d-H-y)) :
    z^3*p/((1-p)^2*(1-(p+z))) < d^2/4 := by
  apply Refund.restore (Refund.hit b.qp b.qu pn ph v.zp.le v.toFrame.zl.le) v b
  have t := b.combined v a c
  rw [← mul_div_assoc,mul_add q p z,show q^2*(q^2*z^3*p) = (q*z)^3*(q*p) by ring]
  linarith only [t,mul_nonneg (mul_pos b.qp v.zp).le b.slack]

lemma small_step (y2 : Y = 2*z)
    (rules : q*z*C ≤ x*y ∨ (q*z)^2 ≤ (1-q*z)*spare q (cash z j Y T d) H x y ∨
      (C+(q*z)^3*(q*z)/((1-q*z)^2*(1-(q*z+q*z))) ≤ (1-q*z)*(q^2*cash z j Y T d-H-x) ∧
       C+(q*z)^3*(q*z)/((1-q*z)^2*(1-(q*z+q*z))) ≤ (1-q*z)*(q^2*cash z j Y T d-H-y))) :
    False := by
  rcases rules with h|h|⟨a,c⟩
  · exact (b.compatible v h).not_ge (v.two_bound y2).2
  · exact (b.unpaid v h).not_ge (v.tiny y2).1
  exact (b.direct v v.zp.le v.toFrame.zl.le a c).not_ge (v.tiny y2).2

end PaidPair
end
end ColoringPin

namespace ColoringClique
noncomputable section
open Finset ColoringProjection
open ColoringScan (N includeN)

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}
    {G R D I O T : Finset (Fin n)} {z : ℝ} {d o : Fin n}

-- A directly conflicting pair provided by the two intersections in one row.
lemma row_pair (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (go : Disjoint G O) (di : Disjoint D I)
    (dr : (D ∩ R).Nonempty) (orow : (O ∩ R).Nonempty) :
    let p := ((G ∩ R).card:ℝ)*z
    cross F W z G D O + z^3*p/((1-p)^2*(1-(p+z))) ≤
      (1-z)*(charge F W z (G ∪ O) (D ∪ I)-charge F W z G (D ∪ I)) := by
  intro p
  obtain ⟨d,hd⟩ := dr
  obtain ⟨o,ho⟩ := orow
  obtain ⟨hd,hdR⟩ := mem_inter.mp hd
  obtain ⟨ho,hoR⟩ := mem_inter.mp ho
  have sub : insert o (G ∩ R) ⊆ R := insert_subset hoR inter_subset_right
  have fresh : o ∉ G ∩ R := fun h => disjoint_left.mp go (mem_inter.mp h).1 ho
  have size := card_le_card sub
  rw [card_insert_of_notMem fresh] at size
  have small : p+z < 1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr size) zp.le
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
    exact h.trans_lt (row_small zp r pos hR)
  exact pair_retain zp r pos go di hd ho (includeN hR hdR hoR) small
    (hit_ratio zp r pos hR G hdR) (hit_ratio zp r pos hR G hoR)

-- A zero-charge endpoint can be demoted without decreasing the original
-- query sum. Its conflict with one retained query gives an extra term.
lemma zero_endpoint (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (og : o ∉ G) (hd : d ∈ T) (ho : o ∈ T) (ne : d ≠ o)
    (conf : o ∈ N F d) (zero : ratio F W G o = 1) :
    charge F W z G T + z^2/(1-z) ≤ charge F W z (insert o G) (T.erase o) := by
  have fresh : Disjoint G {o} := by simpa using og
  have cheap : charge F W z G T = charge F W z G (T.erase o) := by
    unfold charge
    rw [← add_sum_erase T _ ho,zero,sub_self,zero_add]
  have low : z^2 ≤ cross F W z G {d} {o} := by
    simp only [cross,sum_singleton,covar,if_pos conf,sub_zero,zero,mul_one]
    calc
      _ = z*(z*1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ratio_ge zp r pos G d) zp.le) zp.le
  have sub : {d} ⊆ T.erase o := singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,hd⟩)
  have h := (low.trans (cross_sub zp r pos G sub (Subset.refl {o}))).trans
    (ordinary zp r pos fresh (T.erase o))
  rw [union_singleton] at h
  rw [cheap,add_comm,← le_sub_iff_add_le,div_le_iff₀' (sub_pos.mpr zl)]
  exact h

end
end ColoringClique

namespace ColoringClique
noncomputable section
open Finset ColoringProjection
open ColoringScan (N)

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}
    {G D O I T : Finset (Fin n)} {z E : ℝ} {d o : Fin n}

lemma compatible_one (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (G : Finset (Fin n)) (miss : o ∉ N F d) :
    z * covar F W G d o ≤ (ratio F W G d-1)*(ratio F W G o-1) := by
  rcases (ratio_ge zp r pos G d).eq_or_lt with eq|hi
  · have flip : d ∉ N F o := fun h => miss (covNeighbor h)
    have sym : covar F W G d o = covar F W G o d := by
      rw [ColoringDiff.covTwo,ColoringDiff.covTwo,ColoringDiff.two_symm F W G d o,mul_comm]
    rw [sym,covFactor pos G flip,← eq,sub_self,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos zp.le
      (mul_nonpos_of_nonneg_of_nonpos (covRatioPos F pos G o).le
        (sub_nonpos.mpr (ratio_ge zp r pos _ _)))
  have e := (div_le_iff₀' (sub_pos.mpr zl)).mp (positive_ratio zp r pos hi)
  have u : z*ratio F W G d ≤ ratio F W G d-1 := by linarith only [e]
  rw [covFactor pos G miss,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (ratio_ge zp r pos (G \ N F d) o) (ratio F W G o))
    (mul_nonneg zp.le (covRatioPos F pos G d).le)).trans
      (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr (ratio_ge zp r pos G o)))

theorem compatible (zp : 0 < z) (zl : z < 1) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (G : Finset (Fin n)) (miss : ∀ d ∈ D, ∀ o ∈ O, o ∉ N F d) :
    z*cross F W z G D O ≤ charge F W z G D * charge F W z G O := by
  have line (o : Fin n) (ho : o ∈ O) :
      z * ∑ d ∈ D, covar F W G d o ≤
        (∑ d ∈ D, (ratio F W G d-1))*(ratio F W G o-1) := by
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun d hd => compatible_one zp zl r pos G (miss d hd o ho)
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum line) zp.le) zp.le
  rw [← mul_sum (a := ∑ d ∈ D, (ratio F W G d-1))] at h
  unfold charge cross
  exact h.trans_eq (by ring)

lemma zero_slack_set (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (old : OnQueries F univ z E) (gt : Disjoint G T)
    (hd : d ∈ T) (ho : o ∈ T) (ne : d ≠ o) (conf : o ∈ N F d)
    (zero : ratio F W G o = 1) :
    z^2 ≤ (1-z)*(E-charge F W z G T) := by
  obtain ⟨pos,ok⟩ := old W r
  have g' : Disjoint (insert o G) (T.erase o) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _, gt.mono_right (erase_subset _ _)⟩
  have h := zero_endpoint zp zl r pos (disjoint_left.mp gt.symm ho) hd ho ne conf zero
  have ub := ok _ _ g' (subset_univ _)
  apply (div_le_iff₀' (sub_pos.mpr zl)).mp
  linarith only [h,ub]

theorem zero_slack (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (old : OnQueries F univ z E)
    (gd : Disjoint G D) (go : Disjoint G O) (gi : Disjoint G I)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O)
    (hd : d ∈ D) (ho : o ∈ O) (conf : o ∈ N F d)
    (zero : ratio F W G d = 1 ∨ ratio F W G o = 1) :
    z^2 ≤ (1-z)*(E-charge F W z G I-charge F W z G D-charge F W z G O) := by
  have gt : Disjoint G (I ∪ D ∪ O) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨gi,gd⟩,go⟩
  have dT : d ∈ I ∪ D ∪ O := mem_union_left _ (mem_union_right _ hd)
  have oT : o ∈ I ∪ D ∪ O := mem_union_right _ ho
  have ne : d ≠ o := ne_of_mem_of_not_mem hd (disjoint_left.mp doo.symm ho)
  have h : z^2 ≤ (1-z)*(E-charge F W z G (I ∪ D ∪ O)) := by
    rcases zero with h|h
    · exact zero_slack_set zp zl r old gt oT dT ne.symm (covNeighbor conf) h
    exact zero_slack_set zp zl r old gt dT oT ne conf h
  rw [split_charge (disjoint_union_left.mpr ⟨io,doo⟩),split_charge di.symm] at h
  linarith only [h]

end
end ColoringClique

namespace ColoringPin
noncomputable section
open Finset ColoringProjection ColoringDiff ColoringHigh
open ColoringScan (N)

variable {n : ℕ} {F : Finset (Finset (Fin n))} {S R U G D I O : Finset (Fin n)}
    {W : Finset (Fin n) → ℝ} {E z j X Y T d q : ℝ}

lemma charged (v : Limit z E j X Y T d)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (q*z))
    (qp : 0 < q) (qu : q < 1) (bd : Budget z F E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : (U.card:ℝ)*z = j+1-T) (load : ((U ∩ S).card:ℝ)*z = j+z) :
    z^2 < (1-z)*d := by
  have rp := hr.1
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have safe := safe_budget rp rl (quad v.zp (Budget.add (R := R) bd (v.allows rs)) qp qu.le).2
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  have pos (A) := (safe W r A).1
  have b := extract v hr qp qu bd rs st ut load r
  dsimp only at b
  exact lowerD v b (ColoringDiff.charge_floor rp rl r pos _ _) (ColoringDiff.charge_floor rp rl r pos _ _)

lemma two_direct {a o : Fin n} (zp : 0 < z) (small : z+z < 1) (r : Rec F z W)
    (old : OnQueries F univ z E)
    (gd : Disjoint G D) (go : Disjoint G O) (gi : Disjoint G I)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O)
    (ha : a ∈ D) (ho : o ∈ O) (conf : o ∈ N F a)
    (ra : 1 < ratio F W G a) (ro : 1 < ratio F W G o) :
    cross F W z G D O + z^3*z/((1-z)^2*(1-(z+z))) ≤
      (1-z)*(E-charge F W z G I-charge F W z G D) := by
  obtain ⟨pos,cap⟩ := old W r
  have ca := ColoringClique.positive_ratio zp r pos ra
  have co := ColoringClique.positive_ratio zp r pos ro
  have dis : Disjoint (G ∪ O) (D ∪ I) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨gd,gi⟩,disjoint_union_right.mpr ⟨doo.symm,io.symm⟩⟩
  have upper := cap _ _ dis (subset_univ _)
  have h := ColoringClique.pair_retain zp r pos go di ha ho conf small ca co
  rw [split_charge (G := G) di] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [zp,small]))
  linarith only [upper]

lemma two_rules (zp : 0 < z) (small : z+z < 1) (r : Rec F z W)
    (old : OnQueries F univ z E)
    (gd : Disjoint G D) (go : Disjoint G O) (gi : Disjoint G I)
    (doo : Disjoint D O) (di : Disjoint D I) (io : Disjoint I O) :
    let H := charge F W z G I
    let x := charge F W z G D
    let y := charge F W z G O
    let C := cross F W z G D O
    z*C ≤ x*y ∨ z^2 ≤ (1-z)*(E-H-x-y) ∨
      C+z^3*z/((1-z)^2*(1-(z+z))) ≤ (1-z)*(E-H-x) ∧
      C+z^3*z/((1-z)^2*(1-(z+z))) ≤ (1-z)*(E-H-y) := by
  intro H x y C
  have zl : z < 1 := by linarith only [zp,small]
  have pos := (old W r).1
  by_cases miss : ∀ a ∈ D, ∀ o ∈ O, o ∉ N F a
  · exact Or.inl (ColoringClique.compatible zp zl r pos G miss)
  push Not at miss
  obtain ⟨a,ha,o,ho,conf⟩ := miss
  right
  rcases (ratio_ge zp r pos G a).eq_or_lt with eq|ra
  · exact Or.inl (ColoringClique.zero_slack zp zl r old gd go gi doo di io ha ho conf
      (Or.inl eq.symm))
  rcases (ratio_ge zp r pos G o).eq_or_lt with eq|ro
  · exact Or.inl (ColoringClique.zero_slack zp zl r old gd go gi doo di io ha ho conf
      (Or.inr eq.symm))
  refine Or.inr ⟨two_direct zp small r old gd go gi doo di io ha ho conf ra ro,?_⟩
  unfold C
  rw [cross_reverse]
  exact two_direct zp small r old go gd gi doo.symm io.symm di.symm ho ha (covNeighbor conf) ro ra

lemma noTwo (v : Limit z E j X Y T d)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (q*z))
    (qp : 0 < q) (qu : q < 1) (bd : Budget z F E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : (U.card:ℝ)*z = j+1-T) (load : ((U ∩ S).card:ℝ)*z = j+z)
    (y2 : Y = 2*z) : False := by
  let G := univ \ (U ∪ S)
  let D := S \ U
  let O := U \ S
  let I := U ∩ S
  have rp := hr.1
  have small : q*z + q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have rl : q*z < 1 := by linarith only [rp,small]
  have safe := safe_budget rp rl (quad v.zp (Budget.add (R := R) bd (v.allows rs)) qp qu.le).2
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  have b := extract v hr qp qu bd rs st ut load r
  dsimp only at b
  have gd : Disjoint G D := by simp [disjoint_left,G,D]; tauto
  have go : Disjoint G O := by simp [disjoint_left,G,O]; tauto
  have gi : Disjoint G I := by simp [disjoint_left,G,I]; tauto
  have doo : Disjoint D O := by simp [disjoint_left,D,O]; tauto
  have di : Disjoint D I := by simp [disjoint_left,D,I]; tauto
  have io : Disjoint I O := by simp [disjoint_left,I,O]; tauto
  exact b.small_step v y2 (two_rules rp small r (toQueries rp safe univ) gd go gi doo di io)

end
end ColoringPin

namespace ColoringNominal
open ColoringTerminalPlane
noncomputable section
variable {z s t u E p q r P Q R : ℝ}

def fail (z s t u E p q r : ℝ) : Prop :=
  ∃ P Q R : ℝ, p ≤ P ∧ q ≤ Q ∧ r ≤ R ∧ P+Q+R < 1 ∧
    (p=0 → P=0) ∧ (q=0 → Q=0) ∧ (r=0 → R=0) ∧
    slack s t u E P Q R + 2*z*((1-P)*(P-p)+(1-Q)*(Q-q)+(1-R)*(R-r)) < 0

def atTip (z s t u E p q r : ℝ) :=
  slack s t u E p q r + (1-p-q-r)*(ColoringTerminalPlane.slope s t u E p q r + 2*z*(q+r))

lemma point (zn : 0 ≤ z) (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r)
    (bad : fail z s t u E p q r)
    (base : 0 ≤ slack s t u E p q r)
    (x : p = 0 ∨ 0 ≤ atTip z s t u E p q r)
    (y : q = 0 ∨ 0 ≤ atTip z t s u E q p r)
    (w : r = 0 ∨ 0 ≤ atTip z u s t E r p q) : False := by
  obtain ⟨P,Q,R,pp,qq,rr,sm,p0,q0,r0,neg⟩ := bad
  have sn : 0 < 1-p-q-r := by linarith only [pp,qq,rr,sm]
  have a : 0 ≤ (P-p)*atTip z s t u E p q r := by
    rcases x with h|h
    · rw [p0 h,h]; simp
    exact mul_nonneg (sub_nonneg.mpr pp) h
  have b : 0 ≤ (Q-q)*atTip z t s u E q p r := by
    rcases y with h|h
    · rw [q0 h,h]; simp
    exact mul_nonneg (sub_nonneg.mpr qq) h
  have c : 0 ≤ (R-r)*atTip z u s t E r p q := by
    rcases w with h|h
    · rw [r0 h,h]; simp
    exact mul_nonneg (sub_nonneg.mpr rr) h
  have tap := tangent (s:=s) (t:=t) (u:=u) (E:=E) pn qn rn
    (show p+q+r ≤ 1 by linarith only [sn]) (pn.trans pp) (qn.trans qq) (rn.trans rr) sm.le
  have first := mul_nonneg (mul_nonneg zn (sub_nonneg.mpr pp))
    (show 0 ≤ 1-P-(q+r) by linarith only [qq,rr,sm])
  have second := mul_nonneg (mul_nonneg zn (sub_nonneg.mpr qq))
    (show 0 ≤ 1-Q-(p+r) by linarith only [pp,rr,sm])
  have third := mul_nonneg (mul_nonneg zn (sub_nonneg.mpr rr))
    (show 0 ≤ 1-R-(p+q) by linarith only [pp,qq,sm])
  have deficit : intercept s t u E p q r + ColoringTerminalPlane.slope s t u E p q r * P +
      ColoringTerminalPlane.slope t s u E q p r * Q + ColoringTerminalPlane.slope u s t E r p q * R +
      2*z*((q+r)*(P-p)+(p+r)*(Q-q)+(p+q)*(R-r)) < 0 := by
    linarith only [neg,tap,first,second,third]
  have left := mul_nonneg base (sub_nonneg.mpr sm.le)
  have strict := mul_neg_of_pos_of_neg sn deficit
  unfold atTip slack ColoringTerminalPlane.slope at a b c
  unfold slack at left
  unfold intercept ColoringTerminalPlane.slope at strict
  linarith only [strict,left,a,b,c]

lemma shift {j : ℝ} (bad : fail z s t u E p q r) :
    fail z (s-j) (t-j) (u-j) (E+j) p q r := by
  obtain ⟨P,Q,R,pp,qq,rr,sm,p0,q0,r0,neg⟩ := bad
  refine ⟨P,Q,R,pp,qq,rr,sm,p0,q0,r0,?_⟩
  unfold slack at *
  linarith only [neg]

lemma swap (bad : fail z s t u E p q r) : fail z t s u E q p r := by
  obtain ⟨P,Q,R,pp,qq,rr,sm,p0,q0,r0,neg⟩ := bad
  refine ⟨Q,P,R,qq,pp,rr,by linarith only [sm],q0,p0,r0,?_⟩
  unfold slack at *
  linarith only [neg]

def budget (z g L wt : ℝ) :=
  (1-wt)*(L-3*z)^2*(2*z+g) + wt*((L-2*z)^2*(3*z+g)-z*L^2)

def raw (z g L wt p q r : ℝ) :=
  L^2*((L+p-q-r)*(L-3*z)+(L+q-p-r)*(L-3*z)+(L+r-p-q)*(2*z+g))
  -(3*L-p-q-r)*budget z g L wt
  -(L^4-L^2*p^2-L^2*q^2-L^2*r^2+2*L*p*q*r)

def fee (z g L wt : ℝ) (dir : ℕ) (p q r : ℝ) :=
  (L-p-q-r)*(L^2*(if dir = 3 then 2*z+g-2*(L-3*z) else -(2*z+g))
    +budget z g L wt+2*p*L^2-2*q*r*L+2*z*(q+r)*L)

def vertex (i j w : ℕ) (dir : ℕ) (wt x y a : ℝ) :=
  let L := x+y+a
  let g := a/6
  let z := y/5+g
  let p := (i:ℝ)*z
  let q := (j:ℝ)*z
  let r := L-(5-(w:ℝ))*z-g
  raw z g L wt p q r + match dir with
    | 0 => 0
    | 1 => fee z g L wt 1 p q r
    | 2 => fee z g L wt 2 q p r
    | _ => fee z g L wt 3 r p q

def cert (i j w dir : ℕ) :=
  ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ x y a : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a →
    0 ≤ vertex i j w dir l x y a

structure Common (z g E : ℝ) : Prop where
  zp : 0 < z
  gp : 0 < g
  gz : g ≤ z
  cap : 5*z+g ≤ 1
  E₀ : E ≤ (1-3*z)^2*(2*z+g)
  E₁ : E ≤ (1-2*z)^2*(3*z+g)-z

variable {i j w dir : ℕ} {g : ℝ}

lemma value (v : Common z g E) (c : cert i j w dir) (up : dir ≤ 3) :
    ∃ A : ℝ, E ≤ A ∧
      let p := (i:ℝ)*z
      let q := (j:ℝ)*z
      let r := 1-(5-(w:ℝ))*z-g
      0 ≤ match dir with
      | 0 => slack (3*z) (3*z) (1-(2*z+g)) A p q r
      | 1 => atTip z (3*z) (3*z) (1-(2*z+g)) A p q r
      | 2 => atTip z (3*z) (3*z) (1-(2*z+g)) A q p r
      | _ => atTip z (1-(2*z+g)) (3*z) (3*z) A r p q := by
  obtain ⟨l,ln,lu,h⟩ := c
  have test := h (1-5*z-g) (5*(z-g)) (6*g) (by linarith only [v.cap])
    (by linarith only [v.gz]) (by linarith only [v.gp])
  refine ⟨budget z g 1 l,?_,?_⟩
  · unfold budget
    linarith only [mul_le_mul_of_nonneg_left v.E₀ (sub_nonneg.mpr lu),
      mul_le_mul_of_nonneg_left v.E₁ ln]
  unfold vertex at test
  dsimp only at test
  rw [show 1-5*z-g+5*(z-g)+6*g=1 by ring,show 6*g/6=g by ring,show 5*(z-g)/5+g=z by ring] at test
  dsimp only
  interval_cases dir <;>

    norm_num [raw,fee,atTip,slack,ColoringTerminalPlane.slope] at test ⊢ <;>
    linarith only [test]

lemma slack_mono {A : ℝ} (sm : p+q+r ≤ 1) (ea : E ≤ A)
    (ok : 0 ≤ slack s t u A p q r) : 0 ≤ slack s t u E p q r := by
  unfold slack at *
  linarith only [ok,mul_nonneg (sub_nonneg.mpr ea)
    (show 0 ≤ 3-p-q-r by linarith only [sm])]

lemma tip_mono {A : ℝ} (ea : E ≤ A)
    (ok : 0 ≤ atTip z s t u A p q r) : 0 ≤ atTip z s t u E p q r := by
  unfold atTip slack ColoringTerminalPlane.slope at *
  linarith only [ok,ea]


def cost (z p g E : ℝ) :=
  slack (3*z) (3*z) (1-(2*z+g)) E p p (1-4*z-g)
def low (z g : ℝ) := (1-3*z)^2*(2*z+g)
def high (z g : ℝ) := (1-2*z)^2*(3*z+g)-z

lemma chord {a b u v : ℝ} (ab : a ≤ b) (ag : a ≤ g) (gb : g ≤ b)
    (un : 0 ≤ u) (l : 0 ≤ cost z p a (u*a+v)) (h : 0 ≤ cost z p b (u*b+v)) :
    0 ≤ cost z p g (u*g+v) := by
  rcases ab.eq_or_lt with e | e
  · rwa [le_antisymm (gb.trans e.ge) ag]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr e)).mp
  have a1 := mul_nonneg (sub_nonneg.mpr gb) l
  have b1 := mul_nonneg (sub_nonneg.mpr ag) h
  have w := mul_nonneg (mul_nonneg un (sub_nonneg.mpr e.le))
    (mul_nonneg (sub_nonneg.mpr gb) (sub_nonneg.mpr ag))
  unfold cost slack at a1 b1 ⊢
  linarith only [a1,b1,w]

lemma chordLow {a b : ℝ} (ag : a ≤ g) (gb : g ≤ b)
    (l : 0 ≤ cost z p a (low z a)) (h : 0 ≤ cost z p b (low z b)) :
    0 ≤ cost z p g (low z g) := by
  have f (x) : low z x = (1-3*z)^2*x+(1-3*z)^2*(2*z) := by unfold low; ring
  rw [f] at l h ⊢
  exact chord (ag.trans gb) ag gb (sq_nonneg _) l h

lemma chordHigh {a b : ℝ} (ag : a ≤ g) (gb : g ≤ b)
    (l : 0 ≤ cost z p a (high z a)) (h : 0 ≤ cost z p b (high z b)) :
    0 ≤ cost z p g (high z g) := by
  have f (x) : high z x = (1-2*z)^2*x+((1-2*z)^2*(3*z)-z) := by unfold high; ring
  rw [f] at l h ⊢
  exact chord (ag.trans gb) ag gb (sq_nonneg _) l h

lemma contact {p : ℝ} (zp : 0 < z) (zu : 5*z ≤ 1) (pp : p=z ∨ p=2*z) :
    0 ≤ cost z p (6*z^2/(2-5*z)) (low z (6*z^2/(2-5*z))) := by
  have pos : 0 < 2-5*z := by linarith only [zu]
  apply (mul_le_mul_iff_right₀ (pow_pos pos 2)).mp
  rw [mul_zero]
  have f : 0 ≤ 4*z^3 := by positivity
  rcases pp with h|h
  · rw [h]
    have eq : (2-5*z)^2*cost z z (6*z^2/(2-5*z)) (low z (6*z^2/(2-5*z))) =
        4*z^3*(1-4*z)*(9*z^2-8*z+2) := by
      unfold cost slack low
      field_simp
      ring
    rw [eq]
    exact mul_nonneg (mul_nonneg f (by linarith only [zu]))
      (by linarith only [zu,sq_nonneg z])
  rw [h]
  have eq : (2-5*z)^2*cost z (2*z) (6*z^2/(2-5*z)) (low z (6*z^2/(2-5*z))) =
      8*z^3*(27*z^3-20*z^2+z+1) := by
    unfold cost slack low
    field_simp
    ring
  rw [eq]
  have e : 0 ≤ z^3 := by positivity
  exact mul_nonneg (by positivity)
    (by linarith only [zp,zu,e,mul_le_mul_of_nonneg_left zu zp.le])

lemma diagonal (v : Common z g E) (pp : p=z ∨ p=2*z) :
    0 ≤ cost z p g E := by
  have zp := v.zp
  have zu : 5*z ≤ 1 := by linarith only [v.gp,v.cap]
  have sm : p+p+(1-4*z-g) ≤ 1 := by
    rcases pp with h|h <;> linarith only [h,zp,v.gp]
  have left : 0 ≤ cost z p 0 (high z 0) := by
    unfold cost slack high
    rcases pp with h|h <;> rw [h]
    · linarith only [mul_nonneg (pow_nonneg zp.le 3)
        (show 0 ≤ 1-3*z by linarith only [zu])]
    · linarith only [pow_nonneg zp.le 3]
  rcases le_or_gt (1/6) z with hi|lo
  · have right : 0 ≤ cost z p z (high z z) := by
      unfold cost slack high
      rcases pp with h|h <;> rw [h]
      · linarith only [mul_nonneg (mul_nonneg (sq_nonneg z)
          (show 0 ≤ 6*z-1 by linarith only [hi])) (show 0 ≤ 3-8*z by linarith only [zu])]
      · have gap : 0 ≤ 24*z-16*z^2-3 := by linarith only [hi,mul_le_mul_of_nonneg_left zu zp.le]
        linarith only [mul_nonneg (sq_nonneg z) gap]
    exact slack_mono sm v.E₁ (chordHigh v.gp.le v.gz left right)
  let h := 6*z^2/(2-5*z)
  have pos : 0 < 2-5*z := by linarith only [zu]
  have step : 0 ≤ cost z p h (low z h) := contact zp zu pp
  have same : high z h = low z h := by
    have hh : h*(2-5*z) = 6*z^2 := div_mul_cancel₀ _ pos.ne'
    unfold high low
    linarith only [congrArg (fun a : ℝ => z*a) hh]
  rcases le_total g h with gl | gu
  · rw [← same] at step
    exact slack_mono sm v.E₁ (chordHigh v.gp.le gl left step)
  have right : 0 ≤ cost z p z (low z z) := by
    have a := mul_le_mul_of_nonneg_left lo.le zp.le
    unfold cost slack low
    rcases pp with h'|h' <;> rw [h']
    · have b : 0 ≤ 1+10*z-81*z^2 := by linarith only [a,lo]
      linarith only [mul_nonneg (sq_nonneg z) b]
    · have b : 0 ≤ 1+4*z-27*z^2 := by linarith only [a,lo]
      linarith only [mul_nonneg (sq_nonneg z) b]
  exact slack_mono sm v.E₀ (chordLow gu v.gz step right)

lemma check (v : Common z g E) (bad : fail z (3*z) (3*z) (1-(2*z+g)) E
    ((i:ℝ)*z) ((j:ℝ)*z) (1-(5-(w:ℝ))*z-g))
    (base : cert i j w 0 ∨ (i=j ∧ w=1 ∧ (i=1 ∨ i=2)))
    (a : i=0 ∨ cert i j w 1)
    (b : j=0 ∨ i=j ∨ cert i j w 2) (c : cert i j w 3) :
    False := by
  have zp := v.zp
  have pn : 0 ≤ (i:ℝ)*z := by positivity
  have qn : 0 ≤ (j:ℝ)*z := by positivity
  have rn : 0 ≤ 1-(5-(w:ℝ))*z-g := by
    linarith only [v.cap,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) zp.le]
  have tip : (i:ℝ)*z = 0 ∨
      0 ≤ atTip z (3*z) (3*z) (1-(2*z+g)) E ((i:ℝ)*z) ((j:ℝ)*z) (1-(5-(w:ℝ))*z-g) := by
    rcases a with h|h
    · exact Or.inl (by simp [h])
    obtain ⟨A,ea,h'⟩ := value v h (by decide)
    exact Or.inr (tip_mono ea h')
  refine point zp.le pn qn rn bad ?_ tip ?_ ?_
  rotate_left
  · rcases b with h|h|h
    · exact Or.inl (by simp [h])
    · rw [h] at tip ⊢; exact tip
    obtain ⟨A,ea,h'⟩ := value v h (by decide)
    exact Or.inr (tip_mono ea h')
  · obtain ⟨A,ea,h'⟩ := value v c (by decide)
    exact Or.inr (tip_mono ea h')
  rcases base with h|⟨h,e,l⟩
  · obtain ⟨A,ea,h'⟩ := value v h (by decide)
    obtain ⟨P,Q,R,pP,qQ,rR,sm,_⟩ := bad
    exact slack_mono (by linarith only [pP,qQ,rR,sm]) ea h'
  rw [← h,e]
  simpa only [Nat.cast_one,show (5:ℝ)-1=4 by norm_num] using
    (show 0 ≤ slack (3*z) (3*z) (1-(2*z+g)) E ((i:ℝ)*z) ((i:ℝ)*z) (1-4*z-g) from
      diagonal v (by rcases l with l|l <;> simp [l]))

set_option maxHeartbeats 2800000 in
lemma v0010 : cert 0 0 1 0 := by
  refine ⟨3/20,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v0013 : cert 0 0 1 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1010 : cert 1 0 1 0 := by
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1011 : cert 1 0 1 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1013 : cert 1 0 1 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1111 : cert 1 1 1 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1113 : cert 1 1 1 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2110 : cert 2 1 1 0 := by
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2111 : cert 2 1 1 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2112 : cert 2 1 1 2 := by
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2113 : cert 2 1 1 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2211 : cert 2 2 1 1 := by
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2213 : cert 2 2 1 3 := by
  refine ⟨1/2,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v0020 : cert 0 0 2 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v0023 : cert 0 0 2 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1020 : cert 1 0 2 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1021 : cert 1 0 2 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1023 : cert 1 0 2 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1120 : cert 1 1 2 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1121 : cert 1 1 2 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1123 : cert 1 1 2 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2120 : cert 2 1 2 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2121 : cert 2 1 2 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2122 : cert 2 1 2 2 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v2123 : cert 2 1 2 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v0030 : cert 0 0 3 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v0033 : cert 0 0 3 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1030 : cert 1 0 3 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1031 : cert 1 0 3 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1033 : cert 1 0 3 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1130 : cert 1 1 3 0 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1131 : cert 1 1 3 1 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 2800000 in
lemma v1133 : cert 1 1 3 3 := by
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro x y a hx hy ha
  norm_num [vertex,raw,budget,fee]
  apply sub_nonneg.mp
  ring_nf
  positivity


set_option maxHeartbeats 1500000 in
lemma short (v : Common z g E) (bad : fail z (3*z) (3*z) (1-(2*z+g)) E
    ((i:ℝ)*z) ((j:ℝ)*z) (1-(5-(w:ℝ))*z-g))
    (wp : 1 ≤ w) (wu : w ≤ 3) (ord : j ≤ i) (close : i ≤ j+1) : False := by
  have sm : (i:ℝ)*z+j*z+(1-(5-(w:ℝ))*z-g) < 1 := by
    obtain ⟨P,Q,R,pp,qq,rr,s,_⟩ := bad
    linarith only [pp,qq,rr,s]
  have small : i+j+w ≤ 5 := by
    by_contra! h
    have h' : (6:ℝ) ≤ i+j+(w:ℝ) := by exact_mod_cast (show 6 ≤ i+j+w by omega)
    linarith only [mul_le_mul_of_nonneg_right h' v.zp.le,sm,v.gz]
  have poss : (i=0 ∧ j=0 ∧ w=1) ∨
      (i=1 ∧ j=0 ∧ w=1) ∨
      (i=1 ∧ j=1 ∧ w=1) ∨
      (i=2 ∧ j=1 ∧ w=1) ∨
      (i=2 ∧ j=2 ∧ w=1) ∨
      (i=0 ∧ j=0 ∧ w=2) ∨
      (i=1 ∧ j=0 ∧ w=2) ∨
      (i=1 ∧ j=1 ∧ w=2) ∨
      (i=2 ∧ j=1 ∧ w=2) ∨
      (i=0 ∧ j=0 ∧ w=3) ∨
      (i=1 ∧ j=0 ∧ w=3) ∨
      (i=1 ∧ j=1 ∧ w=3) := by omega
  rcases poss with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact check v bad (Or.inl v0010) (Or.inl rfl) (Or.inl rfl) v0013
  · exact check v bad (Or.inl v1010) (Or.inr v1011) (Or.inl rfl) v1013
  · exact check v bad (Or.inr (by decide)) (Or.inr v1111) (Or.inr (Or.inl rfl)) v1113
  · exact check v bad (Or.inl v2110) (Or.inr v2111) (Or.inr (Or.inr v2112)) v2113
  · exact check v bad (Or.inr (by decide)) (Or.inr v2211) (Or.inr (Or.inl rfl)) v2213
  · exact check v bad (Or.inl v0020) (Or.inl rfl) (Or.inl rfl) v0023
  · exact check v bad (Or.inl v1020) (Or.inr v1021) (Or.inl rfl) v1023
  · exact check v bad (Or.inl v1120) (Or.inr v1121) (Or.inr (Or.inl rfl)) v1123
  · exact check v bad (Or.inl v2120) (Or.inr v2121) (Or.inr (Or.inr v2122)) v2123
  · exact check v bad (Or.inl v0030) (Or.inl rfl) (Or.inl rfl) v0033
  · exact check v bad (Or.inl v1030) (Or.inr v1031) (Or.inl rfl) v1033
  · exact check v bad (Or.inl v1130) (Or.inr v1131) (Or.inr (Or.inl rfl)) v1133

end
end ColoringNominal


namespace ColoringShort
open Finset ColoringHigh ColoringPin ColoringNominal ColoringTerminalPlane ColoringDiff
noncomputable section
variable {z j E T X Y p q r k l h : ℝ}

lemma counts {n : ℕ} (R S U : Finset (Fin n)) (z : ℝ) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (U.card:ℝ)*z
    let p := ((solo R S U).card:ℝ)*z
    let q := ((solo S R U).card:ℝ)*z
    let r := ((solo U R S).card:ℝ)*z
    let k := ((U ∩ S).card:ℝ)*z
    let l := ((U ∩ R).card:ℝ)*z
    let h := ((core R S U).card:ℝ)*z
    p-q = s-t+k-l ∧ r = u-k-l+h ∧
    (0 ≤ z → h ≤ k ∧ h ≤ l) := by
  intro s t u p q r k l h
  have split (A B C : Finset (Fin n)) (u : A ∪ B = C) (d : Disjoint A B) :
      (A.card:ℝ)*z + (B.card:ℝ)*z = (C.card:ℝ)*z := by
    rw [← u,card_union_of_disjoint d,Nat.cast_add,add_mul]
  have f (A B : Finset (Fin n)) :
      ((solo A B U).card:ℝ)*z + ((pair U A B).card:ℝ)*z +
        ((U ∩ A).card:ℝ)*z = (A.card:ℝ)*z := by
    rw [split _ _ (A \ U) (by ext i; simp [solo,pair]; tauto)
      (by simp [disjoint_left,solo,pair]; tauto)]
    exact split _ _ _ (by ext i; simp; tauto) (by simp [disjoint_left]; tauto)
  have b := f S R
  rw [show pair U S R = pair U R S by rw [pair,pair,inter_comm S R]] at b
  have a := split (solo U R S) (pair S U R) (U \ S)
    (by ext i; simp [solo,pair]; tauto) (by simp [disjoint_left,solo,pair]; tauto)
  have c := split (U \ S) (U ∩ S) U (by ext i; simp; tauto)
    (by simp [disjoint_left]; tauto)
  have d := split (pair S U R) (core R S U) (U ∩ R)
    (by ext i; simp [core,pair]; tauto) (by simp [disjoint_left,core,pair]; tauto)
  dsimp only [p,q,r,s,t,u,k,l,h]
  refine ⟨by linarith only [b,f R S],by linarith only [a,c,d],fun zn => ⟨?_,?_⟩⟩
  all_goals
    apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card _)) zn
    intro i
    simp only [core,mem_inter]
    tauto


lemma skew (v : Frame z E j X (3*z) T)
    (lt : X < 3*z) (gu : grid z (j+1-T)) :
    X=2*z ∧ j=0 ∧ T=1-3*z ∧ 3/16 < z ∧ 5*z < 1 := by
  have zp := v.zp
  have x : X = 2*z := by linarith only [v.x2,jump zp v.yg v.xg lt]
  have eq : j = 0 := by linarith only [v.xj,x,v.jn]
  have lb : 1 < 6*z := (mul_lt_mul_iff_left₀ zp).mp
    (by linarith only [v.xb,x] : 1*z < 6*z*z)
  have a : T = 1-3*z := by
    by_contra! h
    have a := jump zp gu v.yg (by rcases h.lt_or_gt with h|h <;> linarith only [eq,h,v.tu])
    linarith only [eq,a,v.gp,lb]
  refine ⟨x,eq,a,?_,by linarith only [a,v.gp]⟩
  have low := v.low
  rw [a,x] at low
  linarith only [low,sq_nonneg (z-3/16)]

lemma skew_top {d : ℝ} (v : Limit z E 0 (2*z) (3*z) (1-3*z) d)
    (zu : 5*z < 1) (bill : z^2 < (1-z)*d) : False := by
  linarith only [v.dw,bill,mul_nonneg (show 0 ≤ 1-5*z by linarith only [zu])
    (show 0 ≤ 1-2*z by linarith only [zu])]

lemma skew_bottom (v : Frame z E 0 (2*z) (3*z) (1-3*z))
    (lo : 3/16 < z) (zu : 5*z < 1)
    (pg : grid z p) (qg : grid z q) (rg : grid z r)
    (balance : q+r = p+4*z) (bad : fail z (2*z) (3*z) (3*z) E p q r) : False := by
  have zp := v.zp
  have pn := pg.nonneg zp
  have qn := qg.nonneg zp
  have rn := rg.nonneg zp
  obtain ⟨P,Q,V,pP,qQ,rV,sm,p0,_,_,neg⟩ := bad
  have a : p = 0 := by
    rcases pn.eq_or_lt with h|h
    · exact h.symm
    have l := jump zp pg (show grid z 0 from ⟨0,by simp⟩) h
    linarith only [balance,pP,qQ,rV,sm,l,lo]
  have e := p0 a
  have b : 4*z ≤ Q+V := by linarith only [balance,qQ,rV,a]
  have c : 0 ≤ 36*z^3-51*z^2+14*z-1 := by
    have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show (0:ℝ) ≤ 3/16 by norm_num) lo.le 2) zp.le
    linarith only [l,lo,zu,mul_nonneg (sub_nonneg.mpr lo.le)
      (show 0 ≤ 1-5*z by linarith only [zu])]
  rw [e,a] at neg
  unfold slack at neg
  have a₁ : 0 ≤ (1-Q)*(Q-q) := mul_nonneg
    (by linarith only [sm,e,rn,rV]) (sub_nonneg.mpr qQ)
  have a₂ : 0 ≤ (1-V)*(V-r) := mul_nonneg
    (by linarith only [sm,e,qn,qQ]) (sub_nonneg.mpr rV)
  linarith only [neg,mul_nonneg zp.le (add_nonneg a₁ a₂),
    sq_nonneg (Q-2*z),sq_nonneg (V-2*z),
    mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 6*z-1+E by linarith only [lo,v.en]),
    mul_nonneg (show 0 ≤ 3-4*z by linarith only [zu]) (sub_nonneg.mpr v.left),
    mul_nonneg (show 0 ≤ 1-2*z by linarith only [zu]) c]
end
end ColoringShort



namespace ColoringShort
open Finset ColoringHigh ColoringPin ColoringNominal ColoringTerminalPlane ColoringDiff
noncomputable section
variable {z j E T X Y p q r k l h g V : ℝ}

lemma short_order (v : Common z g E) (pg : grid z p) (qg : grid z q)
    (vg : grid z V) (vp : 0 < V) (vu : V ≤ 3*z) (pq : q ≤ p) (close : p ≤ q+z)
    (bad : fail z (3*z) (3*z) (1-(2*z+g)) E p q (1-5*z-g+V)) : False := by
  obtain ⟨i,rfl⟩ := pg
  obtain ⟨j,rfl⟩ := qg
  obtain ⟨w,rfl⟩ := vg
  rw [show 1-5*z-g+(w:ℝ)*z = 1-(5-(w:ℝ))*z-g by ring] at bad
  have wp : (0:ℝ) < w := pos_of_mul_pos_left vp v.zp.le
  have wu : (w:ℝ) ≤ 3 := (mul_le_mul_iff_left₀ v.zp).mp vu
  have ord : (j:ℝ) ≤ i := (mul_le_mul_iff_left₀ v.zp).mp pq
  have cl : (i:ℝ) ≤ (j:ℝ)+1 := (mul_le_mul_iff_left₀ v.zp).mp
    (by linarith only [close])
  exact short v bad (by exact_mod_cast wp) (by exact_mod_cast wu)
    (by exact_mod_cast ord) (by exact_mod_cast cl)

lemma three (v : Frame z E j (3*z) (3*z) T) (pg : grid z p) (qg : grid z q)
    (kg : grid z k) (lg : grid z l) (hg : grid z h)
    (kb : k = j ∨ k = j+z) (lb : l = j ∨ l = j+z) (hk : h ≤ k)
    (balance : p-q = k-l) (solo : r = j+1-T-k-l+h)
    (bad : fail z (3*z) (3*z) (1-T) (E+j) p q r) :
    k=j+z ∧ l=j+z ∧ h=0 ∧ j+z=3*z-z := by
  have zp := v.zp
  have a : j ≤ k ∧ k ≤ j+z := by rcases kb with a|a <;> constructor <;> linarith only [a,zp]
  have b : j ≤ l ∧ l ≤ j+z := by rcases lb with b|b <;> constructor <;> linarith only [b,zp]
  have hn := hg.nonneg zp
  have bound : k+l ≤ j+3*z := by linarith only [v.xj,a.2,b.2]
  rcases le_or_gt (j+3*z-(k+l)+h) 0 with zero|pos
  · exact ⟨by linarith only [v.xj,a.2,b.2,zero,hn],
      by linarith only [v.xj,a.2,b.2,zero,hn],
      by linarith only [bound,zero,hn],by linarith only [v.xj,a.2,b.2,zero,hn]⟩
  let g := T-2*z
  have co : Common z g (E+j) := by
    unfold g
    exact ⟨zp,by linarith only [v.gp],by linarith only [v.gz],
      by linarith only [v.tu],by linarith only [v.left],by linarith only [v.right]⟩
  have vg := (cutGrid zp (v.jg.add v.yg) (kg.add lg) bound).add hg
  have vu : j+3*z-(k+l)+h ≤ 3*z := by linarith only [hk,b.1]
  rw [show r = 1-5*z-g+(j+3*z-(k+l)+h) by unfold g; linarith only [solo],
    show 1-T = 1-(2*z+g) by unfold g; ring] at bad
  exfalso
  rcases le_total q p with ord|ord
  · exact short_order co pg qg vg pos vu ord (by linarith only [a.2,b.1,balance]) bad
  exact short_order co qg pg vg pos vu ord (by linarith only [a.1,b.2,balance]) (swap bad)

end
end ColoringShort



namespace ColoringShort
noncomputable section
open Finset ColoringHigh ColoringPin ColoringNominal ColoringTerminalPlane ColoringDiff ColoringProjection
variable {n : ℕ} {F : Finset (Finset (Fin n))} {R S U : Finset (Fin n)}
variable {z E s t u j T X Y a b h p q v r : ℝ}

lemma two_or_three (zp : 0 < z) (g : grid z Y) (lo : 2*z ≤ Y) (hi : Y < 4*z) :
    Y=2*z ∨ Y=3*z := by
  have g₂ : grid z (2*z) := ⟨2,by norm_num⟩
  have g₄ : grid z (4*z) := ⟨4,by norm_num⟩
  rcases lo.eq_or_lt with eq|lt
  · exact Or.inl eq.symm
  exact Or.inr (by linarith only [jump zp g g₂ lt,jump zp g₄ g hi])

lemma disjoint (f : Frame z E j Y Y T)
    (pg : grid z p) (qg : grid z q) (vg : grid z v)
    (solo : 1-T ≤ v)
    (bad : fail z Y Y (1-T) (E+j) p q v) : False := by
  obtain ⟨P,Q,V,pp,qq,vv,tot,_,_,_,neg⟩ := bad
  have pn := (pg.nonneg f.zp).trans pp
  have qn := (qg.nonneg f.zp).trans qq
  have vn := (vg.nonneg f.zp).trans vv
  have a := mul_nonneg (show 0 ≤ 1-P by linarith only [tot,qn,vn]) (sub_nonneg.mpr pp)
  have b := mul_nonneg (show 0 ≤ 1-Q by linarith only [tot,pn,vn]) (sub_nonneg.mpr qq)
  have c := mul_nonneg (show 0 ≤ 1-V by linarith only [tot,pn,qn]) (sub_nonneg.mpr vv)
  unfold slack at neg
  have wn : 0 ≤ 1-V-P-Q := by linarith only [tot]
  have loss : 0 ≤ Y*(1-Y)-T/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr f.gz.le) (sub_nonneg.mpr f.yl.le),
      mul_nonneg f.xn.le (sub_nonneg.mpr f.tu)]
  have w := pow_le_pow_left₀ f.xn.le
    (show Y ≤ Y+T-(1-V) by linarith only [solo,vv]) 2
  linarith only [neg,mul_nonneg f.zp.le (add_nonneg (add_nonneg a b) c),w,
    sq_nonneg (P-Q),mul_nonneg f.tp.le loss,
    mul_nonneg (show 0 ≤ 1-V by linarith only [tot,pn,qn]) (mul_nonneg pn qn),
    mul_nonneg wn (mul_nonneg (mul_nonneg f.xn.le f.tp.le)
      (show 0 ≤ 2-Y by linarith only [f.yl])),
    mul_nonneg (show 0 ≤ 3-P-Q-V by linarith only [tot]) (sub_nonneg.mpr f.left)]

lemma failure 
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (small : r < z)
    (rs : (R.card:ℝ)*z = s) (st : (S.card:ℝ)*z = t)
    (ut : (U.card:ℝ)*z = u)
    (sz : 2*z ≤ s) (le : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (f₁ : (1-t)*(1-u) ≤ s) (test : tests z E s t u) :
    fail z (s-j) (t-j) (1-(1-u+j)) (E+j) (((solo R S U).card:ℝ)*z)
      (((solo S R U).card:ℝ)*z) (((solo U R S).card:ℝ)*z) := by
  rw [show 1-(1-u+j)=u-j by ring]
  apply shift
  subst s t u
  obtain ⟨P,Q,V,pp,qq,vv,tot,pp₀,qq₀,vv₀,neg⟩ :=
    coloring_profile_projection_credit hr zp bd small sz le tu ul f₁ test
  refine ⟨P,Q,V,pp,qq,vv,tot,pp₀,qq₀,vv₀,?_⟩
  unfold slack
  linarith only [neg]


lemma equal_two (f : Frame z E j (2*z) (2*z) T)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) r)
    (bd : Budget z F E) (small : r < z)
    (rs : (R.card:ℝ)*z = j+2*z) (st : (S.card:ℝ)*z = j+2*z)
    (ut : (U.card:ℝ)*z = j+1-T)
    (kb : ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z)
    (lb : ((U ∩ R).card:ℝ)*z = j ∨ ((U ∩ R).card:ℝ)*z = j+z)
    (bad : fail z (2*z) (2*z) (1-T) (E+j) (((solo R S U).card:ℝ)*z)
      (((solo S R U).card:ℝ)*z) (((solo U R S).card:ℝ)*z)) : False := by
  have zp := f.zp
  obtain ⟨d,v⟩ := ColoringPin.limit f
  have wrap : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (r/z*z) := by
    rwa [div_mul_cancel₀ _ zp.ne']
  have qp := div_pos hr.1 zp
  have qu := (div_lt_one zp).mpr small
  rcases kb with k|k
  · rcases lb with l|l
    · apply disjoint f ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ _ bad
      have hh : 0 ≤ ((core R S U).card:ℝ)*z := by positivity
      linarith only [(counts R S U z).2.1,ut,k,l,hh,f.xj]
    rw [Finset.insert_comm S R] at wrap
    exact noTwo v wrap qp qu bd st rs ut l rfl
  exact noTwo v wrap qp qu bd rs st ut k rfl

lemma unequal (f : Frame z E j X (3*z) T) (lt : X < 3*z)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) r)
    (bd : Budget z F E) (small : r < z)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+3*z)
    (ut : (U.card:ℝ)*z = j+1-T)
    (kb : ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z)
    (bad : fail z X (3*z) (1-T) (E+j) (((solo R S U).card:ℝ)*z)
      (((solo S R U).card:ℝ)*z) (((solo U R S).card:ℝ)*z)) : False := by
  obtain ⟨rfl,rfl,rfl,lo,hi⟩ := skew f lt ⟨U.card,ut.symm⟩
  have zp := f.zp
  rcases kb with k|k
  · rw [show 1-(1-3*z)=3*z by ring,add_zero] at bad
    apply skew_bottom f lo hi ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ _ bad
    obtain ⟨a,b,c⟩ := counts R S U z
    have hh : 0 ≤ ((core R S U).card:ℝ)*z := by positivity
    linarith only [a,b,(c zp.le).1,hh,k,rs,st,ut]
  obtain ⟨d,v⟩ := ColoringPin.limit f
  have wrap : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (r/z*z) := by
    rwa [div_mul_cancel₀ _ zp.ne']
  exact skew_top v hi (charged v wrap (div_pos hr.1 zp) ((div_lt_one zp).mpr small)
    bd rs st ut k)


lemma narrow (f : Frame z E j X Y T) (hi : Y < 4*z)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) r)
    (bd : Budget z F E) (small : r < z)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : (U.card:ℝ)*z = j+1-T)
    (kb : ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z)
    (lb : X = Y → ((U ∩ R).card:ℝ)*z = j ∨ ((U ∩ R).card:ℝ)*z = j+z)
    (bad : fail z X Y (1-T) (E+j) (((solo R S U).card:ℝ)*z)
      (((solo S R U).card:ℝ)*z) (((solo U R S).card:ℝ)*z)) : False := by
  rcases two_or_three f.zp f.yg f.yz hi with eq|eq
  · have x : X = Y := by linarith only [f.x2,f.xy,eq]
    have kl := lb x
    rw [x,eq] at f rs bad
    rw [eq] at st
    exact equal_two f hr bd small rs st ut kb kl bad
  rw [eq] at f st bad lb
  rcases f.xy.eq_or_lt with x|x
  · have kl := lb x
    rw [x] at f rs bad
    obtain ⟨a,b,c⟩ := counts R S U z
    rw [rs,st] at a
    rw [ut] at b
    obtain ⟨us,ur,none,jj⟩ := three f ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
      kb kl (c f.zp.le).1 (by linarith only [a]) b bad
    exact ColoringResidualK.equal_rows f hr bd small rs st ut us ur none jj (Or.inr rfl)
  exact unequal f x hr bd small rs st ut kb bad

end
end ColoringShort

open Finset ColoringProjection ColoringDiff ColoringHigh in
set_option maxHeartbeats 1400000 in
theorem coloring_profile_projection_reversed {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r j : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (gj : grid z j) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → tests z E s t u →
    j+z ≤ s → 1-z < (1-t+j)+(1-u+j) → (1-t+j)+(1-u+j) < 1 →
    1-s+j+(1-t+j)*(1-u+j) < 1-z →
    1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) → z ≤ r := by
  intro s t u sz st tu ul test sj tl th gap edge
  rcases le_or_gt (4*z) (t-j) with big|small
  · exact coloring_profile_projection_wide hr zp bd gj sz st tu ul test sj tl th gap edge big
  by_contra! lt
  have en := (quad zp bd (q := 1) zero_lt_one le_rfl).1
  have f := ColoringPin.frame zp en ⟨R.card,rfl⟩ ⟨S.card,rfl⟩ st tu ul test gj sj tl th gap edge
  have f₁ : (1-t)*(1-u) ≤ s := by
    have jn := gj.nonneg zp
    linarith only [gap,jn,mul_nonneg (sub_nonneg.mpr (tu.trans_lt ul).le) jn,
      mul_nonneg (sub_nonneg.mpr ul.le) jn,sq_nonneg j,zp]
  have bad := ColoringShort.failure (j:=j) hr zp bd lt rfl rfl rfl sz st tu ul f₁ test
  have kb := coloring_profile_projection_intersection hr zp bd lt gj st tu ul test sj tl th gap edge
  refine ColoringShort.narrow f small hr bd lt (show s = j+(s-j) by ring)
    (show t = j+(t-j) by ring) (show u = j+1-(1-u+j) by ring) kb ?_ bad
  intro eq'
  have eq : s = t := by linarith only [eq']
  have hr' : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert R (insert S F)))) r := by
    rw [Finset.insert_comm R S]
    exact hr
  have test' : tests z E t s u := by rw [eq] at test ⊢; exact test
  have tl' : 1-z < (1-s+j)+(1-u+j) := by rwa [eq]
  have th' : (1-s+j)+(1-u+j) < 1 := by rwa [eq]
  have gap' : 1-t+j+(1-s+j)*(1-u+j) < 1-z := by rw [eq] at gap ⊢; exact gap
  have edge' : 1 < 1-t+(j+z)+(1-s+(j+z))*(1-u+(j+z)) := by
    rw [eq] at edge ⊢; exact edge
  exact coloring_profile_projection_intersection hr' zp bd lt gj eq.ge (st.trans tu)
    ul test' (sj.trans st) tl' th' gap' edge'
