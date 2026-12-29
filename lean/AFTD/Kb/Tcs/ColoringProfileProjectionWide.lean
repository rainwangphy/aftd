import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionIntersection
import AFTD.Kb.Tcs.ColoringProfileProjectionPlanes
import AFTD.Kb.Tcs.ColoringProfileProjectionExposed
import AFTD.Kb.Tcs.ColoringProfileProjectionSharpScale
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionLower

/-!
# coloring_profile_projection_wide

Topic: information   Node: 0810bddd38dc

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Keep the adjacent grid tests at j and j+z and the actual intersection at the second insertion. Apply the projected cubic planes, then use the guaranteed clique in the first row to strengthen the charge and demotion inequalities on the remaining configuration.

Take a ColoringProjection.Budget E at positive z for a finite row family F. Append rows R,S,T and denote the radius of the resulting covered graph by r. Write s,t,u for z times their respective sizes and assume 2z≤s≤t≤u<1. For all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤t assume E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). Suppose some nonnegative integer multiple j of z satisfies j+z≤s. Write x=1−s+j, y=1−t+j and w=1−u+j. Assume 1−z<y+w<1, x+yw<1−z and x+z+(y+z)(w+z)>1. If t−j≥4z then z≤r.
-/

namespace ColoringPin
open Finset ColoringProjection ColoringHigh
noncomputable section

structure Frame (z E j X Y T : ℝ) : Prop where
  zp : 0 < z
  en : 0 ≤ E
  jg : grid z j
  xg : grid z X
  yg : grid z Y
  zx : z ≤ X
  xy : X ≤ Y
  tu : Y+T ≤ 1
  jt : j < T
  gp : Y-z < T
  gz : T < Y
  low : z < X-(1-Y)*T
  high : X-(1-Y)*T < 2*z+z*(T-Y+z)
  left : E+j ≤ (1-X)*(1-Y)*T
  right : E+j+z ≤ (1-X+z)*(1-Y+z)*(T+z)

variable {z E j X Y T d : ℝ}
lemma cutGrid {a b : ℝ} (zp : 0 < z) (ga : grid z a) (gb : grid z b) (ba : b ≤ a) :
    grid z (a-b) := by
  obtain ⟨m,rfl⟩ := ga
  obtain ⟨n,rfl⟩ := gb
  have nm : n ≤ m := Nat.cast_le (α := ℝ) |>.mp ((mul_le_mul_iff_left₀ zp).mp ba)
  exact ⟨m-n,by rw [Nat.cast_sub nm,sub_mul]⟩

lemma jump {a b : ℝ} (zp : 0 < z) (ga : grid z a) (gb : grid z b) (ba : b < a) :
    b+z ≤ a := by
  obtain ⟨m,rfl⟩ := ga
  obtain ⟨n,rfl⟩ := gb
  have nm : n < m := Nat.cast_lt (α := ℝ) |>.mp ((mul_lt_mul_iff_left₀ zp).mp ba)
  have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m from nm)
  linarith only [mul_le_mul_of_nonneg_right h' zp.le]

lemma frame {s t u : ℝ} (zp : 0 < z) (en : 0 ≤ E)
    (gs : grid z s) (gt : grid z t)
    (st : s ≤ t) (tu : t ≤ u) (ul : u < 1) (test : tests z E s t u)
    (gj : grid z j) (js : j+z ≤ s)
    (gp : 1-z < (1-t+j)+(1-u+j)) (gz : (1-t+j)+(1-u+j) < 1)
    (low : 1-s+j+(1-t+j)*(1-u+j) < 1-z)
    (high : 1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z))) :
    Frame z E j (s-j) (t-j) (1-u+j) := by
  have a : j ≤ s := by linarith only [js,zp]
  have k := gj.add (show grid z z from ⟨1,by simp⟩)
  have f := test j j gj gj le_rfl a (a.trans st) (a.trans (st.trans tu))
  have g := test _ _ k k le_rfl js (js.trans st) (js.trans (st.trans tu))
  unfold chain at f g
  refine ⟨zp,en,gj,cutGrid zp gs gj a,cutGrid zp gt gj (a.trans st),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith only [js,st,tu,ul,gp,gz,low,high,f,g]

namespace Frame
variable (v : Frame z E j X Y T)
include v

lemma jn : 0 ≤ j := v.jg.nonneg v.zp
lemma tp : 0 < T := v.jn.trans_lt v.jt
lemma yl : Y < 1 := by linarith only [v.tp,v.tu]
lemma xn : 0 < X := v.zp.trans_le v.zx
lemma xj : j+2*z ≤ X := by
  have e : E+j < X-z := by
    linarith only [v.left,v.low,mul_nonneg v.xn.le
      (mul_nonneg (sub_nonneg.mpr v.yl.le) v.tp.le)]
  have g := v.jg.add (show grid z z from ⟨1,by simp⟩)
  linarith only [jump v.zp v.xg g (by linarith only [e,v.en])]
lemma x2 : 2*z ≤ X := by linarith only [v.jn,v.xj]
lemma yz : 2*z ≤ Y := v.x2.trans v.xy
lemma zl : 3*z < 1 := by linarith only [v.yz,v.gp,v.tu]
lemma xb : Y-X < Y*(Y-z) := by
  linarith only [v.low,mul_pos (sub_pos.mpr v.yl) (sub_pos.mpr v.gp)]
lemma xsmall (h : Y*(Y-z) ≤ z) : X = Y := by
  rcases v.xy.eq_or_lt with a|a
  · exact a
  linarith only [v.xb,h,jump v.zp v.yg v.xg a]

end Frame

def cash (z j Y T d : ℝ) := (1-Y)*T-j+z*d

structure Limit (z E j X Y T d : ℝ) : Prop extends Frame z E j X Y T where
  dp : 0 < d
  dg : d ≤ T-Y+z
  db : (2-Y-(Y-z))*d ≤ Y*(Y-z)
  dw : d*(1-X+z) ≤ X-(1-Y)*T-z
  gamma₁ : 0 ≤ X-(1-Y)*T-z-z*d
  gamma₂ : X-(1-Y)*T-z-z*d ≤ z
  atRight : E+j+z ≤ (1-X+z)*((1-Y)*T+z*d+z)

lemma limit (f : Frame z E j X Y T) : ∃ d : ℝ, Limit z E j X Y T d := by
  let g := T-Y+z
  let w := (X-(1-Y)*T-z)/(1-X+z)
  let d := min g w
  have pp : 0 < 1-X+z := by linarith only [f.xy,f.yl,f.zp]
  have gp : 0 < g := by unfold g; linarith only [f.gp]
  have wp : 0 < w := div_pos (sub_pos.mpr f.low) pp
  have dp : 0 < d := lt_min gp wp
  have dg : d ≤ g := min_le_left _ _
  have dw : d ≤ w := min_le_right _ _
  have h := (le_div_iff₀ pp).mp dw
  have bound : (2-Y-(Y-z))*d ≤ Y*(Y-z) := by
    have c := mul_le_mul_of_nonneg_left dg (sub_nonneg.mpr f.yl.le)
    unfold g at c
    linarith only [h,c,f.xy,mul_nonneg (sub_nonneg.mpr f.xy) dp.le]
  have γ : 0 ≤ X-(1-Y)*T-z-z*d := by
    linarith only [h,mul_nonneg dp.le (show 0 ≤ 1-X by linarith only [f.xy,f.yl])]
  refine ⟨d,f,dp,dg,bound,h,γ,?_,?_⟩
  · rcases min_choice g w with a|a
    · change d = g at a
      rw [a]; unfold g; linarith only [f.high]
    change d = w at a
    have e : d*(1-X+z) = X-(1-Y)*T-z := by rw [a]; exact div_mul_cancel₀ _ pp.ne'
    have dz : d < z := by unfold g at dg; linarith only [dg,f.gz]
    linarith only [e,dz,mul_pos dp f.xn]
  · rcases min_choice g w with a|a
    · change d = g at a
      rw [a]; unfold g; linarith only [f.right]
    change d = w at a
    have e : d*(1-X+z) = X-(1-Y)*T-z := by rw [a]; exact div_mul_cancel₀ _ pp.ne'
    linarith only [congrArg (fun x : ℝ => z*x) e,f.left]

namespace Limit
variable (v : Limit z E j X Y T d)
include v

lemma dz : d < z := by linarith only [v.dg,v.gz]
lemma bg : z ≤ Y-z := by linarith only [v.toFrame.yz]
lemma lj : z < T-j := by
  linarith only [v.toFrame.xj,v.xy,v.gp]
lemma lower : 0 < cash z j Y T d := by
  have e : E+j ≤ (1-X)*(1-Y)*T := v.left
  unfold cash
  linarith only [e,v.en,mul_pos v.zp v.dp,
    mul_nonneg v.toFrame.xn.le (mul_nonneg (sub_nonneg.mpr v.toFrame.yl.le) v.toFrame.tp.le)]
lemma upper : cash z j Y T d < T-j := by
  unfold cash
  have dt : d ≤ T := by linarith only [v.dg,v.toFrame.yz,v.zp]
  linarith only [mul_lt_mul_of_pos_right (show z < Y by linarith only [v.zp,v.toFrame.yz])
    v.dp,mul_le_mul_of_nonneg_left dt (v.zp.le.trans (v.zx.trans v.xy))]
lemma gridLower {k : ℝ} (gk : grid z k) :
    E+k ≤ (1-(j+X)+k)*(cash z j Y T d+k) := by
  rcases le_or_gt k j with h|h
  · have nonneg : 0 ≤ (1-X)+(1-Y)*T+z*d-1 → False := by
      intro a; linarith only [a,v.gamma₁,v.zp]
    have t := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (not_le.mp nonneg).le
    unfold cash
    linarith only [v.left,t,sq_nonneg (k-j),mul_nonneg (show 0 ≤ 1-X by
      linarith only [v.xy,v.toFrame.yl]) (mul_pos v.zp v.dp).le]
  have hi := jump v.zp gk v.jg h
  have p := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤
    1-X+(k-j)+(1-Y)*T+z*d+z-1 by linarith only [hi,v.gamma₂])
  unfold cash
  linarith only [p,v.atRight]

lemma allows {m : ℕ} (eq : (m:ℝ)*z = j+X) :
    Allows z E (cash z j Y T d) m := by
  have lt : j+X < 1 := by linarith only [v.xy,v.jt,v.tu]
  refine ⟨by linarith only [eq,lt],by linarith only [eq,v.upper,v.tu,v.xy],?_,?_⟩
  · unfold cash
    linarith only [eq,v.gamma₁,v.toFrame.jn,v.zp]
  intro i _
  rw [eq]
  linarith only [v.gridLower (show grid z ((i:ℝ)*z) from ⟨i,rfl⟩)]
end Limit
end
end ColoringPin

namespace ColoringPin
open Finset ColoringProjection ColoringHigh ColoringDiff
noncomputable section

def spare (q J H x y : ℝ) := q^2*J-H-x-y

structure PaidPair (q z j Y T d H x y C : ℝ) : Prop where
  qp : 0 < q
  qu : q < 1
  xn : 0 ≤ x
  yn : 0 ≤ y
  paid : H+x+y ≤ q^2*cash z j Y T d
  dx : C ≤ (1-q*z)*(q^2*cash z j Y T d-H-x)
  dy : C ≤ (1-q*z)*(q^2*cash z j Y T d-H-y)
  deficit :
    q^2*z*(T-Y+z-d)+q*(1-q)*(T-j) <
      H+C+q*(T+z)*x+(1-q*(Y-z))*y-x*y-q^2*cash z j Y T d

variable {z E j X Y T d q H x y C : ℝ}

namespace PaidPair
variable (v : Limit z E j X Y T d) (b : PaidPair q z j Y T d H x y C)

include b
lemma slack : 0 ≤ spare q (cash z j Y T d) H x y := by unfold spare; linarith only [b.paid]

lemma best :
    C ≤ (1-q*z)*(spare q (cash z j Y T d) H x y+min x y) := by
  unfold spare
  rcases le_total x y with a|a
  · rw [min_eq_left a]; linarith only [b.dy]
  rw [min_eq_right a]; linarith only [b.dx]

include v

lemma eps : 0 < 1-q*z := by linarith only [v.toFrame.zl,v.zp,mul_lt_mul_of_pos_right b.qu v.zp]
lemma room : q*(Y-z) ≤ 1-q*z := by
  linarith only [mul_lt_mul_of_pos_left v.toFrame.yl b.qp,b.qu]

set_option maxHeartbeats 700000 in
lemma slope :
    q^2*z*(T-Y+z-d)+q*(1-q)*(T-j) <
      q*(T-Y+z)*min x y - (min x y)^2 - q*z*spare q (cash z j Y T d) H x y
      -q*(Y-z)*(x-min x y+y-min x y) := by
  have n : 0 ≤ min x y := le_min b.xn b.yn
  have a : (min x y)^2 ≤ x*y := by
    rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) n b.xn
  have c : q*(Y-z) ≤ 1-q*(T+z) := by
    linarith only [mul_le_mul_of_nonneg_left v.tu b.qp.le,b.qu]
  have u := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (min_le_left x y))
  have m := b.best
  unfold spare at m ⊢
  linarith only [b.deficit,a,m,u]

lemma basic :
    q^2*z*(T-Y+z-d)+q*(1-q)*(T-j) <
      q*(T-Y+z)*min x y - (min x y)^2 := by
  have n : 0 ≤ x-min x y+y-min x y := by linarith only [min_le_left x y,min_le_right x y]
  linarith only [b.slope v,mul_nonneg (mul_pos b.qp v.zp).le b.slack,
    mul_nonneg (mul_nonneg b.qp.le (v.zp.le.trans v.bg)) n]

lemma range :
    0 < min x y ∧ x < q*d ∧ y < q*d ∧ 1-z/4 < q := by
  let m := min x y
  let g := T-Y+z
  have rhs : 0 < q*g*m-m^2 := by
    unfold m g
    exact lt_trans (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sq_nonneg q) v.zp.le) (sub_nonneg.mpr v.dg))
      (mul_pos (mul_pos b.qp (sub_pos.mpr b.qu)) (v.zp.trans v.lj))) (b.basic v)
  have mn : 0 ≤ m := le_min b.xn b.yn
  have mp : 0 < m := lt_of_le_of_ne mn (by rintro h; rw [← h] at rhs; linarith only [rhs])
  have mg : m < q*g := by
    apply (mul_lt_mul_iff_left₀ mp).mp
    linarith only [rhs]
  have qz : m < q*z := mg.trans (mul_lt_mul_of_pos_left (show g < z by unfold g; linarith only [v.gz]) b.qp)
  have sav := mul_nonneg (sub_nonneg.mpr qz.le)
    (mul_nonneg b.qp.le (sub_nonneg.mpr v.dg))
  have lag := mul_pos (mul_pos b.qp (sub_pos.mpr b.qu)) (v.zp.trans v.lj)
  have qd : m < q*d := by
    apply (mul_lt_mul_iff_left₀ mp).mp
    unfold m at *
    linarith only [sav,lag,b.basic v]
  have gap : q*(Y-z)*(x-m+y-m) < q*z*(q*d-m) := by
    have t := mul_nonneg (sub_nonneg.mpr qz.le) (sub_nonneg.mpr qd.le)
    unfold m at *
    linarith only [sav,t,lag,b.slope v,mul_nonneg (mul_pos b.qp v.zp).le b.slack]
  have mx : m ≤ x := min_le_left _ _
  have my : m ≤ y := min_le_right _ _
  have h : x-m+y-m < q*d-m := by
    apply (mul_lt_mul_iff_right₀ (mul_pos b.qp v.zp)).mp
    linarith only [gap,mul_nonneg (mul_nonneg b.qp.le (sub_nonneg.mpr v.bg))
      (show 0 ≤ x-m+y-m by linarith only [mx,my])]
  refine ⟨mp,by linarith only [h,my],by linarith only [h,mx],?_⟩
  have a : q*(1-q)*z < (q*z)^2/4 := by
    have de := mul_nonneg (mul_nonneg (sq_nonneg q) v.zp.le) (sub_nonneg.mpr v.dg)
    unfold m at *
    linarith only [b.basic v,sq_nonneg (q*z-2*min x y),de,
      mul_nonneg (mul_nonneg b.qp.le (sub_nonneg.mpr v.gz.le)) mp.le,
      mul_nonneg (mul_nonneg b.qp.le (sub_nonneg.mpr b.qu.le)) (sub_nonneg.mpr v.lj.le)]
  apply (mul_lt_mul_iff_right₀ (mul_pos b.qp v.zp)).mp
  linarith only [a,mul_nonneg (mul_pos b.qp (show 0 < z^2 by have := v.zp; positivity)).le
    (sub_nonneg.mpr b.qu.le)]

lemma pay {P : ℝ} (a : C+P ≤ (1-q*z)*(spare q (cash z j Y T d) H x y+min x y)
        +q*(Y-z)*(x-min x y+y-min x y)) :
    q*z*spare q (cash z j Y T d) H x y + P + q*(1-q)*(T-j) < q^2*d^2/4 := by
  have t : q*(Y-z) ≤ 1-q*(T+z) := by
    linarith only [mul_le_mul_of_nonneg_left v.tu b.qp.le,b.qu]
  have u := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr (min_le_left x y))
  have n : 0 ≤ min x y := le_min b.xn b.yn
  have axy : (min x y)^2 ≤ x*y := by
    rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) n b.xn
  have md : min x y ≤ q*d := (min_le_left _ _).trans (b.range v).2.1.le
  have sav := mul_nonneg (show 0 ≤ q*z-min x y by
    linarith only [md,mul_lt_mul_of_pos_left v.dz b.qp])
    (mul_nonneg b.qp.le (sub_nonneg.mpr v.dg))
  unfold spare at a ⊢
  linarith only [b.deficit,axy,a,u,sav,sq_nonneg (q*d-2*min x y)]

lemma combined {P : ℝ}
    (a : C+P ≤ (1-q*z)*(q^2*cash z j Y T d-H-x))
    (c : C+P ≤ (1-q*z)*(q^2*cash z j Y T d-H-y)) :
    q*z*spare q (cash z j Y T d) H x y + P + q*(1-q)*(T-j) < q^2*d^2/4 := by
  apply b.pay v
  have extra := mul_nonneg (mul_nonneg b.qp.le (v.zp.le.trans v.bg))
    (show 0 ≤ x-min x y+y-min x y by linarith only [min_le_left x y,min_le_right x y])
  refine le_trans ?_ (le_add_of_nonneg_right extra)
  unfold spare
  rcases le_total x y with h|h
  · rw [min_eq_left h]; linarith only [c]
  rw [min_eq_right h]; linarith only [a]

lemma single {P : ℝ}
    (a : C+P ≤ (1-q*z)*(q^2*cash z j Y T d-H-x) ∨
         C+P ≤ (1-q*z)*(q^2*cash z j Y T d-H-y)) :
    q*z*spare q (cash z j Y T d) H x y + q*(Y-z)*P/(1-q*z)
      + q*(1-q)*(T-j) < q^2*d^2/4 := by
  apply b.pay v
  rw [← le_sub_iff_add_le', div_le_iff₀ (b.eps v)]
  have c : C+P ≤ (1-q*z)*(spare q (cash z j Y T d) H x y+
      min x y+(x-min x y+y-min x y)) := by
    unfold spare
    rcases a with a|a
    · linarith only [a,mul_nonneg (b.eps v).le (sub_nonneg.mpr (min_le_left x y))]
    · linarith only [a,mul_nonneg (b.eps v).le (sub_nonneg.mpr (min_le_right x y))]
  have ab := mul_le_mul_of_nonneg_left b.best (sub_nonneg.mpr (b.room v))
  have ac := mul_le_mul_of_nonneg_left c (mul_nonneg b.qp.le (v.zp.le.trans v.bg))
  linarith only [ab,ac]

lemma floor (a : (q*z)^2 ≤ (1-q*z)*x) (c : (q*z)^2 ≤ (1-q*z)*y) :
    z^2 < (1-z)*d := by
  by_contra! bad
  have low : (q*z)^2 ≤ (1-q*z)*min x y := by
    rcases min_choice x y with h|h <;> rw [h] <;> assumption
  have bound : q*(1-q)*(T-j) < q*z*(q*d-min x y) := by
    have g := b.basic v
    have t := mul_nonneg (show 0 ≤ q*z-min x y by
      linarith only [(min_le_left x y),(b.range v).2.1,mul_lt_mul_of_pos_left v.dz b.qp])
      (mul_nonneg b.qp.le (sub_nonneg.mpr v.dg))
    have w := mul_nonneg (show 0 ≤ q*z-min x y by
      linarith only [(min_le_left x y),(b.range v).2.1,mul_lt_mul_of_pos_left v.dz b.qp])
      (show 0 ≤ q*d-min x y by linarith only [min_le_left x y,(b.range v).2.1])
    linarith only [g,t,w]
  have small : 1-q*z > q*d := by
    linarith only [mul_lt_mul_of_pos_right b.qu v.zp,
      mul_lt_mul_of_pos_left v.dz b.qp,v.toFrame.zl,v.zp]
  have u := mul_lt_mul_of_pos_left v.lj (mul_pos b.qp (sub_pos.mpr b.qu))
  have dt : 1-q < q*d-min x y := by
    apply (mul_lt_mul_iff_right₀ (mul_pos b.qp v.zp)).mp
    linarith only [u,bound]
  linarith only [mul_lt_mul_of_pos_left dt (b.eps v),low,mul_le_mul_of_nonneg_left bad
    (sq_nonneg q),mul_pos (sub_pos.mpr b.qu) (sub_pos.mpr small)]

end PaidPair
end
end ColoringPin

namespace ColoringPin
open Finset ColoringProjection ColoringHigh ColoringDiff
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {S R U : Finset (Fin n)}
    {W V : Finset (Fin n) → ℝ} {E z j X Y T d q r : ℝ}

structure StepData (z E t k H x y C L : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  hn : 0 ≤ H
  ks : k ≤ t
  all : H+x+y ≤ E
  dx : C ≤ (1-z)*(E-H-x)
  dy : C ≤ (1-z)*(E-H-y)
  pos : 0 < 1-(t-k+x)
  act : (1-(t-k+x))*L = H+k*(t-k+x)+(1-(t-k+x))*y+C

lemma positive (zp : 0 < z) (zr : Rec F z W) (rv : Rec (insert S F) z V)
    (old : Safe F z E) (small : E < 1-(S.card:ℝ)*z) (A : Finset (Fin n)) : 0 < V A := by
  have pos (G) := (old W zr G).1
  rw [eval_row zr rv pos]
  apply mul_pos _ (pos _)
  have ch := (toQueries zp old univ W zr).2 (A \ S) (A ∩ S)
    (by simp [disjoint_left]; tauto) (subset_univ _)
  have ct := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (inter_subset_right (s₁ := A) (s₂ := S)))) zp.le
  linarith only [ch,ct,small]

set_option maxHeartbeats 1300000 in
lemma readout (zp : 0 < z) (zl : z < 1) (zr : Rec F z W) (rv : Rec (insert S F) z V)
    (old : Safe F z E) (allV : ∀ A, 0 < V A) (U : Finset (Fin n)) :
    let G := univ \ (U ∪ S)
    StepData z E ((S.card:ℝ)*z) (((U ∩ S).card:ℝ)*z)
      (charge F W z G (U ∩ S)) (charge F W z G (S \ U)) (charge F W z G (U \ S))
      (cross F W z G (S \ U) (U \ S)) (charge (insert S F) V z (univ \ U) U) := by
  have ok := old W zr
  have pos (A) := (ok A).1
  let A := univ \ U
  let G := univ \ (U ∪ S)
  let I := U ∩ S
  let D := S \ U
  let O := U \ S
  have au : univ \ A = U := by ext; simp [A]
  have ag : A \ S = G := by ext; simp [A,G]
  have ad : A ∩ S = D := by ext; simp [A,D]; tauto
  have pt := partitions A S
  dsimp only at pt
  rw [ag,au,ad] at pt
  obtain ⟨gd,go,gi,doo,di,io,full,card⟩ := pt
  have mm := projected zp zl zr ok gd doo di io full
  have nn := projected zp zl zr ok go doo.symm io.symm di.symm
    (by rw [full,union_right_comm])
  rw [cross_reverse] at nn
  have paid := (ok G).2
  have sep : Disjoint (I ∪ D) O := disjoint_union_left.mpr ⟨io,doo⟩
  rw [full,split_charge sep,split_charge di.symm] at paid
  have cut : (I.card:ℝ)*z + (D.card:ℝ)*z = (S.card:ℝ)*z := by
    rw [← add_mul,← Nat.cast_add,card]
  have dp : 0 ≤ (D.card:ℝ)*z := mul_nonneg (Nat.cast_nonneg _) zp.le
  have ks : (I.card:ℝ)*z ≤ (S.card:ℝ)*z := by linarith only [cut,dp]
  refine ⟨nonneg_charge zp zr pos G D,nonneg_charge zp zr pos G O,nonneg_charge zp zr pos G I,
    ks,paid,nn,mm,?_,?_⟩
  · have val := eval_row zr rv pos A
    rw [ag,ad] at val
    have pp := allV A
    rw [val] at pp
    have sub : (S.card:ℝ)*z-(I.card:ℝ)*z = (D.card:ℝ)*z := by linarith only [cut]
    rw [sub]
    exact pos_of_mul_pos_left pp (pos G).le
  have ev := eval_queries zr rv pos A (allV A)
  dsimp only at ev
  rw [ag,au,ad] at ev
  have sub : (S.card:ℝ)*z-(I.card:ℝ)*z = (D.card:ℝ)*z := by linarith only [cut]
  rw [sub]
  exact ev

lemma anchor {L : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert U F)) r)
    (rw : Rec F r W) (pos : ∀ A, 0 < W A) (target : L < 1-(U.card:ℝ)*r) :
    L < charge F W r (univ \ U) U := by
  obtain ⟨Z,ev,hZ⟩ := coloring_profile_indep_recurrence (insert U F) r
  have rz : Rec (insert U F) r Z := hZ
  have eq := eval_row rw rz pos univ
  rw [ev,hr.2.1,univ_inter] at eq
  have tight := (mul_eq_zero.mp eq.symm).resolve_right (pos (univ \ U)).ne'
  linarith only [tight,target]

lemma atTop {L H x y C : ℝ} (qp : 0 < q) (qu : q < 1)
    (obs : StepData (q*z) (q^2*cash z j Y T d) (q*(j+Y)) (q*(j+z)) H x y C L)
    (fail : q*(T-j) < L) :
    PaidPair q z j Y T d H x y C := by
  refine ⟨qp,qu,obs.xn,obs.yn,obs.all,obs.dx,obs.dy,?_⟩
  have h := (mul_lt_mul_of_pos_left fail obs.pos).trans_eq obs.act
  unfold cash
  linarith only [h]

set_option maxHeartbeats 1200000 in
lemma extract (v : Limit z E j X Y T d)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (q*z))
    (qp : 0 < q) (qu : q < 1) (bd : Budget z F E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : (U.card:ℝ)*z = j+1-T) (load : ((U ∩ S).card:ℝ)*z = j+z)
    (rW : Rec (insert R F) (q*z) W) :
    let G := univ \ (U ∪ S)
    let F' := insert R F
    PaidPair q z j Y T d
      (charge F' W (q*z) G (U ∩ S)) (charge F' W (q*z) G (S \ U))
      (charge F' W (q*z) G (U \ S)) (cross F' W (q*z) G (S \ U) (U \ S)) := by
  have rp := hr.1
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have a := Budget.add (R := R) bd (v.allows rs)
  have rbd := (quad v.zp a qp qu.le).2
  have safe := safe_budget rp rl rbd
  have small : q^2*cash z j Y T d < 1-(S.card:ℝ)*(q*z) := by
    rw [mul_left_comm (S.card:ℝ) q z,st]
    linarith only [mul_lt_mul_of_pos_left
      (show cash z j Y T d < 1-(j+Y) by linarith only [v.upper,v.tu]) qp,qu,
      mul_lt_mul_of_pos_right qu (mul_pos qp v.lower)]
  obtain ⟨V,_,rr⟩ := coloring_profile_indep_recurrence (insert S (insert R F)) (q*z)
  have rv : Rec (insert S (insert R F)) (q*z) V := rr
  have pos := positive rp rW rv safe small
  have obs := readout rp rl rW rv safe pos U
  dsimp only at obs
  rw [mul_left_comm (S.card:ℝ) q z,mul_left_comm ((U ∩ S).card:ℝ) q z,st,load] at obs
  have lim : q*(T-j) < 1-(U.card:ℝ)*(q*z) := by
    rw [mul_left_comm,ut]
    linarith only [qu]
  exact atTop qp qu obs (anchor hr rv pos lim)

lemma lowerD (v : Limit z E j X Y T d) {H x y C : ℝ}
    (b : PaidPair q z j Y T d H x y C)
    (f₁ : x = 0 ∨ (q*z)^2 ≤ (1-q*z)*x)
    (f₂ : y = 0 ∨ (q*z)^2 ≤ (1-q*z)*y) : z^2 < (1-z)*d := by
  have h := (b.range v).1
  have hx := h.trans_le (min_le_left _ _)
  have hy := h.trans_le (min_le_right _ _)
  exact b.floor v (f₁.resolve_left hx.ne') (f₂.resolve_left hy.ne')

end
end ColoringPin


namespace ColoringClique
noncomputable section
open Finset ColoringProjection
open ColoringScan (N includeN)
open ColoringDiff (mass cost_mass clique_add cross_nn cross_union)

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}
    {G R D I O A B : Finset (Fin n)} {z U V p : ℝ} {x d o : Fin n}

lemma mass_ge (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (G A : Finset (Fin n)) : (A.card:ℝ)*z ≤ mass F W z G A := by
  rw [cost_mass]
  exact le_add_of_nonneg_right (nonneg_charge zp r pos G A)

lemma mass_loss (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (gb : Disjoint G B) (br : B ⊆ R) :
    1-mass F W z G B = W (G ∪ B) / W G := by
  have cl (x : Fin n) (hx : x ∈ B) : B ⊆ N F x := br.trans (includeN hR (br hx))
  rw [clique_add r gb cl,sub_div,div_self (pos G).ne',mul_div_assoc,sum_div]
  rfl

lemma mass_lt (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (gb : Disjoint G B) (br : B ⊆ R) :
    mass F W z G B < 1 :=
  sub_pos.mp ((mass_loss r pos hR gb br).symm ▸ div_pos (pos (G ∪ B)) (pos G) :
    0 < 1-mass F W z G B)

lemma exact_ratio (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (gb : Disjoint G B) (br : B ⊆ R) (hx : x ∈ R) :
    (1-mass F W z G B)*ratio F W (G ∪ B) x = ratio F W G x := by
  have drop : (G ∪ B) \ N F x = G \ N F x := by
    ext y
    have h : y ∈ B → y ∈ N F x := fun hy => includeN hR hx (br hy)
    simp only [mem_sdiff,mem_union]
    tauto
  rw [mass_loss r pos hR gb br,ratio,ratio,drop]
  exact covCancel (pos G) (pos (G ∪ B)) _

lemma row_small (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) : (R.card:ℝ)*z < 1 :=
  (mass_ge zp r pos ∅ R).trans_lt
    (mass_lt r pos hR (disjoint_empty_left _) (Subset.refl R))

lemma hit_ratio (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (G : Finset (Fin n)) (hx : x ∈ R) :
    1/(1-((G ∩ R).card:ℝ)*z) ≤ ratio F W G x := by
  have len : ((G ∩ R).card:ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le).trans_lt
      (row_small zp r pos hR)
  have dis : Disjoint (G \ R) (G ∩ R) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have eq := exact_ratio r pos hR dis inter_subset_right hx
  rw [show (G \ R) ∪ (G ∩ R) = G by ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto] at eq
  apply (div_le_iff₀' (sub_pos.mpr len)).mpr
  have bound := mul_le_mul_of_nonneg_right (mass_ge zp r pos (G \ R) (G ∩ R))
    (covRatioPos F pos G x).le
  linarith only [bound,eq,ratio_ge zp r pos (G \ R) x]

lemma hit_charge (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (G O : Finset (Fin n)) :
    let p := ((G ∩ R).card:ℝ)*z
    let V := ((O ∩ R).card:ℝ)*z
    V*p/(1-p) ≤ charge F W z G O := by
  intro p V
  have len : p < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le).trans_lt
      (row_small zp r pos hR)
  have eq : V*p/(1-p) = z * ∑ _x ∈ O ∩ R, (1/(1-p)-1) := by
    rw [sum_const,nsmul_eq_mul]
    have h := sub_pos.mpr len
    unfold V
    field_simp
    ring
  rw [eq]
  unfold charge
  apply mul_le_mul_of_nonneg_left _ zp.le
  exact le_trans (sum_le_sum (fun x hx => sub_le_sub
    (hit_ratio zp r pos hR G (mem_inter.mp hx).2) le_rfl))
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ =>
      sub_nonneg.mpr (ratio_ge zp r pos G x))

lemma positive_ratio (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (high : 1 < ratio F W G x) : 1/(1-z) ≤ ratio F W G x := by
  have existsR : ∃ R ∈ F, x ∈ R ∧ (G ∩ R).Nonempty := by
    by_contra h
    have eq : G \ N F x = G := by
      ext y
      simp only [mem_sdiff]
      refine ⟨And.left,fun hy => ⟨hy,?_⟩⟩
      intro hyx
      obtain ⟨R,hr,hyR⟩ := mem_biUnion.mp hyx
      obtain ⟨hR,hxR⟩ := mem_filter.mp hr
      exact h ⟨R,hR,hxR,y,mem_inter.mpr ⟨hy,hyR⟩⟩
    rw [ratio,eq,div_self (pos G).ne'] at high
    exact lt_irrefl _ high
  obtain ⟨R,hR,hxR,ne⟩ := existsR
  have len : ((G ∩ R).card:ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) zp.le).trans_lt
      (row_small zp r pos hR)
  have lo : z ≤ ((G ∩ R).card:ℝ)*z := by
    have h : (1:ℝ) ≤ (G ∩ R).card := by exact_mod_cast card_pos.mpr ne
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h zp.le
  exact (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr len)
    (sub_le_sub_left lo 1)).trans (hit_ratio zp r pos hR G hxR)

-- Both query blocks belong to one row. The exact correction is a
-- product of masses, and we can read off the exact demotion increase.
lemma cross_exact (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G : Finset (Fin n)) (hR : R ∈ F) (ar : A ⊆ R) (br : B ⊆ R) :
    cross F W z G A B = mass F W z G A * mass F W z G B := by
  have line (y) (hy : y ∈ B) :
      z * ∑ x ∈ A, covar F W G x y = mass F W z G A * ratio F W G y := by
    rw [mass,mul_assoc,Finset.sum_mul]
    exact congrArg (fun t : ℝ => z*t) (sum_congr rfl fun x hx => by
      rw [covar,if_pos (includeN hR (ar hx) (br hy)),sub_zero])
  rw [cross,sum_congr rfl line,← mul_sum,
    show mass F W z G B = z * ∑ y ∈ B, ratio F W G y from rfl,mul_left_comm]

lemma increment (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (gb : Disjoint G B) (ar : A ⊆ R) (br : B ⊆ R) :
    (1-mass F W z G B)*(charge F W z (G ∪ B) A-charge F W z G A) =
      cross F W z G A B := by
  have eq : (1-mass F W z G B)*mass F W z (G ∪ B) A = mass F W z G A := by
    rw [show mass F W z (G ∪ B) A = z * ∑ x ∈ A, ratio F W (G ∪ B) x from rfl,
      show mass F W z G A = z * ∑ x ∈ A, ratio F W G x from rfl,mul_left_comm,mul_sum]
    exact congrArg (fun t : ℝ => z*t) (sum_congr rfl fun x hx =>
      exact_ratio r pos hR gb br (ar hx))
  rw [cross_exact F W z G hR ar br]
  rw [cost_mass (X := A) (G := G ∪ B),cost_mass (X := A) (G := G)] at eq
  rw [cost_mass (X := A) (G := G)]
  linarith only [eq]

lemma ordinary (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (go : Disjoint G O) (D : Finset (Fin n)) :
    cross F W z G D O ≤ (1-z)*(charge F W z (G ∪ O) D-charge F W z G D) := by
  rw [cross_reverse]
  exact demote zp r pos go

lemma block (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (gb : Disjoint G B) (ar : A ⊆ R) (br : B ⊆ R)
    (un : 0 ≤ U) (vn : 0 ≤ V) (ua : U ≤ mass F W z G A) (vb : V ≤ mass F W z G B) :
    cross F W z G A B + U*V*(V-z)/(1-V) ≤
      (1-z)*(charge F W z (G ∪ B) A-charge F W z G A) := by
  have vp := sub_pos.mpr (vb.trans_lt (mass_lt r pos hR gb br))
  by_cases low : V ≤ z
  · exact le_trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg un vn) (sub_nonpos.mpr low)) vp.le))
      (ordinary zp r pos gb A)
  have inc := increment r pos hR gb ar br
  have nn := sub_nonneg.mpr (charge_mono (G := G) (D := B) (O := A) zp r pos)
  have enough : U*V ≤ cross F W z G A B := by
    rw [cross_exact F W z G hR ar br]
    exact mul_le_mul ua vb vn (un.trans ua)
  let t := charge F W z (G ∪ B) A-charge F W z G A
  have gain : U*V*(V-z)/(1-V) ≤ (V-z)*t := by
    apply (div_le_iff₀ vp).mpr
    have e : U*V ≤ (1-V)*t :=
      (enough.trans inc.ge).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left vb 1) nn)
    linarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (le_of_not_ge low))]
  unfold t at gain
  linarith only [inc,gain,mul_le_mul_of_nonneg_right vb nn]

lemma cross_split (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (z : ℝ) (G D : Finset (Fin n)) (bo : B ⊆ O) :
    cross F W z G D O = cross F W z G D (O \ B) + cross F W z G D B := by
  rw [← cross_union F W z G D disjoint_sdiff_self_left,sdiff_union_of_subset bo]

lemma cross_sub (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (G : Finset (Fin n)) (ad : A ⊆ D) (bo : B ⊆ O) :
    cross F W z G A B ≤ cross F W z G D O := by
  rw [cross_split F W z G D bo,cross_reverse F W z G D B,cross_split F W z G B ad,
    cross_reverse F W z G B A]
  linarith only [cross_nn zp r pos G D (O \ B),cross_nn zp r pos G B (D \ A)]

-- Apply the special estimate to A against B, demoting B first.
-- All the other interactions still admit the ordinary estimate.
lemma extend_block {J : ℝ} (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (go : Disjoint G O) (ad : A ⊆ D) (bo : B ⊆ O)
    (bonus : cross F W z G A B + J ≤ (1-z)*(charge F W z (G ∪ B) A-charge F W z G A)) :
    cross F W z G D O + J ≤ (1-z)*(charge F W z (G ∪ O) D-charge F W z G D) := by
  have gb : Disjoint G B := go.mono_right bo
  have tail : Disjoint (G ∪ B) (O \ B) :=
    disjoint_union_left.mpr ⟨go.mono_right sdiff_subset,disjoint_sdiff_self_right⟩
  have left := ordinary zp r pos gb (D \ A)
  have first : cross F W z G D B + J ≤
      (1-z)*(charge F W z (G ∪ B) D-charge F W z G D) := by
    have split (S : Finset (Fin n)) :
        charge F W z S D = charge F W z S (D \ A) + charge F W z S A := by
      rw [← split_charge disjoint_sdiff_self_left,sdiff_union_of_subset ad]
    rw [cross_reverse F W z G D B,cross_split F W z G B ad,
      cross_reverse F W z G B (D \ A),cross_reverse F W z G B A,split,split]
    linarith only [left,bonus]
  have mono : cross F W z G D (O \ B) ≤ cross F W z (G ∪ B) D (O \ B) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun x _ => (covMonotone zp r pos (G ∪ B) G subset_union_left).2 x y)
      zp.le) zp.le
  have rest := mono.trans (ordinary zp r pos tail D)
  rw [union_assoc,union_sdiff_of_subset bo] at rest
  rw [cross_split F W z G D bo]
  linarith only [first,rest]

lemma retain {J K : ℝ} (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (go : Disjoint G O) (di : Disjoint D I)
    (bonus : cross F W z G D O + J ≤ (1-z)*(charge F W z (G ∪ O) D-charge F W z G D))
    (pay : K ≤ cross F W z G I O) :
    cross F W z G D O + J + K ≤
      (1-z)*(charge F W z (G ∪ O) (D ∪ I)-charge F W z G (D ∪ I)) := by
  rw [split_charge di,split_charge di]
  linarith only [bonus,pay,ordinary zp r pos go I]

-- The two raw demotion estimates used in the adjacent intersection branch.
theorem row_gain (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (hR : R ∈ F) (go : Disjoint G O) (di : Disjoint D I) :
    let U := ((D ∩ R).card:ℝ)*z
    let V := ((O ∩ R).card:ℝ)*z
    let i := ((I ∩ R).card:ℝ)*z
    cross F W z G D O + U*V*(V-z)/(1-V) + i*V ≤
      (1-z)*(charge F W z (G ∪ O) (D ∪ I)-charge F W z G (D ∪ I)) := by
  intro U V i
  have gb : Disjoint G (O ∩ R) := go.mono_right inter_subset_left
  have vn : 0 ≤ V := by unfold V; positivity
  have vb : V ≤ mass F W z G (O ∩ R) := mass_ge zp r pos G _
  have ua : U ≤ mass F W z G (D ∩ R) := mass_ge zp r pos G _
  have pay : i*V ≤ cross F W z G I O := by
    refine le_trans ?_ (cross_sub zp r pos G (inter_subset_left (s₂ := R))
      (inter_subset_left (s₂ := R)))
    rw [cross_exact F W z G hR inter_subset_right inter_subset_right]
    have ih : i ≤ mass F W z G (I ∩ R) := mass_ge zp r pos G _
    exact mul_le_mul ih vb vn ((show 0 ≤ i by unfold i; positivity).trans ih)
  refine retain zp r pos go di ?_ pay
  exact extend_block zp r pos go inter_subset_left inter_subset_left
    (block zp r pos hR gb inter_subset_right inter_subset_right (by unfold U; positivity) vn ua vb)

lemma pair_identity (zp : 0 < z) (small : p+z < 1) :
    z/(1-p)*(z/(1-p))*(z/(1-p)-z)/(1-z/(1-p)) =
      z^3*p/((1-p)^2*(1-(p+z))) := by
  have dp : 0 < 1-p := by linarith only [small,zp]
  have dz : 0 < 1-(p+z) := sub_pos.mpr small
  have eq : 1-z/(1-p) = (1-(p+z))/(1-p) := by
    apply (eq_div_iff dp.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ dp.ne']
    ring
  rw [eq]
  field_simp
  ring

theorem pair_gain (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (go : Disjoint G O) (hd : d ∈ D) (ho : o ∈ O) (conf : o ∈ N F d)
    (small : p+z < 1) (rd : 1/(1-p) ≤ ratio F W G d) (ro : 1/(1-p) ≤ ratio F W G o) :
    cross F W z G D O + z^3*p/((1-p)^2*(1-(p+z))) ≤
      (1-z)*(charge F W z (G ∪ O) D-charge F W z G D) := by
  obtain ⟨R,hr,hoR⟩ := mem_biUnion.mp conf
  obtain ⟨hR,hdR⟩ := mem_filter.mp hr
  have subD : {d} ⊆ D := singleton_subset_iff.mpr hd
  have subO : {o} ⊆ O := singleton_subset_iff.mpr ho
  have dp : 0 < 1-p := by linarith only [small,zp]
  have t := (div_pos zp dp).le
  have single (x : Fin n) (rx : 1/(1-p) ≤ ratio F W G x) :
      z/(1-p) ≤ mass F W z G {x} := by
    rw [mass,sum_singleton]
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left rx zp.le
  rw [← pair_identity zp small]
  exact extend_block zp r pos go subD subO
    (block zp r pos hR (go.mono_right subO) (singleton_subset_iff.mpr hdR)
      (singleton_subset_iff.mpr hoR) t t (single d rd) (single o ro))

theorem pair_retain (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (go : Disjoint G O) (di : Disjoint D I) (hd : d ∈ D) (ho : o ∈ O) (conf : o ∈ N F d)
    (small : p+z < 1) (rd : 1/(1-p) ≤ ratio F W G d) (ro : 1/(1-p) ≤ ratio F W G o) :
    cross F W z G D O + z^3*p/((1-p)^2*(1-(p+z))) ≤
      (1-z)*(charge F W z (G ∪ O) (D ∪ I)-charge F W z G (D ∪ I)) := by
  have lower := pair_gain zp r pos go hd ho conf small rd ro
  simpa only [add_zero] using retain zp r pos go di lower (cross_nn zp r pos G I O)

end
end ColoringClique


namespace ColoringResidualK
open ColoringHigh
noncomputable section

variable {z Y B d q p c : ℝ}

-- The nominal singleton p and the last pair length c partition B = Y-z.
-- The two-row reading bounds the charge from the opposite clique by q*d.
-- The second inequality uses the extra demotion on that entire clique.
lemma read (bp : 0 < B) (bu : B < 1) (zb : z ≤ B)
    (qp : 0 < q) (qu : q < 1) (dp : 0 < d)
    (lim : (2-Y-B)*d ≤ Y*B) (den : 0 < 2-Y-B)
    (cn : 0 ≤ c) (pc : p+c = B)
    (hit : q*B*(q*p)/(1-q*p) < q*d)
    (test : q*B*(q*c*(q*B)*(q*B-q*z)/(1-q*B))/(1-q*z) < q^2*d^2/4) :
    q*(2-B)*p < Y ∧ 4*q^2*c*(B-z)*(2-Y-B)^2 < Y^2*(1-q*B)*(1-q*z) := by
  have qb := mul_lt_mul_of_pos_right qu bp
  have hb : 0 < 1-q*B := by linarith only [bu,qb]
  have hz : 0 < 1-q*z := by linarith only [hb,mul_le_mul_of_nonneg_left zb qp.le]
  have hp : 0 < 1-q*p := by
    linarith only [hb,mul_le_mul_of_nonneg_left (show p ≤ B by linarith only [cn,pc]) qp.le]
  constructor
  · apply (mul_lt_mul_iff_right₀ (mul_pos qp bp)).mp
    linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hit) den,
      mul_le_mul_of_nonneg_left lim (mul_pos qp hp).le]
  have cmp := (div_lt_iff₀ hz).mp test
  rw [← mul_div_assoc] at cmp
  have mm := (div_lt_iff₀ hb).mp cmp
  have rhs := mul_self_le_mul_self (mul_pos den dp).le lim
  apply (mul_lt_mul_iff_right₀ (mul_pos (sq_pos_of_pos qp) (sq_pos_of_pos bp))).mp
  linarith only [mul_lt_mul_of_pos_right mm (sq_pos_of_pos den),
    mul_le_mul_of_nonneg_right rhs (mul_nonneg (sq_nonneg q) (mul_pos hb hz).le)]

lemma wide (zp : 0 < z) (size : 4*z ≤ Y) (yh : Y ≤ 1/6)
    (ql : 1-z/4 < q) (qu : q < 1)
    (pn : 0 ≤ p) (pc : p+c = Y-z)
    (hit : q*(2-(Y-z))*p < Y)
    (bad : 4*q^2*c*(Y-z-z)*(2-Y-(Y-z))^2 < Y^2*(1-q*(Y-z))*(1-q*z)) :
    False := by
  have yp : 0 < Y := by linarith only [zp,size]
  have bp : 0 < Y-z := by linarith only [zp,size]
  have q0 : 49/50 ≤ q := by linarith only [ql,yh,size]
  have qp : 0 < q := by linarith only [q0]
  have q1 : (49/50)*(11/6) ≤ q*(2-(Y-z)) :=
    mul_le_mul q0 (by linarith only [yh,zp]) (by norm_num) qp.le
  have cp : (19/100)*Y ≤ c := by
    linarith only [hit,mul_le_mul_of_nonneg_right q1 pn,pc,size,yp]
  have cn : 0 ≤ c := by linarith only [cp,yp]
  have low : 19/100*Y*(Y/2) ≤ c*(Y-z-z) :=
    mul_le_mul cp (by linarith only [size]) (by linarith only [yp]) cn
  have dsq : (5/3)^2 ≤ (2-Y-(Y-z))^2 := by
    rw [sq,sq]
    exact mul_self_le_mul_self (by norm_num) (by linarith only [yh,zp])
  have qsq : (49/50)^2 ≤ q^2 := by
    rw [sq,sq]
    exact mul_self_le_mul_self (by norm_num) q0
  have m := mul_le_mul qsq dsq (by norm_num) (sq_nonneg q)
  have p1 := mul_le_mul m low (by positivity)
    (mul_nonneg (sq_nonneg q) (sq_nonneg (2-Y-(Y-z))))
  have cap : (1-q*(Y-z))*(1-q*z) ≤ 1 := by
    have h := mul_lt_mul_of_pos_right qu zp
    linarith only [mul_nonneg (mul_pos qp bp).le
      (show 0 ≤ 1-q*z by linarith only [h,size,yh]),mul_pos qp zp]
  linarith only [bad,p1,mul_le_mul_of_nonneg_left cap (sq_nonneg Y),sq_nonneg Y]

lemma short (zp : 0 < z) (zh : z ≤ 1/7)
    (ql : 1-z/4 < q) (gc : grid z c) (pc : p+c = 2*z)
    (hit : q*(2-2*z)*p < 3*z)
    (bad : 4*q^2*c*z*(2-5*z)^2 < (3*z)^2*(1-q*(2*z))*(1-q*z)) :
    False := by
  have q0 : 27/28 ≤ q := by linarith only [ql,zh]
  have qp : 0 < q := by linarith only [q0]
  have q1 : (27/28)*(12/7) ≤ q*(2-2*z) :=
    mul_le_mul q0 (by linarith only [zh]) (by norm_num) qp.le
  have cz : z ≤ c := by
    obtain ⟨m,rfl⟩ := gc
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero,zero_mul,add_zero] at pc
      rw [pc] at hit
      linarith only [hit,mul_le_mul_of_nonneg_right q1 zp.le,zp]
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from h)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 zp.le
  have qsq : 1-z/2 ≤ q^2 := by linarith only [sq_nonneg (q-1),ql]
  have sz := mul_nonneg zp.le (sub_nonneg.mpr zh)
  have nn : 0 ≤ 1-2*z-2*z^2 := by linarith only [zh,sz]
  have cap : (1-q*(2*z))*(1-q*z) ≤ q^2*(1-2*z) := by
    linarith only [mul_le_mul_of_nonneg_right qsq nn,
      mul_lt_mul_of_pos_right ql zp,sz,pow_nonneg zp.le 3,zp]
  have cost : 9*(1-2*z) ≤ 4*(2-5*z)^2 := by
    linarith only [sq_nonneg (z-1/7),zh]
  linarith only [bad,mul_le_mul_of_nonneg_left cap (sq_nonneg (3*z)),
    mul_le_mul_of_nonneg_left cost (mul_nonneg (sq_nonneg q) (sq_nonneg z)),
    mul_le_mul_of_nonneg_right cz
      (mul_nonneg (mul_nonneg (sq_nonneg q) zp.le) (sq_nonneg (2-5*z)))]

theorem eliminate (zp : 0 < z) (bounds : (4*z ≤ Y ∧ Y ≤ 1/6) ∨ (Y = 3*z ∧ z ≤ 1/7))
    (qp : 0 < q) (qu : q < 1) (ql : 1-z/4 < q)
    (dp : 0 < d) (lim : (2-Y-(Y-z))*d ≤ Y*(Y-z))
    (pn : 0 ≤ p) (gc : grid z c) (pc : p+c = Y-z)
    (hit : q*(Y-z)*(q*p)/(1-q*p) < q*d)
    (test : q*(Y-z)*(q*c*(q*(Y-z))*(q*(Y-z)-q*z)/(1-q*(Y-z)))/(1-q*z) < q^2*d^2/4) :
    False := by
  have bh : Y-z < 1 ∧ z ≤ Y-z ∧ 0 < 2-Y-(Y-z) := by
    rcases bounds with ⟨a,b⟩|⟨a,b⟩ <;> exact ⟨by linarith only [a,b,zp],
      by linarith only [a,b,zp],by linarith only [a,b,zp]⟩
  obtain ⟨h,u⟩ := read (zp.trans_le bh.2.1) bh.1 bh.2.1 qp qu dp lim bh.2.2
    (gc.nonneg zp) pc hit test
  rcases bounds with ⟨size,yh⟩|⟨rfl,zh⟩
  · exact wide zp size yh ql qu pn pc h u
  rw [show 3*z-z = 2*z by ring] at pc h u
  rw [show 2*z-z = z by ring,show 2-3*z-2*z = 2-5*z by ring] at u
  exact short zp zh ql gc pc h u

end
end ColoringResidualK

-- Combine with Plane, PlaneK, Pin, Pair, Read and Clique.
namespace ColoringResidualK
noncomputable section
open ColoringPin ColoringDiff ColoringProjection Finset ColoringHigh

variable {z E q j Y T d : ℝ} {n : ℕ} {R S U : Finset (Fin n)}
    {F : Finset (Finset (Fin n))}

lemma partition (A B C : Finset (Fin n)) (z : ℝ) (u : A ∪ B = C) (d : Disjoint A B) :
    (A.card:ℝ)*z + (B.card:ℝ)*z = (C.card:ℝ)*z := by
  rw [← u,card_union_of_disjoint d,Nat.cast_add,add_mul]

lemma partition_classes
    (rs : (R.card:ℝ)*z = j+Y) (ul : ((U ∩ R).card:ℝ)*z = j+z)
    (jj : j+z = Y-z) (none : ((core R S U).card:ℝ)*z = 0) :
    let G := univ \ (U ∪ S)
    let D := S \ U
    let O := U \ S
    let I := U ∩ S
    ((G ∩ R).card:ℝ)*z + ((D ∩ R).card:ℝ)*z = Y-z ∧
    ((O ∩ R).card:ℝ)*z = Y-z ∧ ((I ∩ R).card:ℝ)*z = 0 := by
  intro G D O I
  have ident : I ∩ R = core R S U := by ext i; simp [I,core]; tauto
  have a := partition (G ∩ R) (D ∩ R) (R \ U) z
    (by ext i; simp [G,D]; tauto) (by simp [disjoint_left,G,D]; tauto)
  have b := partition (R \ U) (U ∩ R) R z
    (by ext i; simp; tauto) (by simp [disjoint_left]; tauto)
  have c := partition (O ∩ R) (I ∩ R) (U ∩ R) z
    (by ext i; simp [O,I]; tauto) (by simp [disjoint_left,O,I]; tauto)
  rw [ident,none] at c
  rw [ident,none]
  exact ⟨by linarith only [a,b,rs,ul],by linarith only [c,ul,jj],rfl⟩

set_option maxHeartbeats 1800000 in
lemma impossible (v : Limit z E j Y Y T d)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (q*z))
    (qp : 0 < q) (qu : q < 1) (bd : Budget z F E)
    (rs : (R.card:ℝ)*z = j+Y) (st : (S.card:ℝ)*z = j+Y)
    (ut : (U.card:ℝ)*z = j+1-T) (us : ((U ∩ S).card:ℝ)*z = j+z)
    (ur : ((U ∩ R).card:ℝ)*z = j+z)
    (none : ((core R S U).card:ℝ)*z = 0) (jj : j+z = Y-z)
    (bounds : (4*z ≤ Y ∧ Y ≤ 1/6) ∨ (Y = 3*z ∧ z ≤ 1/7)) :
    False := by
  let G := univ \ (U ∪ S)
  let D := S \ U
  let O := U \ S
  let I := U ∩ S
  let p := ((G ∩ R).card:ℝ)*z
  let c := ((D ∩ R).card:ℝ)*z
  have info := ColoringResidualK.partition_classes rs ur jj none
  obtain ⟨pc,ob,iz⟩ := info
  have rp := hr.1
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have safe := safe_budget rp rl (quad v.zp (Budget.add (R := R) bd (v.allows rs)) qp qu.le).2
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  have pos (A) := (safe W r A).1
  have b := ColoringPin.extract v hr qp qu bd rs st ut us r
  dsimp only at b
  have nc : 0 ≤ p := by unfold p; have := v.zp; positivity
  have gc : grid z c := ⟨_,rfl⟩
  obtain ⟨_,_,yl,ql⟩ := b.range v
  have go : Disjoint G O := by simp [disjoint_left,G,O]; tauto
  have di : Disjoint D I := by simp [disjoint_left,D,I]; tauto
  have hR : R ∈ insert R F := mem_insert_self _ _
  have old := (toQueries rp safe univ W r).2 (G ∪ O) (D ∪ I)
    (by simp [disjoint_left,G,O,D,I]; tauto) (subset_univ _)
  have pr : ((G ∩ R).card:ℝ)*(q*z) = q*p := mul_left_comm _ _ _
  have cr : ((D ∩ R).card:ℝ)*(q*z) = q*c := mul_left_comm _ _ _
  have vr : ((O ∩ R).card:ℝ)*(q*z) = q*(Y-z) := by
    rw [mul_left_comm,show ((O ∩ R).card:ℝ)*z = Y-z from ob]
  have ir : ((I ∩ R).card:ℝ)*(q*z) = 0 := by
    rw [mul_left_comm,show ((I ∩ R).card:ℝ)*z = 0 from iz,mul_zero]
  have hit := ColoringClique.hit_charge rp r pos hR G O
  dsimp only at hit
  rw [pr,vr] at hit
  apply eliminate v.zp bounds qp qu ql v.dp v.db nc gc pc (hit.trans_lt yl)
  have cg := ColoringClique.row_gain rp r pos hR go di
  dsimp only at cg
  rw [cr,vr,ir,zero_mul,add_zero] at cg
  have ce : charge (insert R F) W (q*z) G (D ∪ I) =
      charge (insert R F) W (q*z) G D + charge (insert R F) W (q*z) G I := by
    unfold charge
    rw [sum_union di,mul_add]
  rw [ce] at cg
  have bet := b.single v (P := q*c*(q*(Y-z))*(q*(Y-z)-q*z)/(1-q*(Y-z))) (Or.inl (by
    apply cg.trans
    apply mul_le_mul_of_nonneg_left _ (b.eps v).le
    linarith only [old]))
  have lag := mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qu.le)) (sub_nonneg.mpr v.jt.le)
  have unpaid := mul_nonneg rp.le b.slack
  linarith only [lag,unpaid,bet]


lemma equal_rows {r : ℝ} (h : Frame z E j Y Y T)
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) r)
    (bd : Budget z F E) (small : r < z)
    (rs : (R.card:ℝ)*z = j+Y) (st : (S.card:ℝ)*z = j+Y)
    (ut : (U.card:ℝ)*z = j+1-T) (us : ((U ∩ S).card:ℝ)*z = j+z)
    (ur : ((U ∩ R).card:ℝ)*z = j+z)
    (none : ((core R S U).card:ℝ)*z = 0) (jj : j+z = Y-z)
    (bounds : (4*z ≤ Y ∧ Y ≤ 1/6) ∨ Y = 3*z) :
    False := by
  obtain ⟨d,v⟩ := ColoringPin.limit h
  have wrap : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert U (insert S (insert R F)))) (r/z*z) := by
    rwa [div_mul_cancel₀ _ h.zp.ne']
  apply impossible v wrap (div_pos hr.1 h.zp) ((div_lt_one h.zp).mpr small)
    bd rs st ut us ur none jj
  rcases bounds with big|big
  · exact Or.inl big
  right
  refine ⟨big,?_⟩
  have a : Y/3 ≤ (1-Y)^2*Y := by
    linarith only [big,jj,h.en,h.left,mul_le_mul_of_nonneg_left h.gz.le (sq_nonneg (1-Y))]
  have b := (mul_le_mul_iff_left₀ h.xn).mp (show (1:ℝ)/3*Y ≤ (1-Y)^2*Y by linarith only [a])
  by_contra! above
  have c := mul_self_le_mul_self (sub_nonneg.mpr h.yl.le)
    (show 1-Y ≤ 4/7 by linarith only [big,above])
  linarith only [b,c]

end
end ColoringResidualK

open Finset ColoringProjection ColoringDiff ColoringHigh in
theorem coloring_profile_projection_wide {n : ℕ} {F : Finset (Finset (Fin n))}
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
    1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) →
    4*z ≤ t-j → z ≤ r := by
  intro s t u sz st tu ul test sj tl th gap edge size
  by_contra! small
  have kcap : ((T ∩ S).card:ℝ)*z ≤ j+z := by
    rcases coloring_profile_projection_intersection hr zp bd small gj st tu ul test sj
      tl th gap edge with a|a <;> linarith only [a,zp]
  have lcap : s = t → ((T ∩ R).card:ℝ)*z ≤ j+z := by
    intro eq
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
    rcases coloring_profile_projection_intersection hr' zp bd small gj eq.ge (st.trans tu)
      ul test' (sj.trans st) tl' th' gap' edge' with a|a <;> linarith only [a,zp]
  obtain ⟨eq,low,_,jt,ku,lu,none⟩ := coloring_profile_projection_planes hr zp bd small gj
    sz st tu ul test sj tl th gap edge size kcap lcap
  change s = t at eq
  change t = 2*(j+z) at jt
  have en := (quad zp bd (q := 1) zero_lt_one le_rfl).1
  have fr := ColoringPin.frame zp en ⟨R.card,rfl⟩ ⟨S.card,rfl⟩ st tu ul test gj sj tl th gap edge
  change ColoringPin.Frame z E j (s-j) (t-j) (1-u+j) at fr
  rw [eq] at fr
  exact ColoringResidualK.equal_rows fr hr bd small
    (show s = j+(t-j) by linarith only [eq]) (show t = j+(t-j) by ring)
    (show u = j+1-(1-u+j) by ring) ku lu none (by linarith only [jt]) (Or.inl ⟨size,low.le⟩)
