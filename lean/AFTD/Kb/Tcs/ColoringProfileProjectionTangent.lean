import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_projection_tangent

Topic: information   Node: 20eecc85aba8

Provenance: original. Related work: OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Use only the prefix budget and the final three sizes. Large projected singleton mass is handled by correlated rounding and mixed forward and reverse cuts. On the remaining simplex the cubic deficit is convex. Its exact remainder over a tangent is a convex combination of two nonnegative quadratic forms. Four vertex tests give a single rational certificate. With nominal singleton lengths one can instead use the shifted vertex test in coloring_profile_projection_local_tangent. See tool coloring_terminal_tangent and experiments 90125, 90131, 90183 and 90214.

Let F be a finite set of rows on Fin n with ColoringProjection.Budget z F E at z>0. Append three arbitrary rows R,S,T, and let r satisfy IsGraphIndepRadius for the covered graph of the resulting family. Write s,t,u for their respective cardinalities times z. Assume 2z≤s≤t≤u<1. Suppose that for all nonnegative integer multiples l,k of z with l≤k, l≤s and k≤min(t,u), we have E+l≤(1−s+l)((1−t+k)(1−u+k)−k+l). Suppose also (1−t)(1−u)≤s. Let p,q,v be nonnegative real numbers with sum at most one and set B=2−s−t−u−3E−p²−q²−v²+4pqv. Assume B≥0 and B+(1−s)−(1−t)−(1−u)+E+2p−2qv≥0, along with the two analogous inequalities obtained by permuting the paired coordinates (s,p),(t,q),(u,v). Then z≤r.
-/

namespace ColoringTerminalPlane
noncomputable section

def slack (s t u E P Q R : ℝ) :=
  (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E -
      (1-P^2-Q^2-R^2+2*P*Q*R)

def slope (s t u E p q r : ℝ) := (1-s)-(1-t)-(1-u)+E+2*p-2*q*r
def intercept (s t u E p q r : ℝ) :=
    2-s-t-u-3*E-p^2-q^2-r^2+4*p*q*r
end
end ColoringTerminalPlane
namespace ColoringTerminalPlane
noncomputable section
variable {s t u E P Q R p q r : ℝ}

lemma form (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r ≤ 1) (x y w : ℝ) :
    0 ≤ x^2+y^2+w^2-2*(p*y*w+q*x*w+r*x*y) := by
  have a := mul_nonneg (sub_nonneg.mpr sm) (show 0 ≤ x^2+y^2+w^2 by positivity)
  linarith only [a,mul_nonneg pn (show 0 ≤ x^2+(y-w)^2 by positivity),
    mul_nonneg qn (show 0 ≤ y^2+(x-w)^2 by positivity),
    mul_nonneg rn (show 0 ≤ w^2+(x-y)^2 by positivity)]

set_option maxHeartbeats 800000 in
lemma tangent (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r ≤ 1)
    (x : 0 ≤ P) (y : 0 ≤ Q) (w : 0 ≤ R) (sml : P+Q+R ≤ 1) :
    intercept s t u E p q r + slope s t u E p q r * P +
      slope t s u E q p r * Q + slope u s t E r p q * R ≤ slack s t u E P Q R := by
  unfold intercept slope slack
  linarith only [form pn qn rn sm (P-p) (Q-q) (R-r),form x y w sml (P-p) (Q-q) (R-r)]

lemma plane (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r ≤ 1)
    (x : 0 ≤ P) (y : 0 ≤ Q) (w : 0 ≤ R) (sml : P+Q+R ≤ 1)
    (cc : 0 ≤ intercept s t u E p q r)
    (cp : 0 ≤ intercept s t u E p q r + slope s t u E p q r)
    (cq : 0 ≤ intercept s t u E p q r + slope t s u E q p r)
    (cr : 0 ≤ intercept s t u E p q r + slope u s t E r p q) :
    0 ≤ slack s t u E P Q R := by
  linarith only [tangent (s:=s) (t:=t) (u:=u) (E:=E) pn qn rn sm x y w sml,
    mul_nonneg cc (sub_nonneg.mpr sml),mul_nonneg cp x,mul_nonneg cq y,mul_nonneg cr w]

lemma pay {a b c B g h i β : ℝ}
    (x : a ≤ P) (y : b ≤ Q) (w : c ≤ R) (sml : P+Q+R ≤ 1)
    (bn : 0 ≤ β) (gp : 0 ≤ β+g) (hp : 0 ≤ β+h) (ip : 0 ≤ β+i)
    (m : β ≤ B+(β+g)*a+(β+h)*b+(β+i)*c) :
    0 ≤ B+g*P+h*Q+i*R := by
  linarith only [m,mul_nonneg bn (sub_nonneg.mpr sml),mul_nonneg gp (sub_nonneg.mpr x),
    mul_nonneg hp (sub_nonneg.mpr y),mul_nonneg ip (sub_nonneg.mpr w)]

end
end ColoringTerminalPlane

open ColoringHigh ColoringTerminalPlane ColoringDiff ColoringProjection Finset in
theorem coloring_profile_projection_local_tangent {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r p q v β : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E)
    (pn : 0 ≤ p) (qn : 0 ≤ q) (vn : 0 ≤ v) (sm : p+q+v ≤ 1) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    let B := intercept s t u E p q v
    let g := slope s t u E p q v
    let h := slope t s u E q p v
    let i := slope u s t E v p q
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → (1-t)*(1-u) ≤ s →
    0 ≤ β → 0 ≤ β+g → 0 ≤ β+h → 0 ≤ β+i →
    β ≤ B+(β+g)*(((solo R S T).card:ℝ)*z)+(β+h)*(((solo S R T).card:ℝ)*z)+
      (β+i)*(((solo T R S).card:ℝ)*z) →
    tests z E s t u → z ≤ r := by
  intro s t u B g h i sz st tu ul f1 bn gp hp ip m test
  by_contra! small
  obtain ⟨P,Q,V,x,y,w,sum,lt⟩ :=
    coloring_profile_projection_deficit hr zp bd small sz st tu ul f1 test
  have pp : 0 ≤ P := (show 0 ≤ ((solo R S T).card:ℝ)*z by positivity).trans x
  have qp : 0 ≤ Q := (show 0 ≤ ((solo S R T).card:ℝ)*z by positivity).trans y
  have rp : 0 ≤ V := (show 0 ≤ ((solo T R S).card:ℝ)*z by positivity).trans w
  have ok := pay x y w sum.le bn gp hp ip m
  exact lt.not_ge (sub_nonneg.mp (ok.trans
    (tangent (s:=s) (t:=t) (u:=u) (E:=E) pn qn vn sm pp qp rp sum.le)))

open ColoringHigh ColoringDiff ColoringProjection Finset in
set_option maxHeartbeats 1800000 in
theorem coloring_profile_projection_high {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → (1-t)*(1-u) ≤ s →
    1 ≤ ((solo R S T).card:ℝ)*z + ((solo S R T).card:ℝ)*z + ((solo T R S).card:ℝ)*z →
    tests z E s t u → z ≤ r := by
  intro s t u sz st tu ul f1 high test
  by_contra! small
  obtain ⟨P,Q,V,e,f,g,sum,_⟩ :=
    coloring_profile_projection_deficit hr zp bd small sz st tu ul f1 test
  linarith only [high,e,f,g,sum]

open ColoringHigh ColoringTerminalPlane ColoringProjection Finset in
theorem coloring_profile_projection_tangent {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r p q v : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E)
    (pn : 0 ≤ p) (qn : 0 ≤ q) (vn : 0 ≤ v) (sm : p+q+v ≤ 1) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    let B := intercept s t u E p q v
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → (1-t)*(1-u) ≤ s →
    0 ≤ B → 0 ≤ B + slope s t u E p q v → 0 ≤ B + slope t s u E q p v →
    0 ≤ B + slope u s t E v p q → tests z E s t u → z ≤ r := by
  intro s t u B sz st tu ul f1 cc cp cq cv test
  refine coloring_profile_projection_local_tangent hr zp bd pn qn vn sm sz st tu ul f1
    cc cp cq cv ?_ test
  apply le_add_of_le_of_nonneg _ (mul_nonneg cv (by positivity))
  apply le_add_of_le_of_nonneg _ (mul_nonneg cq (by positivity))
  exact le_add_of_nonneg_right (mul_nonneg cp (by positivity))
