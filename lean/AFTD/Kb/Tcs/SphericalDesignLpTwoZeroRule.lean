import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MomentBranch
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# spherical_design_lp_two_zero_rule

Topic: combinatorics   Node: 3966f1aada35

Provenance: original. Related work: OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For natural n≥4 and dimensions d with n²≤2d and d≤n²−2 there exists a positive atom α at 1 and n+1 nonnegative weights on real nodes, every nonzero-weight node strictly inside (−1,1). Their combined normalized zonal moments satisfy m(0)=1, m(k)=0 for k=1 through 2n, strict positivity at 2n+1 and 2n+2, and exact zeros at 2n+3 and 2n+4. No condition is asserted above 2n+4.
-/

namespace FiniteMoment
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4400
lemma force_positive {A B s R f u p t g : ℝ}
    (a : 0 < A) (e : 0 ≤ B) (ab : A+B=1) (sa : s ≤ A) (ss : 0 < s) (sl : s ≤ 1/3)
    (r : 1/3 < R) (fl : f ≤ (1-s)/3) (fp : 0 < f) (u1 : A*s ≤ u)
    (pp : 0 < p) (pa : p < A) (tp : 0 < t) (gn : 0 ≤ g)
    (P : (R+A*s+B*p-A*t)*p=(1-t)*(A*(p+t)-t*p))
    (Q : (R+u+B*p-A*t)*(A*(p+t)-t*p-A*s)+A*s*f=(1-t)*R*p+g*p^2) :
    0 < A*(p+t)-t*p-A*s := by
  by_contra! h
  have pu : p ≤ s := by nlinarith [mul_pos (sub_pos.mpr pa) tp]
  have tt : t ≤ s := by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr sa)]
  have tu : t < 1 := by linarith
  have a1 := mul_le_mul_of_nonneg_left tt a.le
  have f1 : f < R+u+B*p-A*t := by nlinarith [mul_nonneg e pp.le]
  let W := R+A*s+B*p-A*t
  have w : W ≤ R+s := by
    unfold W
    nlinarith [mul_le_mul_of_nonneg_left pu e,mul_pos a tp,congrArg (fun y => y*s) ab]
  have rp : 0 < R := by linarith
  have d : (R+s)/3 < (1-s)*R := by nlinarith [mul_le_mul_of_nonneg_right sl rp.le]
  have mid : W*f < (1-t)^2*R := by
    have fs : f ≤ (1-t)/3 := by linarith
    have v := mul_lt_mul_of_pos_right (d.trans_le (mul_le_mul_of_nonneg_right
      (sub_le_sub_left tt 1) rp.le)) (sub_pos.mpr tu)
    linarith only [v,mul_le_mul w fs fp.le (by positivity)]
  have o := mul_lt_mul_of_pos_right mid pp
  have c : f*(A*(p+t)-t*p) < (1-t)*R*p := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr tu).le
    unfold W at o
    linarith only [o,congrArg (fun y => y*f) P]
  linarith only [Q,c,mul_le_mul_of_nonpos_right f1.le h,mul_nonneg gn (sq_nonneg p)]

lemma signq {n d : ℝ} (hn : 4 ≤ n) (hd : 8 ≤ d) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2)
    {p t : ℝ} (pp : 0 < p) (pa : p < a n d) (tp : 0 < t)
    (P : (D n d-u n d+e n d*p-a n d*t)*p=(1-t)*(a n d*(p+t)-t*p))
    (Q : (D n d-b n d+e n d*p-a n d*t)*(a n d*(p+t)-t*p-b n d)+b n d*f n d=
      (1-t)*(D n d-b n d-u n d)*p+n*(d+n-3)/((d+2*n-2)*(d+2*n-4))*p^2) :
    0 < a n d*(p+t)-t*p-b n d := by
  have np : 0 < n := by linarith
  have dp : 0 < d := by linarith
  have d2 : 0 < d-2 := by linarith
  have d3 : 0 < d+n-2 := by linarith
  have d4 : 0 < d+2*n-2 := by linarith
  have d5 : 0 < d+2*n-1 := by linarith
  have d6 : 0 < d+n-1 := by linarith
  have d7 : 0 < d+2*n-4 := by linarith
  have d8 : 0 < d+n-3 := by linarith
  have h : 2*n ≤ d := by nlinarith
  let s := (n+1)/(d+2*n)
  have sp : 0 < s := by unfold s; positivity
  have sm : s ≤ 1/3 := by unfold s; rw [div_le_iff₀ (by positivity)]; linarith
  have be : b n d = a n d * s := by unfold a b s; rw [div_mul_div_comm]; ring
  have e1 : a n d+e n d=1 := by
    unfold a e
    field_simp (disch := (first | positivity | linarith))
    <;> ring
  have r : 1/3 < D n d-b n d-u n d := by
    have eq : D n d-b n d-u n d =
        (d-2)/(d+2*n)*((n+1)*(n+2)/(d+4*n+2))*((d+2*n-1)/(d+2*n-2)) := by
      unfold D b u
      field_simp (disch := (first | positivity | linarith))
      ring
    rw [eq]
    have x1 : 3/8 ≤ (d-2)/(d+2*n) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have x2 : 8/9 < (n+1)*(n+2)/(d+4*n+2) :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (2*n-5)])
    have x3 : 1 < (d+2*n-1)/(d+2*n-2) := (lt_div_iff₀ d4).mpr (by linarith)
    apply lt_trans _ (lt_mul_of_one_lt_right (by positivity) x3)
    linarith [mul_lt_mul_of_pos_left x2 (by positivity : 0<(d-2)/(d+2*n))]
  have fl : f n d ≤ (1-s)/3 := by
    have y : (n+2)/(d+2*n+2) ≤ 1/3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [show f n d = (n+2)/(d+2*n+2) * (1-s) by unfold f s; field_simp; ring]
    linarith [mul_le_mul_of_nonneg_right y (by linarith : 0 ≤ 1-s)]
  have ub : b n d ≤ u n d := by
    have eq : u n d - b n d = (d-4)*(d-2)*(n+2)*(d+3*n+1) /
        ((d+2*n)*(d+2*n-2)*(d+4*n+2)*(d+4*n+4)) := by
      unfold u b
      field_simp (disch := (first | positivity | linarith))
      ring
    rw [← sub_nonneg,eq]
    have : 0 < d-4 := by linarith
    positivity
  rw [be] at ub ⊢
  apply force_positive (A:=a n d) (B:=e n d) (div_pos d3 d4) (div_nonneg np.le d4.le) e1 (sm.trans ((le_div_iff₀ d4).mpr (by linarith))) sp sm r fl
    (by unfold f; positivity) ub pp pa tp
    (by positivity : 0 ≤ n*(d+n-3)/((d+2*n-2)*(d+2*n-4)))
  · rw [← be]
    linear_combination P
  · rw [← be]
    linear_combination Q
end
end FiniteMoment

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

lemma splitA {d : ℕ} (hd : 5 ≤ d) (i : ℕ) : A d i+B d i=1 := by
  have h : (5:ℝ) ≤ d := by exact_mod_cast hd
  unfold A B
  field_simp (disch := (first | positivity | linarith))
  <;> ring

lemma CD {d : ℕ} (hd : 5 ≤ d) (n : ℕ) (x : ℝ) :
    (x-1)*ker d n x = h d n/mass d n * (B d n*P d n x-b d n*P d (n-1) x) := by
  induction n with
  | zero => simp [ker,b,B]
  | succ n ih =>
    have e : ker d (n+1) x = ker d n x + (h d n/mass d n) * P d n x := by
      rw [ker,sum_range_succ]; rfl
    have bp := bpos hd (Nat.succ_pos n)
    have mp := mpos hd n
    have y : h d (n+1)/mass d (n+1) * B d (n+1) = h d n/mass d n := by
      have ap := apos hd n
      have pp : 0 < B d (n+1) := by
        simp only [b] at bp
        exact pos_of_mul_pos_left bp ap.le
      rw [h,mass]
      simp only [b,Nat.add_sub_cancel]
      field_simp
    have z : h d (n+1)/mass d (n+1) * b d (n+1) = h d n/mass d n*A d n := by
      rw [h,mass]; field_simp
    rw [e,mul_add,ih,Nat.add_sub_cancel,mul_sub (h d (n+1) / _),
      ← mul_assoc _ (B d (n+1)),← mul_assoc _ (b d (n+1)),y,z]
    linear_combination (h d n/mass d n)*step hd n x +
      (h d n/mass d n)*P d n x*splitA hd n

lemma beyond {d : ℕ} (hd : 5 ≤ d) (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    0 < P d n x ∧ A d n*P d n x ≤ P d (n+1) x := by
  induction n with
  | zero =>
    have e := step hd 0 x
    have a := splitA hd 0
    simp [pzero hd,b,B] at e
    simp [B] at a
    rw [pzero hd,a,← e,one_mul]
    exact ⟨zero_lt_one,hx⟩
  | succ n ih =>
    have p := (mul_pos (apos hd _) ih.1).trans_le ih.2
    have h := step hd (n+1) x
    have bp := bpos hd (Nat.succ_pos n)
    have pp : 0 < B d (n+1) := by
      simp only [b] at bp
      exact pos_of_mul_pos_left bp (apos hd n).le
    simp only [b,Nat.add_sub_cancel] at h
    refine ⟨p,?_⟩
    linarith only [h,mul_le_mul_of_nonneg_left ih.2 pp.le,
      mul_le_mul_of_nonneg_right hx p.le,
      congrArg (fun r => r*P d (n+1) x) (splitA hd (n+1))]

lemma reflect {d : ℕ} (hd : 5 ≤ d) (x : ℝ) (n : ℕ) :
    P d n (-x) = (-1:ℝ)^n * P d n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pzero hd]
    | succ n =>
      have l := step hd n (-x)
      rw [ih n (by omega),ih (n-1) (by omega)] at l
      have h := step hd n x
      rw [pow_succ]
      cases n with
      | zero =>
        simp [b,B] at l h
        linarith
      | succ n =>
        rw [Nat.add_sub_cancel,pow_succ] at l
        rw [Nat.add_sub_cancel] at h
        rw [pow_succ]
        linear_combination (-1:ℝ)^n * h - l

lemma relation {d n : ℕ} (hd : 5 ≤ d) {p t v x : ℝ}
    (vl : v*(h d n/mass d n)=p+t) (root : P d (n+1) x+t*P d n x+v*ker d n x=0) :
    P d (n+2) x + (t-1)*P d (n+1) x + (b d (n+1)+B d n*p-A d n*t)*P d n x -
      p*b d n*P d (n-1) x=0 := by
  have e := congrArg (fun y => (x-1)*y) root
  rw [mul_add,mul_left_comm (x-1) v,CD hd,← mul_assoc v,vl] at e
  have s := step hd (n+1) x
  rw [Nat.add_sub_cancel] at s
  linear_combination e - s - t*step hd n x - t*P d n x*splitA hd n

lemma inside {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) {p t v x : ℝ}
    (pp : 0 < p) (pa : p < A d n) (tp : 0 < t) (tu : t<1) (vp : 0 < v)
    (vl : v*(h d n/mass d n)=p+t) (root : P d (n+1) x+t*P d n x+v*ker d n x=0) :
    |x| < 1 := by
  by_contra! hx
  rcases le_abs.mp hx with a|a
  · have h : 0 ≤ ker d n x := sum_nonneg (fun i _ =>
      mul_nonneg (div_pos (hpos hd i) (mpos hd i)).le (beyond hd x a i).1.le)
    linarith [(beyond hd x a (n+1)).1,mul_pos tp (beyond hd x a n).1,mul_nonneg vp.le h]
  · let y := -x
    have hy : 1 ≤ y := by unfold y; linarith
    have pn := (beyond hd y hy n).1
    have bp := bpos hd (by omega : 0<n)
    have be : 0 < B d n := pos_of_mul_pos_left bp (apos hd _).le
    have low := (beyond hd y hy (n-1)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at low
    have g : b d n * P d (n-1) y ≤ B d n * P d n y := by
      rw [b,mul_assoc]
      exact mul_le_mul_of_nonneg_left low be.le
    have r := congrArg (fun z => (x-1)*z) root
    rw [mul_add,mul_left_comm (x-1) v,CD hd,← mul_assoc v,vl] at r
    have s := step hd n x
    have w : (x-1)*(x+t)*P d n x+(p+t)*B d n*P d n x -
        (x-1+p+t)*b d n*P d (n-1) x = 0 := by
      linear_combination r + (x-1)*s
    have z : (-1:ℝ)^(n-1) = -(-1:ℝ)^n := by
      conv => rhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),pow_succ]; ring
    rw [show x = -y by simp [y],reflect hd y n,reflect hd y (n-1),z] at w
    have w' : (y+1)*(y-t)*P d n y+(p+t)*B d n*P d n y -
        (y+1-p-t)*b d n*P d (n-1) y = 0 := by
      apply mul_left_cancel₀ (show (-1:ℝ)^n≠0 by positivity)
      rw [mul_zero]
      linear_combination w
    have aa := splitA hd n
    have ap := apos hd n
    have t1 : 0 ≤ y+1-p-t := by linarith
    have delta : 0 < (y+1)*(y-t) + (p+t)*B d n - (y+1-p-t)*B d n := by
      have k : 0 < y+2-t-B d n := by linarith
      linarith only [mul_nonneg (sub_nonneg.mpr hy) k.le,
        mul_pos ap (sub_pos.mpr tu),mul_pos pp be,aa,congrArg (fun a : ℝ => a*t) aa]
    linarith only [mul_pos delta pn,mul_le_mul_of_nonneg_left g t1,w']
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 5000
variable {ι : Type} [Fintype ι]

lemma sum_relation {d n : ℕ} (hd : 5 ≤ d) (w x : ι → ℝ) (α : ℝ)
    {p t v : ℝ} (vl : v*(h d n/mass d n)=p+t)
    (root : ∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*ker d n (x l)=0) (i : ℕ) :
    M w x α d i (n+2)+(t-1)*M w x α d i (n+1) +
      (b d (n+1)+B d n*p-A d n*t)*M w x α d i n - p*b d n*M w x α d i (n-1)=0 := by
  let a := b d (n+1)+B d n*p-A d n*t
  have e : h d (n+2)+(t-1)*h d (n+1)+a*h d n-p*b d n*h d (n-1)=0 := by
    have f := CD hd n 1
    simp only [pone hd,sub_self,zero_mul] at f
    have r := congrArg (fun z => v*z) f
    rw [← mul_assoc v,vl] at r
    have s := hstep hd (n+1)
    rw [Nat.add_sub_cancel] at s
    unfold a
    linear_combination -s - t*hstep hd n - r - t*h d n*splitA hd n
  have u : W w x d i (n+2)+(t-1)*W w x d i (n+1) +
      a*W w x d i n - p*b d n*W w x d i (n-1)=0 := by
    unfold W
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
    apply sum_eq_zero
    intro l _
    by_cases h : w l=0
    · simp [h]
    unfold a
    linear_combination w l*P d i (x l)*relation hd vl (root l h)
  unfold M
  unfold a at e u
  linear_combination u+α*h d i*e

lemma symmM (w x : ι → ℝ) (α : ℝ) (d i j : ℕ) :
    M w x α d i j = M w x α d j i := by
  simp only [M,W,mul_comm (P d i _) (P d j _),mul_comm (h d i) (h d j)]

lemma finite_moments {d n : ℕ} (hd : 5 ≤ d) (hn : 4 ≤ n) (w x : ι → ℝ) (α : ℝ)
    {t p v D q : ℝ} (vl : v*(h d n/mass d n)=p+t)
    (base : ∀ i ≤ n, ∀ j ≤ n, W w x d i j = G d α i j)
    (last : W w x d n (n+1) = G d α n (n+1) + (v*h d n-t*mass d n))
    (root : ∀ l, w l ≠ 0 → P d (n+1) (x l)+t*P d n (x l)+v*ker d n (x l)=0)
    (D0 : D = R d (2*n+4)-2*R d (n+1))
    (q0 : q = A d n*(p+t)-t*p-b d (n+1))
    (first : (D-b d (2*n+3)+B d n*p-A d n*t)*p = (1-t)*(q+b d (n+1)))
    (second : (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
      (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2) :
    μ w x α d (2*n+1) = p*mass d n ∧ μ w x α d (2*n+2) = q*mass d n ∧
    μ w x α d (2*n+3) = 0 ∧ μ w x α d (2*n+4) = 0 := by
  have mp := mpos hd n
  have l : v*h d n = (p+t)*mass d n := by rw [← mul_div_assoc] at vl; exact (div_eq_iff mp.ne').mp vl
  have p1 : M w x α d n (n+1) = p*mass d n := by
    rw [M,last,G,if_neg (by omega : n≠n+1),l]
    ring
  have p0 (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      M w x α d i j = if i=j then mass d i else 0 := by rw [M,base i hi j hj,G]; ring
  have r1 := firstTwo w x α hd base n (n+1) (by omega) (by omega) (by omega)
  rw [p1,if_neg (by omega : n≠n+1),zero_add,show n+(n+1)=2*n+1 by omega] at r1
  have p2 : M w x α d n (n+2) = q*mass d n := by
    have e := sum_relation hd w x α vl root n
    rw [p1,p0 _ _ le_rfl le_rfl,if_pos rfl,p0 n (n-1) le_rfl (by omega),
      if_neg (by omega : n≠n-1)] at e
    rw [q0]
    linear_combination e - p*mass d n*splitA hd n
  have r2 := firstTwo w x α hd base n (n+2) (by omega) (by omega) (by omega)
  rw [p2,if_neg (by omega : n≠n+2),zero_add,show n+(n+2)=2*n+2 by omega] at r2
  have p3 : M w x α d (n+1) (n+2) =
      (D-b d (n+1)-b d (2*n+3))*p*mass d n := by
    have e := sum_relation hd w x α vl root (n+1)
    have h := firstTwo w x α hd base (n+1) (n+1) le_rfl (by omega) (by omega)
    rw [if_pos rfl,show n+1+(n+1)=2*n+2 by omega,← r2,mass] at h
    obtain ⟨low,zero⟩ := exactLow w x α hd base
    have g := getTop w x α hd low (n-1) (n+1) (by omega) (by omega)
      (fun k hk hl _ => zero k hk (by omega))
    rw [if_neg (by omega : n-1≠n+1),zero _ (by omega) (by omega),add_zero] at g
    rw [h,symmM w x α d (n+1) n,p1,symmM w x α d (n+1) (n-1),g] at e
    linear_combination e - mass d n*first
  have r3 := nextTwo w x α hd base (n+1) (n+2) (by omega) (by omega) (by omega)
  rw [p3,if_neg (by omega : n+1≠n+2),zero_add,show n+1+(n+2)=2*n+3 by omega,
      show 2*n+3-2=2*n+1 by omega,← r1,D0,rstep hd (2*n+3),rstep hd (n+1)] at r3
  have r4 := nextTwo w x α hd base (n+2) (n+2) le_rfl (by omega) (by omega)
  rw [if_pos rfl,show n+2+(n+2)=2*n+4 by omega,show 2*n+4-2=2*n+2 by omega,
    ← r2,show mass d (n+2) = b d (n+2)*(b d (n+1)*mass d n) by rfl,
    rstep hd (n+1),show R d (2*n+4)=D+2*R d (n+1) by linarith] at r4
  have e := sum_relation hd w x α vl root (n+2)
  have g := firstTwo w x α hd base (n-1) (n+2) (by omega) (by omega) (by omega)
  rw [if_neg (by omega : n-1≠n+2),zero_add,show n-1+(n+2)=2*n+1 by omega,← r1] at g
  rw [r4,symmM w x α d (n+2) (n+1),p3,symmM w x α d (n+2) n,p2,
      symmM w x α d (n+2) (n-1),g] at e
  exact ⟨r1.symm,r2.symm,by linarith only [r3],by linear_combination e - mass d n*second⟩
end
end CompactRule

namespace CompactRule
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 4500

lemma parameters {d n : ℕ} (hd : 8 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    ∃ p t q D : ℝ, 0 < p ∧ p < A d n ∧ 0 < t ∧ t<1 ∧ 0 < q ∧
      D=R d (2*n+4)-2*R d (n+1) ∧ q=A d n*(p+t)-t*p-b d (n+1) ∧
      (D-b d (2*n+3)+B d n*p-A d n*t)*p = (1-t)*(q+b d (n+1)) ∧
      (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
        (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2 := by
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have d8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have s : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have u : (d:ℝ) ≤ (n:ℝ)^2-2 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show d+2 ≤ n^2 by omega)
  obtain ⟨t,p,tl,th,pl,ph,h1,h2⟩ := op4252_moment_branch n d n4 d8 u
  have pos := FiniteMoment.signq n4 d8 s u pl ph tl h1 h2
  let D := FiniteMoment.D n d
  let q := FiniteMoment.a n d*(p+t)-t*p-FiniteMoment.b n d
  have A0 : A d n = FiniteMoment.a n d := by unfold A FiniteMoment.a; ring
  have B0 : B d n = FiniteMoment.e n d := by unfold B FiniteMoment.e; ring
  have b0 : b d n = (n:ℝ)*(d+n-3)/((d+2*n-2)*(d+2*n-4)) := by
    unfold b A B
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,div_mul_div_comm]
    ring
  have b1 : b d (n+1) = FiniteMoment.b n d := by
    unfold b A B FiniteMoment.b
    rw [Nat.add_sub_cancel]; push_cast; rw [div_mul_div_comm]; ring
  have b2 : b d (n+2) = FiniteMoment.f n d := by
    unfold b A B FiniteMoment.f
    rw [show n+2-1=n+1 by omega]; push_cast; rw [div_mul_div_comm]; ring
  have b3 : b d (2*n+3) = FiniteMoment.u n d := by
    unfold b A B FiniteMoment.u
    rw [show 2*n+3-1=2*n+2 by omega]; push_cast; rw [div_mul_div_comm]; ring
  refine ⟨p,t,q,D,pl,by rw [A0]; exact ph,tl,th,pos,?_,?_,?_,?_⟩
  · unfold D FiniteMoment.D R
    push_cast
    field_simp (disch := (first | positivity | linarith))
    ring
  · rw [A0,b1]
  · rw [b3,A0,B0,b1]
    unfold q
    rw [sub_add_cancel]
    exact h1
  · rw [b0,b1,b2,b3,A0,B0]
    exact h2

lemma twoZeros {d n : ℕ} (hd : 8 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    ∃ (α : ℝ) (w x : Fin (n+1) → ℝ), 0 < α ∧ (∀ l, 0 ≤ w l) ∧
      (∀ l, w l ≠ 0 → |x l| < 1) ∧ μ w x α d 0 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ 2*n → μ w x α d k=0) ∧ 0 < μ w x α d (2*n+1) ∧
      0 < μ w x α d (2*n+2) ∧ μ w x α d (2*n+3)=0 ∧ μ w x α d (2*n+4)=0 := by
  obtain ⟨p,t,q,D,pp,pa,tp,tu,qp,D0,q0,first,second⟩ := parameters hd hn hb hu
  have h5 : 5 ≤ d := by omega
  have mp := mpos h5 n
  have hp := hpos h5 n
  have hn1 := hpos h5 (n+1)
  have kp : 0 ≤ K d n := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (mpos h5 i).le)
  let v := (p+t)*mass d n/h d n
  have vp : 0 < v := by unfold v; positivity
  have vl : v*(h d n/mass d n) = p+t := by unfold v; field_simp
  let Z := h d (n+1)+t*h d n+v*K d n
  have zp : 0 < Z := by unfold Z; positivity
  let α := v/Z
  have ap : 0 < α := div_pos vp zp
  have small : α*K d (n+1) < 1 := by
    rw [K,sum_range_succ]
    change v/Z * (K d n+h d n^2/mass d n) < 1
    rw [div_mul_eq_mul_div,div_lt_iff₀ zp,one_mul,mul_add]
    have e : v*(h d n^2/mass d n) = (p+t)*h d n := by
      linear_combination h d n * vl
    unfold Z
    rw [h,e]
    linarith [mul_lt_mul_of_pos_right pa hp]
  have hv : v*(1-α*K d n) = α*(h d (n+1)+t*h d n) := by
    unfold α
    field_simp
    unfold Z
    ring
  obtain ⟨w,x,wp,base,last,r,_⟩ := rule (n:=n) h5 α t v ap.le small hv
  have rr := last n le_rfl
  rw [if_pos rfl] at rr
  obtain ⟨low,lows⟩ := exactLow w x α h5 base
  obtain ⟨m1,m2,m3,m4⟩ := finite_moments h5 hn w x α vl base rr r D0 q0 first second
  refine ⟨α,w,x,ap,wp,fun l hl => inside h5 hn pp pa tp tu vp vl (r l hl),low,lows,?_,?_,m3,m4⟩
  · rw [m1]; positivity
  · rw [m2]; positivity
end
end CompactRule

theorem spherical_design_lp_two_zero_rule (d n : ℕ)
    (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    ∃ (α : ℝ) (w x : Fin (n+1) → ℝ), 0 < α ∧ (∀ i, 0 ≤ w i) ∧
      (∀ i, w i ≠ 0 → |x i| < 1) ∧
      let m (k : ℕ) := α + ∑ i, w i * spherical_zonal_term d k (x i)
      m 0 = 1 ∧ (∀ k, 1 ≤ k → k ≤ 2*n → m k=0) ∧
      0 < m (2*n+1) ∧ 0 < m (2*n+2) ∧ m (2*n+3)=0 ∧ m (2*n+4)=0 := by
  have hd : 8 ≤ d := by nlinarith
  have h5 : 5 ≤ d := by omega
  obtain ⟨α,w,x,ap,wp,hx,h0,hk,m1,m2,m3,m4⟩ := CompactRule.twoZeros hd hn hb hu
  refine ⟨α,w,x,ap,wp,hx,?_⟩
  intro m
  have e (k : ℕ) : CompactRule.μ w x α d k = EvenZonal.h d k * m k := by
    unfold CompactRule.μ CompactRule.M CompactRule.W m
    simp only [EvenZonal.pzero h5,EvenZonal.h,one_mul,mul_add,Finset.mul_sum]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      unfold EvenZonal.P
      ring
  have z (k : ℕ) (l : CompactRule.μ w x α d k = 0) : m k=0 := by
    rw [e] at l
    exact (mul_eq_zero.mp l).resolve_left (EvenZonal.hpos h5 k).ne'
  rw [e,EvenZonal.h,one_mul] at h0
  rw [e] at m1 m2
  exact ⟨h0,fun k a b => z k (hk k a b),pos_of_mul_pos_right m1 (EvenZonal.hpos h5 _).le,
    pos_of_mul_pos_right m2 (EvenZonal.hpos h5 _).le,z _ m3,z _ m4⟩
