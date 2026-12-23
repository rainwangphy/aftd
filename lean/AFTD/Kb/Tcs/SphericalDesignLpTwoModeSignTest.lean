import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.Op4252MiddleMoments
import AFTD.Kb.Tcs.Op4252CompactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne

/-!
# spherical_design_lp_two_mode_sign_test

Topic: combinatorics   Node: 31ca2d12b965

Provenance: original. Related work: OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Take natural n≥4 and d≥5. Write A_i=(i+d−2)/(2i+d−2), B_i=i/(2i+d−2), b_i=B_i A_(i−1) and R_i=i(i−1)/(2(2i+d−4)) as in EvenZonal.A, B, b, R with dimension d. Take reals p,t,r with 0<p<A_n, 0<t<1, B_n≤t and r≥0. Define the real scalars D=R_(2n+4)−2R_(n+1), q=A_n(p+t)−tp−b_(n+1), L=(p+t)B_n, u=b_(n+1)+L−t, e=D+2L+t²+2tr−1−r. Assume q>0 and all three equations
(D−b_(2n+3)+B_n p−A_n t)p=(1−t)(q+b_(n+1)),
(D−b_(n+1)+B_n p−A_n t)q+b_(n+1)b_(n+2)=(1−t)(D−b_(n+1)−b_(2n+3))p+b_n p²,
(D−b_(2n+3)+2L−3t²)r=2(t(t²+L+b_(2n+3)−b_n)−L B_(n−1)).
Further assume e>0, u≤(1+r)p and et+p b_n−(1+r)u−(t−1)b_(n+1)≥0.
Then there exist real coefficients f indexed by natural numbers, a real α>0 and weights w_i≥0 and real nodes x_i indexed by Fin(n+1). Write F for spherical_zonal_series d (2n+4) f. We have f_0=1, f_k≥0 for 1≤k≤2n, f_(2n+1)=f_(2n+2)=0, f_(2n+3)<0, f_(2n+4)<0 and F(z)≥0 for |z|≤1. Every i with w_i≠0 satisfies |x_i|<1 and F(x_i)=0. Also αF(1)=1. The moments m_k=α+∑_i w_i spherical_zonal_term d k (x_i) satisfy m_0=1, m_k=0 for 1≤k≤2n, m_(2n+1)>0, m_(2n+2)>0, m_(2n+3)=m_(2n+4)=0. F(1) is maximal through degree 2n+4. For every natural j≤2n+4 and real coefficient sequence g with g_0=1, g_k≤0 for 2n<k≤j and G=spherical_zonal_series d j g nonnegative on the interval [−1,1], we have G(1)≤F(1). If m_k≥0 for every k>2n+4 then F(1) is the greatest element of spherical_design_lp_values d (2n).
-/

namespace MonicOrder
noncomputable section
open Finset EvenZonal
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
variable {d k : ℕ} {f g : ℝ → ℝ}
def Good (d k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧
    ∀ x, (∑ i ∈ range (k+1), u i * P d i x) = f x

lemma Good.eq (h : Good d k f) (e : ∀ x, f x = g x) : Good d k g := funext e ▸ h
lemma Good.zero : Good d k (fun _ => 0) :=
  ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
lemma Good.one {i : ℕ} (hi : i ≤ k) : Good d k (P d i) := by
  refine ⟨fun j => if j=i then 1 else 0,fun j => by dsimp only; split <;> simp,?_⟩
  intro x
  simp [ite_mul,mem_range,show i < k+1 by omega]
lemma Good.add (hf : Good d k f) (hg : Good d k g) : Good d k (fun x => f x + g x) := by
  obtain ⟨a,ap,ae⟩ := hf
  obtain ⟨b,bp,be⟩ := hg
  exact ⟨fun i => a i + b i,fun i => add_nonneg (ap i) (bp i),
    fun x => by simp only [add_mul,sum_add_distrib,ae,be]⟩
lemma Good.scale (hf : Good d k f) {c : ℝ} (hc : 0 ≤ c) : Good d k (fun x => c * f x) := by
  obtain ⟨a,ap,ae⟩ := hf
  exact ⟨fun i => c * a i,fun i => mul_nonneg hc (ap i),
    fun x => by simp only [mul_assoc,← mul_sum,ae]⟩
lemma Good.sum {n : ℕ} (F : ℕ → ℝ → ℝ) (hf : ∀ i < n, Good d k (F i)) :
    Good d k (fun x => ∑ i ∈ range n, F i x) := by
  induction n with
  | zero => simpa using (Good.zero (d:=d) (k:=k))
  | succ n ih =>
    exact ((ih (fun i h => hf i (by omega))).add (hf n (by omega))).eq
      (fun x => by rw [sum_range_succ])

def C (d i j : ℕ) := R d (i+j)-R d i-R d j
variable (hd : 5 ≤ d)
include hd

lemma bmono : Monotone (b d) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i=0
  · subst i
    rw [show b d 0 = 0 by simp [b,B]]
    exact (bpos hd (by omega)).le
  have d0 : (5:ℝ) ≤ d := by exact_mod_cast hd
  have i0 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have e : b d (i+1)-b d i =
      ((d:ℝ)-2)*(d-4)/((2*i+d)*(2*i+d-2)*(2*i+d-4)) := by
    unfold b B A
    rw [Nat.add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ i)]
    push_cast
    field_simp (disch := (first | positivity | linarith))
    ring
  apply sub_nonneg.mp
  rw [e]
  exact (div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))).le

lemma crossing (i j : ℕ) (x : ℝ) :
    P d (i+1) x * P d (j+1) x - P d i x * P d (j+2) x =
      b d (j+1) * (P d i x * P d j x) - b d i * (P d (i-1) x * P d (j+1) x) := by
  have a := step hd (j+1) x
  rw [Nat.add_sub_cancel] at a
  linear_combination P d i x * a - P d (j+1) x * step hd i x

lemma dec (i j : ℕ) (ij : i ≤ j) (hk : i+j ≤ k) :
    Good d k (fun x => P d (i+1) x * P d (j+1) x - P d i x * P d (j+2) x) ∧
    Good d k (fun x => P d i x * P d j x) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    have prod : Good d k (fun x => P d i x * P d j x) := by
      cases i with
      | zero =>
        exact (Good.one (d:=d) (show j ≤ k by omega)).eq (fun x => by rw [pzero hd,one_mul])
      | succ i =>
        obtain _ | j := j
        · omega
        exact ((ih i (by omega) j (by omega) (by omega)).1.add
          (ih i (by omega) (j+2) (by omega) (by omega)).2).eq (fun x => by ring)
    refine ⟨?_,prod⟩
    cases i with
    | zero =>
      refine (prod.scale (bpos hd (by omega : 0 < j+1)).le).eq ?_
      intro x
      rw [crossing hd]
      simp [b,B]
    | succ i =>
      obtain _ | j := j
      · omega
      have g := (ih i (by omega) j (by omega) (by omega)).1
      have hp := sub_nonneg.mpr (bmono hd (show i+1 ≤ j.succ+1 by omega))
      refine ((prod.scale hp).add (g.scale (bpos hd (by omega : 0 < i+1)).le)).eq ?_
      intro x
      rw [crossing hd (i+1),Nat.add_sub_cancel]
      ring

lemma product (i j : ℕ) (hk : i+j ≤ k) :
    Good d k (fun x => P d i x * P d j x) := by
  rcases le_total i j with h|h
  · exact (dec hd i j h hk).2
  · exact (dec hd j i h (by omega : j+i ≤ k)).2.eq (fun x => mul_comm _ _)

lemma balance (i j : ℕ) (hi : 0 < i) (ij : i ≤ j) (hk : i+j ≤ k+2) :
    Good d k (fun x => P d i x * P d j x - P d (i-1) x * P d (j+1) x)
      := by
  cases i with
  | zero => omega
  | succ i =>
    obtain _|j := j
    · omega
    exact (dec hd i j (by omega) (by omega : i+j ≤ k)).1
end
end MonicOrder

namespace MonicOrder
noncomputable section
open Finset EvenZonal
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
variable {d k : ℕ} (hd : 5 ≤ d)
include hd
lemma cstep (i j : ℕ) :
    C d (i+1) (j+1) = C d i (j+2) + b d (j+1) - b d i := by
  unfold C
  rw [show i+1+(j+1)=i+(j+2) by omega,rstep hd (j+1),rstep hd i]
  ring

lemma cle (i j : ℕ) (ij : i ≤ j) : b d (j+1) ≤ C d (i+1) (j+1) := by
  induction i generalizing j with
  | zero =>
    rw [cstep hd]
    simp [C,show R d 0 = 0 by simp [R],show b d 0 = 0 by simp [b,B]]
  | succ i ih =>
    rw [cstep hd]
    linarith only [ih (j+1) (by omega),bmono hd (show i+1 ≤ j+2 by omega)]

lemma rem (i j : ℕ) (ij : i ≤ j) (hk : i+j ≤ k+2) :
    Good d k (fun x => C d (i+1) (j+1) * (P d i x * P d j x) -
      P d (i+1) x * P d (j+1) x + P d (i+1+(j+1)) x) := by
  induction i generalizing j with
  | zero =>
    refine (Good.zero (d:=d) (k:=k)).eq ?_
    intro x
    rw [cstep hd,show C d 0 (j+2) = 0 by simp [C,show R d 0 = 0 by simp [R]],
      show b d 0 = 0 by simp [b,B],show 0+1+(j+1)=j+2 by omega]
    have z := crossing hd 0 j x
    rw [show b d 0 = 0 by simp [b,B],pzero hd] at z
    rw [pzero hd]
    linarith
  | succ i ih =>
    have e := ih (j+1) (by omega) (by omega)
    have g := balance hd (i+1) j (by omega) ij hk
    have p : 0 ≤ C d (i+1) (j+2)-b d (i+1) :=
      sub_nonneg.mpr ((bmono hd (by omega : i+1 ≤ j+2)).trans (cle hd i (j+1) (by omega)))
    refine (e.add (g.scale p)).eq ?_
    intro x
    rw [show (i.succ+1+(j+1)) = i+1+(j+1+1) by omega,cstep hd (i+1) j]
    have h := crossing hd (i+1) j x
    rw [Nat.add_sub_cancel] at h ⊢
    linear_combination h

lemma cap (i j : ℕ) (ij : i ≤ j) (hi : 0 < i) (hk : i+j ≤ k+2) :
    Good d k (fun x => C d i (j+2) * (P d i x * P d j x) -
      P d i x * P d (j+2) x + P d (i+(j+2)) x) := by
  cases i with
  | zero => omega
  | succ i =>
    have e := rem hd i (j+1) (by omega) (by omega : i+(j+1) ≤ k+2)
    have g := balance hd (i+1) j hi ij hk
    have p := (bpos hd (by omega : 0<j+2)).le.trans (cle hd i (j+1) (by omega))
    refine (e.add (g.scale p)).eq ?_
    intro x
    rw [Nat.add_sub_cancel]
    ring

lemma twice (i j : ℕ) (ij : i ≤ j) (hi : 2 ≤ i) (hk : i+j ≤ k+2) :
    Good d k (fun x => P d i x * P d j x - P d (i-2) x * P d (j+2) x) := by
  have a := balance hd i j (by omega) ij hk
  have e := balance hd (i-1) (j+1) (by omega) (by omega) (by omega : i-1+(j+1) ≤ k+2)
  exact (a.add e).eq fun x => by rw [show i-1-1=i-2 by omega]; ring
end
end MonicOrder

namespace MonicOrder
noncomputable section
open Finset EvenZonal
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
def sh (q : ℕ → ℝ) (i : ℕ) : ℝ := if i=0 then 0 else q (i-1)
def U (d : ℕ) (q : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  (∑ j ∈ range i, q j * P d j x)
def row (d n : ℕ) (q : ℕ → ℝ) (a w : ℝ) (i : ℕ) (x : ℝ) :=
  a * q i * (P d i x * P d (n+1) x) -
  w * sh q i * (P d (i-1) x * P d (n+2) x) -
  sh (sh q) i * (P d (i-2) x * P d (n+3) x)
lemma shift (d n : ℕ) (q : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ range (n+1), sh q i * P d (i-1) x) = U d q n x := by
  rw [sum_range_succ']
  simp [sh,U]

lemma cut (d n : ℕ) (hn : 2 ≤ n) (q : ℕ → ℝ) (a w : ℝ) (x : ℝ) :
    (∑ i ∈ range n, row d n q a w i x) =
      a * U d q n x * P d (n+1) x -
      w * U d q (n-1) x * P d (n+2) x - U d q (n-2) x * P d (n+3) x := by
  have h : (∑ i ∈ range n, sh q i * P d (i-1) x) = U d q (n-1) x := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using shift d (n-1) q x
  have e : (∑ i ∈ range n, sh (sh q) i * P d (i-2) x) = U d q (n-2) x := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),sum_range_succ']
    simp only [sh, Nat.succ_ne_zero, if_false,if_true,Nat.add_sub_cancel,zero_mul,add_zero,
      show ∀ i : ℕ, i+1-2=i-1 from fun _ => by omega]
    simpa only [sh,show n-2+1=n-1 by omega] using shift d (n-2) q x
  rw [← h,← e]
  simp only [row,U,mul_sum,sum_mul,sum_sub_distrib,mul_assoc]

variable {d n : ℕ} {a w t g : ℝ} {q y : ℕ → ℝ} (hd : 5 ≤ d)
include hd
lemma rowGood (hw : 0 ≤ w) (qp : ∀ i < n, 0 ≤ q i)
    (dom : ∀ i < n, w*sh q i + sh (sh q) i ≤ a*q i) (i : ℕ) (hi : i < n) :
    Good d (2*n) (row d n q a w i) := by
  have u : 0 ≤ w*sh q i := mul_nonneg hw (by unfold sh; split; exact le_rfl; exact qp _ (by omega))
  have v : 0 ≤ sh (sh q) i := by
    simp only [sh]; split
    · exact le_rfl
    · split; exact le_rfl; exact qp _ (by omega)
  have r := (product hd i (n+1) (by omega : i+(n+1) ≤ 2*n)).scale (sub_nonneg.mpr (dom i hi))
  have s : Good d (2*n) (fun x => w*sh q i *
      (P d i x*P d (n+1) x - P d (i-1) x*P d (n+2) x)) := by
    by_cases h : i=0
    · subst i; simpa [sh] using (Good.zero (d:=d) (k:=2*n))
    exact (balance hd i (n+1) (by omega) (by omega) (by omega : i+(n+1) ≤ 2*n+2)).scale u
  have z : Good d (2*n) (fun x => sh (sh q) i *
      (P d i x*P d (n+1) x - P d (i-2) x*P d (n+3) x)) := by
    by_cases h : 2 ≤ i
    · exact (twice hd i (n+1) (by omega) h (by omega : i+(n+1) ≤ 2*n+2)).scale v
    have e : sh (sh q) i = 0 := by simp [sh,show i-1=0 by omega]
    rw [e]
    simpa using (Good.zero (d:=d) (k:=2*n))
  exact ((r.add s).add z).eq fun x => by unfold row; ring

lemma lowerGood (hw : 0 ≤ w) (hn : 2 ≤ n)
    (qp : ∀ i < n, 0 ≤ q i) (yp : ∀ i < n, 0 ≤ y i) (gp : 0 ≤ g) (tp : 0 ≤ t)
    (dom : ∀ i < n, w*sh q i + sh (sh q) i ≤ a*q i) :
    Good d (2*n) (fun x =>
      U d y n x * (U d q n x + t*P d n x + P d (n+1) x) +
      g*P d n x * (U d q n x + t*P d n x) +
      (a*U d q n x * P d (n+1) x - w*U d q (n-1) x * P d (n+2) x -
        U d q (n-2) x * P d (n+3) x)) := by
  have l (j : ℕ) (hj : j ≤ n) : Good d (2*n)
      (fun x => P d j x * (U d q n x+t*P d n x)) := by
    have z := Good.sum (n:=n) (fun i x => q i * (P d j x*P d i x))
      (fun i hi => (product hd j i (by omega : j+i ≤ 2*n)).scale (qp i hi))
    refine (z.add ((product hd j n (by omega : j+n ≤ 2*n)).scale tp)).eq ?_
    intro x
    simp only [U,mul_add,mul_sum,mul_left_comm (P d j x)]
  have m := Good.sum (n:=n) (fun j x => y j * (P d j x * (U d q n x+t*P d n x+P d (n+1) x)))
    (fun j hj => (((l j (by omega)).add (product hd j (n+1) (by omega : j+(n+1) ≤ 2*n))).eq
      (g:=fun x => P d j x * (U d q n x+t*P d n x+P d (n+1) x))
      (fun x => (mul_add _ _ _).symm)).scale (yp j hj))
  have u := Good.sum (n:=n) (row d n q a w) (rowGood hd hw qp dom)
  refine ((m.add ((l n le_rfl).scale gp)).add u).eq ?_
  intro x
  rw [cut d n hn]
  simp only [U,sum_mul,mul_assoc]
end
end MonicOrder

namespace MonicOrder
noncomputable section
open Finset EvenZonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {d n : ℕ} {a w t g : ℝ} {q y : ℕ → ℝ} (hd : 5 ≤ d)
include hd

lemma evenGood (hn : 2 ≤ n) (hw : 0 ≤ w) (tp : 0 ≤ t)
    (qp : ∀ i < n, 0 ≤ q i) (eq : a = w*t+q (n-1)+C d (n+1) (n+3)) :
    Good d (2*n) (fun x =>
      a * P d (n+1) x * P d (n+1) x - w*t * P d n x * P d (n+2) x -
      q (n-1) * P d (n-1) x * P d (n+3) x -
      P d (n+1) x * P d (n+3) x + P d (2*n+4) x) := by
  have l := (balance hd (n+1) (n+1) (by omega) le_rfl (by omega : n+1+(n+1) ≤ 2*n+2)).scale
    (mul_nonneg hw tp)
  have m := (twice hd (n+1) (n+1) le_rfl (by omega) (by omega : n+1+(n+1) ≤ 2*n+2)).scale
    (qp (n-1) (by omega))
  have r := cap hd (n+1) (n+1) le_rfl (by omega) (by omega : n+1+(n+1) ≤ 2*n+2)
  refine ((l.add m).add r).eq ?_
  intro x
  rw [eq,Nat.add_sub_cancel,show n+1-2=n-1 by omega,show n+1+(n+1+2)=2*n+4 by omega]
  ring

lemma oddGood (hn : 2 ≤ n) (hw : 0 ≤ w) (tp : 0 ≤ t)
    (qp : ∀ i < n, 0 ≤ q i)
    (eq : g+a*t = w*q (n-1)+q (n-2)+w*C d (n+1) (n+2)+t*C d n (n+3)) :
    Good d (2*n) (fun x =>
      (g+a*t) * P d n x * P d (n+1) x - w*q (n-1) * P d (n-1) x * P d (n+2) x -
      q (n-2) * P d (n-2) x * P d (n+3) x -
      w * P d (n+1) x * P d (n+2) x - t * P d n x * P d (n+3) x +
      (w+t) * P d (2*n+3) x) := by
  have l := (balance hd n (n+1) (by omega) (by omega) (by omega : n+(n+1) ≤ 2*n+2)).scale
    (mul_nonneg hw (qp _ (by omega : n-1<n)))
  have m := (twice hd n (n+1) (by omega) hn (by omega : n+(n+1) ≤ 2*n+2)).scale
    (qp (n-2) (by omega))
  have r := (cap hd n (n+1) (by omega) (by omega) (by omega : n+(n+1) ≤ 2*n+2)).scale tp
  have s := (rem hd n (n+1) (by omega) (by omega : n+(n+1) ≤ 2*n+2)).scale hw
  refine (((l.add m).add r).add s).eq ?_
  intro x
  rw [eq,show n+(n+1+2)=2*n+3 by omega,show n+1+(n+1+1)=2*n+3 by omega]
  ring

lemma combine (hn : 2 ≤ n) (hw : 0 ≤ w) (tp : 0 ≤ t) (gp : 0 ≤ g)
    (qp : ∀ i < n, 0 ≤ q i) (yp : ∀ i < n, 0 ≤ y i)
    (dom : ∀ i < n, w*sh q i + sh (sh q) i ≤ a*q i)
    (e : a = w*t+q (n-1)+C d (n+1) (n+3))
    (o : g+a*t = w*q (n-1)+q (n-2)+w*C d (n+1) (n+2)+t*C d n (n+3)) :
    Good d (2*n) (fun x =>
      (U d q n x + t * P d n x + P d (n+1) x) *
      (U d y n x + g * P d n x + a * P d (n+1) x - w * P d (n+2) x - P d (n+3) x) +
      (w+t) * P d (2*n+3) x + P d (2*n+4) x) := by
  have low := lowerGood hd hw hn qp yp gp tp dom
  refine ((low.add (evenGood hd hn hw tp qp e)).add (oddGood hd hn hw tp qp o)).eq ?_
  intro x
  have h (i : ℕ) (u : 1 ≤ i) : U d q i x = U d q (i-1) x + q (i-1)*P d (i-1) x := by
    unfold U
    rw [← sum_range_succ,Nat.sub_add_cancel u]
  rw [h n (by omega),h (n-1) (by omega),show n-1-1=n-2 by omega]
  ring
end
end MonicOrder

namespace MonicOrder
noncomputable section
open Finset EvenZonal CompactRule
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
variable {d n : ℕ} {p t v a w : ℝ} (hd : 5 ≤ d)
include hd
lemma bup (i : ℕ) : 0 ≤ B d i := by
  have h : (5:ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)
lemma bcompare : Monotone (B d) := by
  intro i j ij
  have h : (5:ℝ) ≤ d := by exact_mod_cast hd
  have u : (i:ℝ) ≤ j := by exact_mod_cast ij
  unfold B
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (by linarith : 0 ≤ (d:ℝ)-2)]

def coeff (d : ℕ) (v : ℝ) (i : ℕ) := v*(h d i/mass d i)
lemma cdown (v : ℝ) (i : ℕ) : sh (coeff d v) i = B d i * coeff d v i := by
  cases i with
  | zero => simp [sh,B]
  | succ i =>
    have bp := bpos hd (Nat.succ_pos i)
    have mp := mpos hd i
    have ap := apos hd i
    have z : 0 < B d (i+1) := pos_of_mul_pos_left bp ap.le
    simp only [sh,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,coeff,h,mass,b]
    field_simp
lemma ceval (v : ℝ) (n : ℕ) (x : ℝ) :
    U d (coeff d v) n x = v*ker d n x := by
  simp only [U,coeff,ker,mul_assoc,mul_sum]

lemma cdom (hn : 2 ≤ n) (vp : 0 < v) (pp : 0 < p)
    (link : coeff d v n = p+t) (tb : B d n ≤ t) (hw : 0 ≤ w)
    (eq : a = w*t + coeff d v (n-1) + C d (n+1) (n+3)) :
    ∀ i < n, w*sh (coeff d v) i + sh (sh (coeff d v)) i ≤ a*coeff d v i := by
  have h : coeff d v (n-1) = B d n * (p+t) := by
    simpa only [sh,if_neg (by omega : n≠0),link] using cdown hd v n
  have c := (bpos hd (by omega : 0<n+3)).le.trans (cle hd n (n+2) (by omega))
  intro i hi
  have ci : 0 ≤ coeff d v i :=
    mul_nonneg vp.le (div_nonneg (hpos hd _).le (mpos hd _).le)
  have b1 := (bcompare hd hi.le).trans tb
  have b2 := bcompare hd (show i-1 ≤ n by omega)
  have y : sh (sh (coeff d v)) i = B d (i-1) * (B d i * coeff d v i) := by
    rw [← cdown hd]
    by_cases b : i=0
    · simp [b,sh]
    simp only [sh,if_neg b]
    exact cdown hd v (i-1)
  rw [y,cdown hd,eq,h,← mul_assoc,← mul_assoc]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ ci
  exact (add_le_add (mul_le_mul_of_nonneg_left b1 hw)
    (mul_le_mul b2 (by linarith : B d i ≤ p+t) (bup hd i) (bup hd n))).trans
      (le_add_of_nonneg_right c)

def nodal (d n : ℕ) (t v x : ℝ) :=
  P d (n+1) x + t*P d n x + v*ker d n x
def Y (d n : ℕ) (p v e r u : ℝ) (i : ℕ) :=
  e*coeff d v i + (if i=n-1 then b d n*((1+r)*p-u) else 0) +
    (if i=n-2 then p*b d n*b d (n-1) else 0)

lemma ysum (hn : 2 ≤ n) (p v e r u x : ℝ) :
    U d (Y d n p v e r u) n x = e*(v*ker d n x) +
      b d n*((1+r)*p-u)*P d (n-1) x+p*b d n*b d (n-1)*P d (n-2) x := by
  rw [← ceval hd]
  simp only [Y,U,add_mul,sum_add_distrib,ite_mul,zero_mul,mul_assoc,← mul_sum,
    sum_ite_eq',mem_range,if_pos (by omega : n-1<n),if_pos (by omega : n-2<n)]

lemma yidentity (hn : 2 ≤ n) (link : coeff d v n = p+t) (e r u : ℝ)
    (u0 : u = b d (n+1)+B d n*p-A d n*t) (x : ℝ) :
    U d (Y d n p v e r u) n x +
    (e*t+p*b d n-(1+r)*u-(t-1)*b d (n+1))*P d n x +
    (e-u-(1+r)*(t-1)-b d (n+2))*P d (n+1) x -
    (t+r)*P d (n+2) x - P d (n+3) x =
    (e+1+r-r*x-x^2)*nodal d n t v x := by
  have h1 := step hd (n+1) x
  have h2 := step hd (n+2) x
  have h3 := step hd (n-1) x
  rw [Nat.add_sub_cancel] at h1
  rw [show n+2-1=n+1 by omega] at h2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show n-1-1=n-2 by omega] at h3
  have rel : (x-1)*nodal d n t v x =
      P d (n+2) x+(t-1)*P d (n+1) x+u*P d n x-p*b d n*P d (n-1) x := by
    have z := congrArg (fun a => v*a) (CD hd n x)
    change v*((x-1)*ker d n x) = v*(h d n / mass d n * _) at z
    rw [← mul_assoc v (h d n/mass d n),show v*(h d n/mass d n)=p+t from link] at z
    rw [u0,nodal]
    linear_combination z + h1 + t*step hd n x + t*P d n x*splitA hd n
  rw [ysum hd hn]
  unfold nodal at rel ⊢
  linear_combination (x+1+r)*rel + h2 + (t-1)*h1 + u*step hd n x - p*b d n*h3
end
end MonicOrder

namespace MonicOrder
noncomputable section
open Finset EvenZonal CompactRule
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {d n : ℕ} {p t v r u D L e g : ℝ} (hd : 5 ≤ d)
include hd

lemma coefficients (hn : 2 ≤ n) (link : coeff d v n = p+t)
    (D0 : D = R d (2*n+4)-2*R d (n+1))
    (L0 : L = (p+t)*B d n) (u0 : u = b d (n+1)+L-t)
    (e0 : e = D+2*L+t^2+2*t*r-1-r)
    (g0 : g = e*t+p*b d n-(1+r)*u-(t-1)*b d (n+1))
    (eq : (D-b d (2*n+3)+2*L-3*t^2)*r =
      2*(t*(t^2+L+b d (2*n+3)-b d n)-L*B d (n-1))) :
    let a := e-u-(1+r)*(t-1)-b d (n+2)
    a = (t+r)*t+coeff d v (n-1)+C d (n+1) (n+3) ∧
    g+a*t = (t+r)*coeff d v (n-1)+coeff d v (n-2)+
      (t+r)*C d (n+1) (n+2)+t*C d n (n+3) := by
  have l : coeff d v (n-1) = L := by
    have s := cdown hd v n
    rw [sh,if_neg (by omega : n ≠ 0),link,mul_comm,← L0] at s
    exact s
  have m : coeff d v (n-2) = B d (n-1)*L := by
    have s := cdown hd v (n-1)
    rw [sh,if_neg (by omega : n-1≠0),l,show n-1-1=n-2 by omega] at s
    exact s
  have a1 : C d (n+1) (n+3) = D-b d (n+1)-b d (n+2) := by
    rw [C,show n+1+(n+3)=2*n+4 by omega,D0,rstep hd (n+2),rstep hd (n+1)]
    ring
  have a2 : C d (n+1) (n+2) = D-b d (2*n+3)-b d (n+1) := by
    rw [C,show n+1+(n+2)=2*n+3 by omega,D0,rstep hd (2*n+3),rstep hd (n+1)]
    ring
  have a3 : C d n (n+3) = D-b d (2*n+3)+b d n-b d (n+1)-b d (n+2) := by
    rw [C,show n+(n+3)=2*n+3 by omega,D0,rstep hd (2*n+3),rstep hd (n+2),
      rstep hd (n+1),rstep hd n]
    ring
  have a4 : (p+t)*b d n=L*(1-B d (n-1)) := by
    rw [b,L0,mul_assoc]
    linear_combination (p+t)*B d n*splitA hd (n-1)
  dsimp only
  rw [g0,e0,u0,l,m,a1,a2,a3]
  constructor
  · ring
  · linear_combination a4 - eq

lemma primal (hn : 2 ≤ n) (vp : 0 < v) (pp : 0 < p) (tp : 0 < t)
    (link : coeff d v n = p+t) (D0 : D = R d (2*n+4)-2*R d (n+1))
    (L0 : L = (p+t)*B d n) (u0 : u = b d (n+1)+L-t)
    (e0 : e = D+2*L+t^2+2*t*r-1-r)
    (g0 : g = e*t+p*b d n-(1+r)*u-(t-1)*b d (n+1))
    (eq : (D-b d (2*n+3)+2*L-3*t^2)*r =
      2*(t*(t^2+L+b d (2*n+3)-b d n)-L*B d (n-1)))
    (tb : B d n ≤ t) (rp : 0 ≤ r) (ep : 0 < e) (gp : 0 ≤ g) (up : u ≤ (1+r)*p) :
    Good d (2*n) (fun x => (e+1+r-r*x-x^2)*nodal d n t v x ^ 2 +
      (2*t+r)*P d (2*n+3) x + P d (2*n+4) x) := by
  have qp (i : ℕ) (_ : i < n) : 0 ≤ coeff d v i :=
    mul_nonneg vp.le (div_nonneg (hpos hd _).le (mpos hd _).le)
  have yp (i : ℕ) (hi : i < n) : 0 ≤ Y d n p v e r u i := by
    unfold Y
    have l := mul_nonneg ep.le (qp i hi)
    have b1 := bpos hd (show 0<n by omega)
    have b2 := bpos hd (show 0<n-1 by omega)
    have up' := sub_nonneg.mpr up
    split_ifs <;> positivity
  obtain ⟨even,odd⟩ := coefficients hd hn link D0 L0 u0 e0 g0 eq
  have hw := add_nonneg tp.le rp
  have dom := cdom hd hn vp pp link tb hw even
  refine (combine hd hn hw tp.le gp qp yp dom even odd).eq ?_
  intro x
  have f : u = b d (n+1)+B d n*p-A d n*t := by
    rw [u0,L0]
    linear_combination t*splitA hd n
  rw [g0,yidentity hd hn link e r u f x,ceval hd]
  unfold nodal
  ring
end
end MonicOrder

namespace MonicOrder
noncomputable section
open Finset EvenZonal CompactRule
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
variable {ι : Type} [Fintype ι] {d n m : ℕ} {w x : ι → ℝ} {α : ℝ}

def avg (w x : ι → ℝ) (α : ℝ) (f : ℝ → ℝ) : ℝ := α*f 1 + ∑ i, w i*f (x i)
def moment (w x : ι → ℝ) (α : ℝ) (d k : ℕ) :=
  α + ∑ i, w i*spherical_zonal_term d k (x i)
lemma convertμ (hd : 5 ≤ d) (k : ℕ) :
    μ w x α d k = h d k * moment w x α d k := by
  unfold μ CompactRule.M W moment
  simp only [pzero hd,h,one_mul,mul_add,mul_sum]
  rw [add_comm]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    unfold P
    ring
lemma average (hd : 5 ≤ d) (w x : ι → ℝ) (α : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    avg w x α (spherical_zonal_series d m f) =
      ∑ k ∈ range (m+1), f k * moment w x α d k := by
  unfold avg moment
  simp only [spherical_zonal_series_eq_sum_term,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=univ)]
  congr 1
  · apply sum_congr rfl
    intro k _
    rw [(spherical_zonal_term_one d k (by omega)).1]
    ring
  · apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    ring

lemma upper (hd : 5 ≤ d) (hw : ∀ i, 0 ≤ w i) (nodes : ∀ i, w i ≠ 0 → |x i| < 1)
    (zero : moment w x α d 0=1)
    (low : ∀ k, 1 ≤ k → k ≤ 2*n → moment w x α d k = 0)
    (pos : ∀ k, 2*n < k → k ≤ m → 0 ≤ moment w x α d k)
    (f : ℕ → ℝ) (hf : f 0=1) (ht : ∀ k, 2*n < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    α * spherical_zonal_series d m f 1 ≤ 1 := by
  calc
    _ ≤ avg w x α (spherical_zonal_series d m f) := by
      apply le_add_of_nonneg_right
      refine sum_nonneg ?_
      intro i _
      by_cases h : w i=0
      · simp [h]
      exact mul_nonneg (hw i) (hF _ (nodes i h).le)
    _ ≤ 1 := by
      rw [average hd,sum_range_succ',hf,zero,one_mul]
      apply add_le_of_nonpos_left
      apply sum_nonpos
      intro k hk
      by_cases b : k+1 ≤ 2*n
      · rw [low _ (by omega) b,mul_zero]
      · have l := mem_range.mp hk
        exact mul_nonpos_of_nonpos_of_nonneg (ht _ (by omega) (by omega)) (pos _ (by omega) (by omega))

def lift (d n : ℕ) (u : ℕ → ℝ) (T : ℝ) (k : ℕ) :=
  (if k ≤ 2*n then u k else if k=2*n+3 then -T else if k=2*n+4 then -1 else 0)*h d k
lemma lift_eval {u : ℕ → ℝ} {T : ℝ} {F : ℝ → ℝ}
    (rep : ∀ z, (∑ i ∈ range (2*n+1), u i * P d i z) =
      F z + T*P d (2*n+3) z + P d (2*n+4) z) (z : ℝ) :
    spherical_zonal_series d (2*n+4) (lift d n u T) z = F z := by
  rw [spherical_zonal_series_eq_sum_term,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_succ]
  have e : (∑ i ∈ range (2*n+1), lift d n u T i * spherical_zonal_term d i z) =
      F z + T*P d (2*n+3) z + P d (2*n+4) z := by
    rw [← rep]
    apply sum_congr rfl
    intro i hi
    have l := mem_range.mp hi
    rw [lift,if_pos (by omega : i ≤ 2*n),P,mul_assoc]
  rw [e]
  simp [lift,P]
  <;> ring

lemma normalize (hd : 5 ≤ d) (ap : 0 < α)
    (zero : moment w x α d 0=1)
    (low : ∀ k, 1 ≤ k → k ≤ 2*n → moment w x α d k = 0)
    (z3 : moment w x α d (2*n+3)=0) (z4 : moment w x α d (2*n+4)=0)
    {F : ℝ → ℝ} {T : ℝ} (tp : 0<T)
    (rep : Good d (2*n) (fun z => F z + T*P d (2*n+3) z + P d (2*n+4) z))
    (fp : ∀ z, |z| ≤ 1 → 0 ≤ F z) (ep : 0 < F 1) (roots : ∀ i, w i ≠ 0 → F (x i)=0) :
    ∃ f : ℕ → ℝ, f 0 = 1 ∧ (∀ k, 1 ≤ k → k ≤ 2*n → 0 ≤ f k) ∧
      f (2*n+1) = 0 ∧ f (2*n+2) = 0 ∧ f (2*n+3) < 0 ∧ f (2*n+4) < 0 ∧
      (∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (2*n+4) f z) ∧
      (∀ i, w i ≠ 0 → spherical_zonal_series d (2*n+4) f (x i) = 0) ∧
      α * spherical_zonal_series d (2*n+4) f 1 = 1 := by
  obtain ⟨u,up,hr⟩ := rep
  let b := lift d n u T
  have val : spherical_zonal_series d (2*n+4) b = F := funext (lift_eval (F:=F) hr)
  have a : b (2*n+1) = 0 := by simp [b,lift]
  have c : b (2*n+2) = 0 := by simp [b,lift]
  have l : α * F 1 = b 0 := by
    have z : (∑ i, w i*F (x i)) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases e : w i=0
      · rw [e,zero_mul]
      rw [roots i e,mul_zero]
    have e := average hd w x α (2*n+4) b
    rw [val,avg,z,add_zero,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
      a,c,z3,z4,sum_range_succ',zero] at e
    have v : (∑ i ∈ range (2*n), b (i+1)*moment w x α d (i+1))=0 := by
      refine sum_eq_zero ?_
      intro i hi
      rw [low _ (by omega) (mem_range.mp hi),mul_zero]
    simpa only [v,mul_zero,zero_mul,mul_one,add_zero,zero_add] using e
  have bp : 0 < b 0 := l ▸ mul_pos ap ep
  let f := fun k => b k / b 0
  have fval (z : ℝ) : spherical_zonal_series d (2*n+4) f z = F z / b 0 := by
    have s : spherical_zonal_series d (2*n+4) b z = F z := congrFun val z
    rw [← s,spherical_zonal_series_eq_sum_term,spherical_zonal_series_eq_sum_term,sum_div]
    exact sum_congr rfl fun k _ => by unfold f; ring
  refine ⟨f,div_self bp.ne',?_,by simp [f,a],by simp [f,c],?_,?_,?_,?_,?_⟩
  · intro k _ hk
    apply div_nonneg _ bp.le
    rw [show b k = u k*h d k by simp [b,lift,hk]]
    exact mul_nonneg (up k) (hpos hd k).le
  · apply div_neg_of_neg_of_pos _ bp
    have hb := hpos hd (2*n+3)
    simp [b,lift]
    positivity
  · apply div_neg_of_neg_of_pos _ bp
    simpa [b,lift] using hpos hd (2*n+4)
  · intro z hz
    rw [fval]
    exact div_nonneg (fp z hz) bp.le
  · intro i hi
    rw [fval,roots i hi,zero_div]
  · rw [fval,← mul_div_assoc,l,div_self bp.ne']
end
end MonicOrder

open EvenZonal CompactRule MonicOrder Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem spherical_design_lp_two_mode_sign_test (n d : ℕ) (hn : 4 ≤ n) (h5 : 5 ≤ d)
    (p t r : ℝ) (pp : 0 < p) (pa : p < A d n) (tp : 0 < t) (tu : t < 1)
    (tb : B d n ≤ t) (rp : 0 ≤ r) :
    let D := R d (2*n+4)-2*R d (n+1)
    let q := A d n*(p+t)-t*p-b d (n+1)
    let L := (p+t)*B d n
    let u := b d (n+1)+L-t
    let e := D+2*L+t^2+2*t*r-1-r
    0 < q →
    (D-b d (2*n+3)+B d n*p-A d n*t)*p = (1-t)*(q+b d (n+1)) →
    (D-b d (n+1)+B d n*p-A d n*t)*q+b d (n+1)*b d (n+2) =
      (1-t)*(D-b d (n+1)-b d (2*n+3))*p+b d n*p^2 →
    (D-b d (2*n+3)+2*L-3*t^2)*r =
      2*(t*(t^2+L+b d (2*n+3)-b d n)-L*B d (n-1)) →
    0 < e → u ≤ (1+r)*p → 0 ≤ e*t+p*b d n-(1+r)*u-(t-1)*b d (n+1) →
    ∃ (f : ℕ → ℝ) (α : ℝ) (w x : Fin (n+1) → ℝ),
      0 < α ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≠ 0 → |x i| < 1) ∧
      f 0 = 1 ∧ (∀ k, 1 ≤ k → k ≤ 2*n → 0 ≤ f k) ∧
      f (2*n+1) = 0 ∧ f (2*n+2) = 0 ∧ f (2*n+3) < 0 ∧ f (2*n+4) < 0 ∧
      (∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d (2*n+4) f z) ∧
      (∀ i, w i ≠ 0 → spherical_zonal_series d (2*n+4) f (x i) = 0) ∧
      α*spherical_zonal_series d (2*n+4) f 1 = 1 ∧
      let m := fun k => α+∑ i, w i*spherical_zonal_term d k (x i)
      m 0=1 ∧ (∀ k, 1 ≤ k → k ≤ 2*n → m k=0) ∧
      0 < m (2*n+1) ∧ 0 < m (2*n+2) ∧ m (2*n+3)=0 ∧ m (2*n+4)=0 ∧
      (∀ j, j ≤ 2*n+4 → ∀ g : ℕ → ℝ, g 0 = 1 →
        (∀ k, 2*n < k → k ≤ j → g k ≤ 0) →
        (∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d j g z) →
        spherical_zonal_series d j g 1 ≤ spherical_zonal_series d (2*n+4) f 1) ∧
      ((∀ k, 2*n+4 < k → 0 ≤ m k) →
        IsGreatest (spherical_design_lp_values d (2*n)) (spherical_zonal_series d (2*n+4) f 1)) := by
  intro D q L u e qp first second eq ep up gp
  have D0 : D = R d (2*n+4)-2*R d (n+1) := rfl
  have q0 : q = A d n*(p+t)-t*p-b d (n+1) := rfl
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
  obtain ⟨w,x,wp,base,last,roots,_⟩ := rule (n:=n) h5 α t v ap.le small hv
  have rr := last n le_rfl
  rw [if_pos rfl] at rr
  obtain ⟨low,lows⟩ := exactLow w x α h5 base
  obtain ⟨m1,m2,m3,m4⟩ := finite_moments h5 hn w x α vl base rr roots D0 q0 first second
  have nodes := fun i hi => inside h5 hn pp pa tp tu vp vl (roots i hi)
  have conv (k : ℕ) : μ w x α d k = h d k * moment w x α d k := convertμ h5 k
  rw [conv,h,one_mul] at low
  have zero (k : ℕ) (z : μ w x α d k = 0) : moment w x α d k = 0 := by
    rw [conv] at z
    exact (mul_eq_zero.mp z).resolve_left (hpos h5 _).ne'
  have ml := fun k hk hl => zero k (lows k hk hl)
  have z3 := zero _ m3
  have z4 := zero _ m4
  have l1 : 0 < moment w x α d (2*n+1) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+1)).le
    rw [← conv,m1]; positivity
  have l2 : 0 < moment w x α d (2*n+2) := by
    apply pos_of_mul_pos_right _ (hpos h5 (2*n+2)).le
    rw [← conv,m2]; positivity
  let F := fun z => (e+1+r-r*z-z^2)*nodal d n t v z ^ 2
  have Fp (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ F z := by
    have za := abs_le.mp hz
    have z2 : z^2 ≤ 1 := by nlinarith
    exact mul_nonneg (by nlinarith [mul_le_mul_of_nonneg_left za.2 rp] :
      0 ≤ e+1+r-r*z-z^2) (sq_nonneg _)
  have F1 : 0 < F 1 := by
    have h : nodal d n t v 1 = Z := by
      rw [nodal,pone h5,pone h5]
      have c : ker d n 1 = K d n := by
        unfold ker K
        apply sum_congr rfl
        intro i _
        rw [pone h5]; ring
      rw [c]
    unfold F
    rw [h,show e+1+r-r*1-1^2=e by ring]
    positivity
  have F0 (i : Fin (n+1)) (hi : w i≠0) : F (x i)=0 := by
    simp only [F,nodal,roots i hi,zero_pow (by decide : 2≠0),mul_zero]
  have rep := primal h5 (by omega : 2 ≤ n) vp pp tp (show coeff d v n = p+t from vl)
    D0 (show L=(p+t)*B d n from rfl) (show u=b d (n+1)+L-t from rfl)
    (show e=D+2*L+t^2+2*t*r-1-r from rfl) rfl eq tb rp ep gp up
  obtain ⟨f,f0,fp,f1,f2,f3,f4,fz,contact,fv⟩ :=
    MonicOrder.normalize h5 ap low ml z3 z4 (show 0 < 2*t+r by positivity)
      (F:=F) rep Fp F1 F0
  refine ⟨f,α,w,x,ap,wp,nodes,f0,fp,f1,f2,f3,f4,fz,contact,fv,?_⟩
  intro m
  have small (k : ℕ) (hk : 2*n<k) (hu : k ≤ 2*n+4) : 0 ≤ moment w x α d k := by
    rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
    · exact l1.le
    · exact l2.le
    · exact z3.ge
    · exact z4.ge
  refine ⟨low,ml,l1,l2,z3,z4,?_,?_⟩
  · intro j hj g g0 gt gz
    apply le_of_mul_le_mul_left _ ap
    rw [fv]
    exact MonicOrder.upper h5 wp nodes low ml (fun k hk hu => small k hk (hu.trans hj)) g g0 gt gz
  · intro mh
    constructor
    · refine ⟨2*n+4,f,f0,?_,fz,rfl⟩
      intro k hk hu
      rcases (by omega : k=2*n+1 ∨ k=2*n+2 ∨ k=2*n+3 ∨ k=2*n+4) with rfl|rfl|rfl|rfl
      · exact f1.le
      · exact f2.le
      · exact f3.le
      · exact f4.le
    · rintro _ ⟨j,g,g0,gt,gz,rfl⟩
      apply le_of_mul_le_mul_left _ ap
      rw [fv]
      exact MonicOrder.upper h5 wp nodes low ml
        (fun k hk _ => if h : k ≤ 2*n+4 then small k hk h else mh k (by omega)) g g0 gt gz
