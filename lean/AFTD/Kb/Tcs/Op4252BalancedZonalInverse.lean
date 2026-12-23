import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# op4252_balanced_zonal_inverse

Topic: combinatorics   Node: 366c272b966b

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Let d≥5 and j≥0 be natural, D=d−2 and Z_i the normalized spherical zonal modes in dimension d. With E(j,i)=BalancedZonal.ev D j i and O(j,i)=BalancedZonal.od D j i, for every real x we have Z_(2j)(x)=∑_(i=0)^j E(j,i) Z_i(x)² and Z_(2j+1)(x)=∑_(i=0)^j O(j,i) Z_i(x) Z_(i+1)(x). For any natural n≥512 with n²≤2d and n+10≤j≤3n take a real sequence u on naturals with |u_i|≤1 for i≤n and |u_i|≤3·16^(n+1−i) for n<i≤j. Then |∑_(i=0)^j E(j,i)u_i|≤1/2 and |∑_(i=0)^j O(j,i)u_i|≤1.
-/

namespace BalancedZonal
open Finset
noncomputable section
set_option maxRecDepth 5500
set_option maxHeartbeats 4800000

def K (D j : ℝ) := (D+2*j)*(D+2*j+1)/(D+4*j+2)
def B (D j : ℝ) := (2*j+2)*(2*j+1)/(D+4*j+2)
def top (D j : ℝ) := (D+j)^2*(D+4*j)*(D+4*j+2)/((D+2*j)^3*(D+2*j+1))
def U (D j i : ℝ) :=
  (D+i)*(D+2*j+2*i)*(j+1)*(D+2*i+1)/((D+2*i)*(D+2*j)*(D+j+i+1)*(i+1))
def V (D j i : ℝ) :=
  (j+1)^2*(D-2*j+2*i)*(D+2*j+2*i)/((D+2*j)^2*(j-i+1)*(D+j+i+1))
def R (D j i : ℝ) :=
  (D-2*j+2*i+2)*(D+j+i+1)*(D+2*i)*(i+1)^2 /
  ((j-i)*(D+2*j+2*i)*(D+2*i+2)*(D+i)^2)
def F (D j i : ℝ) := (D+2*j+2*i)*(D+i)/(D+2*i)
def G (D j i : ℝ) := (2*j-D-2*i)*i/(D+2*i)
def H (D j i : ℝ) := i*(j+1)*(D-2*j+2*i)*(D+2*i-1)/((D+2*j)*(D+2*i)*(j-i+1))
def ev (D : ℝ) : ℕ → ℕ → ℝ
  | 0,i => if i=0 then 1 else 0
  | j+1,i => if i=j+1 then top D j * ev D j j else -V D j i * ev D j i
def od (D : ℝ) (j i : ℕ) := U D j i * ev D j i

variable {D : ℝ} {i j : ℕ}

lemma coef_diag {y : ℝ} (hd : 0< D) (hy : 0≤ y) :
    V D y y=R D (y+1) y*top D y ∧
    F D y y=(D+2*y)*U D y y ∧ K D y*top D y=(D+y)*U D y y := by
  unfold V R top F U K
  rw [show y-y+1=1 by ring,show y+1-y=1 by ring]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

lemma coef_step {x y : ℝ} (hd : 0< D) (hx : 0≤ x) (hy : x< y) :
    V D y x * R D y x = R D (y+1) x * V D y (x+1) ∧
    (F D y x-(D+2*y)*U D y x)*R D y x=G D y (x+1) ∧
    H D y (x+1)=(D+x)*U D y x*R D y x := by
  have h := sub_pos.mpr hy
  have yp := hx.trans_lt hy
  unfold V R F G U H
  rw [show y-(x+1)+1=y-x by ring,show y+1-x=y-x+1 by ring]
  constructor
  · field_simp
    <;> ring
  constructor <;> field_simp <;> ring

lemma coef_even {x y : ℝ} (hd : 0< D) (hx : 0≤ x) (hy : x≤ y) :
    K D y * V D y x + B D y = (x+1)*U D y x + H D y x := by
  have h := sub_nonneg.mpr hy
  have yp := hx.trans hy
  unfold K V B U H
  field_simp
  <;> ring

lemma ratio (hd : 0< D) (hi : i< j) :
    ev D j i = -R D j i * ev D j (i+1) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [ev,if_neg (by omega : i≠j+1),ev]
    push_cast
    by_cases e : i=j
    · subst i
      rw [if_pos rfl,(coef_diag hd (Nat.cast_nonneg j)).1]
      ring
    rw [if_neg e,ih (by omega : i< j)]
    have h := (coef_step hd (Nat.cast_nonneg i) (by exact_mod_cast (show i< j by omega) : (i:ℝ)< j)).1
    linear_combination ev D j (i+1) * h

lemma odd_row (hd : 0< D) (hi : i< j) :
    ev D j i*F D j i + ev D j (i+1)*G D j (i+1) = (D+2*j)*od D j i := by
  unfold od
  rw [ratio hd hi]
  have h := (coef_step hd (Nat.cast_nonneg i) (by exact_mod_cast hi : (i:ℝ)< j)).2.1
  linear_combination -ev D j (i+1)*h

lemma even_row (hd : 0< D) (hi : i≤ j) :
    K D j * ev D (j+1) i =
    B D j * ev D j i - (i+1:ℝ)*od D j i - H D j i * ev D j i := by
  unfold od
  rw [ev,if_neg (by omega : i≠j+1)]
  have h := coef_even hd (Nat.cast_nonneg i) (by exact_mod_cast hi : (i:ℝ)≤ j)
  linear_combination -ev D j i*h

lemma prev (hd : 0< D) (hi : i< j) :
    -H D j (i+1) * ev D j (i+1) = (D+i)*od D j i := by
  unfold od
  rw [ratio hd hi,(coef_step hd (Nat.cast_nonneg i) (by exact_mod_cast hi : (i:ℝ)< j)).2.2]
  ring

local notation "Z" => spherical_zonal_term
variable {d : ℕ}

lemma ladder (hd : 5≤ d) (hi : D=(d:ℝ)-2) (i : ℕ) (x : ℝ) :
    (D+2*i)*(x*Z d i x)=(D+i)*Z d (i+1) x+i*Z d (i-1) x ∧
    (1-x^2)*deriv (Z d i) x = i*(Z d (i-1) x-x*Z d i x) ∧
    (1-x^2)*deriv (Z d i) x = (D+i)*(x*Z d i x-Z d (i+1) x) := by
  obtain ⟨l,r⟩ := op4040_zonal_lowering d (by omega) i x
  subst D
  exact ⟨by linear_combination -r,l,by linear_combination l+r⟩

lemma applyEven (hd : 5≤ d) (hi : D=(d:ℝ)-2) (j i : ℕ) (x : ℝ) :
    (D+2*j)*x*(Z d i x*Z d i x) -
      (1-x^2)*(deriv (Z d i) x*Z d i x+Z d i x*deriv (Z d i) x) =
    F D j i*(Z d i x*Z d (i+1) x)+G D j i*(Z d (i-1) x*Z d i x) := by
  have dp : 0< D := by
    rw [hi]
    have : (5:ℝ)≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨a,b,_⟩ := ladder hd hi i x
  unfold F G
  field_simp
  <;> linear_combination (D+2*j+2*i)*Z d i x*a - 2*(D+2*i)*Z d i x*b

lemma applyOdd (hd : 5≤ d) (hi : D=(d:ℝ)-2) (i : ℕ) (x : ℝ) :
    (D-1)*x*(Z d i x*Z d (i+1) x) -
      (1-x^2)*(deriv (Z d i) x*Z d (i+1) x+Z d i x*deriv (Z d (i+1)) x) =
    (D+i)*(Z d (i+1) x*Z d (i+1) x) - (i+1:ℝ)*(Z d i x*Z d i x) := by
  have a := (ladder hd hi i x).2.2
  have b := (ladder hd hi (i+1) x).2.1
  rw [Nat.add_sub_cancel,Nat.cast_succ] at b
  linear_combination -Z d (i+1) x*a-Z d i x*b

lemma fromOdd (hd : 5≤ d) (hi : D=(d:ℝ)-2) (j : ℕ) (x : ℝ) :
    (D-1)*x*Z d (2*j+1) x-(1-x^2)*deriv (Z d (2*j+1)) x =
    K D j*Z d (2*(j+1)) x - B D j*Z d (2*j) x := by
  obtain ⟨a,b,_⟩ := ladder hd hi (2*j+1) x
  rw [Nat.add_sub_cancel,show 2*j+1+1=2*(j+1) by omega] at a
  rw [Nat.add_sub_cancel] at b
  push_cast at a b
  have dp : 0< D := by
    rw [hi]
    have : (5:ℝ)≤ d := by exact_mod_cast hd
    linarith
  unfold K B
  field_simp
  <;> linear_combination (D+2*j)*a-(D+4*j+2)*b

lemma applySeries (d k m : ℕ) (a : ℕ → ℝ) (e : ℕ)
    (h : ∀ x, Z d k x = ∑ i ∈ range (m+1), a i*(Z d i x*Z d (i+e) x))
    (L x : ℝ) :
    L*x*Z d k x-(1-x^2)*deriv (Z d k) x =
    ∑ i ∈ range (m+1),a i*(L*x*(Z d i x*Z d (i+e) x)-
      (1-x^2)*(deriv (Z d i) x*Z d (i+e) x+Z d i x*deriv (Z d (i+e)) x)) := by
  have f : HasDerivAt (fun t => ∑ i ∈ range (m+1),a i*(Z d i t*Z d (i+e) t))
      (∑ i ∈ range (m+1),a i*(deriv (Z d i) x*Z d (i+e) x+
        Z d i x*deriv (Z d (i+e)) x)) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (((ZonalShift.smooth d i x).hasDerivAt.mul
      (ZonalShift.smooth d (i+e) x).hasDerivAt).const_mul (a i))
  have u : Z d k = fun t => ∑ i ∈ range (m+1),a i*(Z d i t*Z d (i+e) t) := funext h
  rw [← u] at f
  rw [f.deriv,h x,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma oddSum (hd : 0< D) (j : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ range (j+1), ev D j i*(F D j i*w i+G D j i*w (i-1))) =
    (D+2*j)*∑ i ∈ range (j+1),od D j i*w i := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ' (fun i => ev D j i * (G D j i * w (i-1)))]
  simp only [Nat.cast_zero,show G D j 0=0 by simp [G],zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
  rw [sum_range_succ,add_right_comm,← sum_add_distrib,sum_range_succ,mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [Nat.cast_succ]
    linear_combination w i * odd_row hd (mem_range.mp hi)
  unfold od
  rw [(coef_diag hd (Nat.cast_nonneg j)).2.1]
  ring

lemma evenSum (hd : 0< D) (j : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ range (j+1),od D j i*((D+i)*w (i+1)-(i+1:ℝ)*w i)) +
    B D j*(∑ i ∈ range (j+1),ev D j i*w i) =
    K D j*(∑ i ∈ range (j+1+1),ev D (j+1) i*w i) := by
  have a : (∑ i ∈ range j, od D j i*((D+i)*w (i+1))) =
      ∑ i ∈ range (j+1), -H D j i*ev D j i*w i := by
    rw [sum_range_succ' (fun i => -H D j i*ev D j i*w i)]
    simp only [Nat.cast_zero,show H D j 0=0 by simp [H],neg_zero,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_succ,prev hd (mem_range.mp hi)]
    ring
  have b : od D j j*((D+j)*w (j+1)) = K D j*(ev D (j+1) (j+1)*w (j+1)) := by
    rw [ev,if_pos rfl,od]
    linear_combination -ev D j j*w (j+1)*(coef_diag hd (Nat.cast_nonneg j)).2.2
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_range_succ,a,b]
  rw [sum_range_succ (fun i => ev D (j+1) i*w i),mul_add]
  rw [add_sub_right_comm,add_right_comm]
  congr 1
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  linear_combination -w i * even_row hd (Nat.le_of_lt_succ (mem_range.mp hi))

def evenLaw (d : ℕ) (D : ℝ) (j : ℕ) := ∀ x, Z d (2*j) x =
  ∑ i ∈ range (j+1),ev D j i*(Z d i x*Z d i x)
def oddLaw (d : ℕ) (D : ℝ) (j : ℕ) := ∀ x, Z d (2*j+1) x =
  ∑ i ∈ range (j+1),od D j i*(Z d i x*Z d (i+1) x)

lemma rise (hd : 5≤ d) (hi : D=(d:ℝ)-2) (dp : 0< D) (p : evenLaw d D j) : oddLaw d D j := by
  intro x
  have v := (ladder hd hi (2*j) x).2.2
  push_cast at v
  have r := applySeries d (2*j) j (ev D j) 0 p (D+2*j) x
  simp only [Nat.add_zero,applyEven hd hi j] at r
  have f := oddSum dp j (fun i => Z d i x*Z d (i+1) x)
  have g (i : ℕ) : G D j i*(Z d (i-1) x*Z d (i-1+1) x) =
      G D j i*(Z d (i-1) x*Z d i x) := by
    cases i with
    | zero => simp [G]
    | succ i => simp
  simp only [g] at f
  apply (mul_right_inj' (by positivity : (D+2*j:ℝ)≠0)).mp
  linear_combination v+r+f

lemma nextEven (hd : 5≤ d) (hi : D=(d:ℝ)-2) (dp : 0< D)
    (p : evenLaw d D j) (q : oddLaw d D j) : evenLaw d D (j+1) := by
  intro x
  have r := applySeries d (2*j+1) j (od D j) 1 q (D-1) x
  simp only [applyOdd hd hi,fromOdd hd hi,p x] at r
  have f := evenSum dp j (fun i => Z d i x*Z d i x)
  apply (mul_right_inj' (by unfold K; positivity : K D j ≠ 0)).mp
  linear_combination r+f
end
end BalancedZonal

open BalancedZonal Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
lemma BalancedZonal.expand (d : ℕ) (hd : 5≤ d) (j : ℕ) :
    let D := (d:ℝ)-2
    (∀ x, spherical_zonal_term d (2*j) x =
      ∑ i ∈ range (j+1),ev D j i*(spherical_zonal_term d i x*spherical_zonal_term d i x)) ∧
    (∀ x, spherical_zonal_term d (2*j+1) x =
      ∑ i ∈ range (j+1),od D j i*(spherical_zonal_term d i x*spherical_zonal_term d (i+1) x)) := by
  intro D
  have dp : 0< D := by
    have : (5:ℝ)≤ d := by exact_mod_cast hd
    unfold D
    linarith
  have a : evenLaw d D j := by
    induction j with
    | zero =>
      intro x
      simp [ev,(spherical_zonal_term_one d 0 (by omega)).2]
    | succ j ih => exact nextEven hd rfl dp ih (rise hd rfl dp ih)
  exact ⟨a,rise hd rfl dp a⟩

namespace BalancedZonal
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5800
def cost (D : ℝ) (j i : ℕ) := |ev D j i| *((j+1:ℝ)/(i+1:ℝ))
def budget (n i : ℕ) : ℝ :=
  if i≤ n then 1 else 3*(1/16:ℝ)^(i-(n+1))
lemma cpos (D : ℝ) (j i : ℕ) : 0≤ cost D j i := by unfold cost; positivity
lemma bpos (n i : ℕ) : 0≤ budget n i := by unfold budget; split_ifs <;> positivity
variable {i j n : ℕ} {D x y : ℝ}

lemma topBound (dp : 0< D) (yp : 0≤ y) :
    top D y ≤ 1+(2*y+1)/D := by
  unfold top
  field_simp
  <;> rw [← sub_nonneg]
  <;> ring_nf
  <;> positivity

lemma costTop (dp : 0< D) (j : ℕ) :
    cost D j j ≤ Real.exp ((j:ℝ)^2/D) := by
  have b (j : ℕ) : |ev D j j| ≤ Real.exp ((j:ℝ)^2/D) := by
    induction j with
    | zero => simp [ev]
    | succ j ih =>
      rw [ev,if_pos rfl,abs_mul,abs_of_nonneg (show 0≤ top D j by unfold top; positivity)]
      have h : top D j ≤ Real.exp ((2*j+1)/D) := by
        apply (topBound dp (Nat.cast_nonneg j)).trans
        linarith only [Real.add_one_le_exp ((2*j+1)/D)]
      apply (mul_le_mul h ih (abs_nonneg _) (Real.exp_pos _).le).trans
      rw [← Real.exp_add,Nat.cast_succ]
      exact le_of_eq (by congr 1; ring)
  simpa [cost,div_self (show (j:ℝ)+1≠0 by positivity)] using b j

lemma factors (hd : 0< D) (hx : 0≤ x) (hxy : x≤ y) :
    1≤(y+1)/(x+1) ∧ 0≤ U D y x ∧ U D y x≤2*((y+1)/(x+1)) := by
  have hy := hx.trans hxy
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),by unfold U; positivity,?_⟩
  unfold U
  field_simp
  have a : D+x≤ D+2*x := by linarith
  have b : D+2*y+2*x≤2*(D+2*y) := by linarith
  have c : D+2*x+1≤ D+y+x+1 := by linarith
  linarith only [mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c
    (by positivity) (by positivity)]

lemma ratioBound (dp : 0< D) (xp : 0≤ x) (xy : x+1≤ y) (yd : 2*y< D) :
    0< R D y x ∧
    R D y x*((y+1)/(x+1)) ≤ (y*(y+1)/D)/(y-x)*((y+1)/(x+1+1)) := by
  have yp : 0< y := by linarith
  have h : 0< y-x := by linarith
  have v : 0< D-2*y+2*x+2 := by linarith
  constructor
  · unfold R; positivity
  have a : D-2*y+2*x+2≤ D+x := by linarith
  have b : D+y+x+1≤ D+2*y+2*x := by linarith
  have c : D+2*x≤ D+2*x+2 := by linarith
  have f := mul_le_mul (mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c
      (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul xy (show x+1+1≤ y+1 by linarith) (by positivity) (by positivity))
      (show D≤ D+x by linarith) dp.le (by positivity)) (by positivity) (by positivity)
  unfold R
  field_simp
  <;> linarith only [f]

lemma near (dp : 0< D) (hj : 2*(j:ℝ)< D) (hi : i< j) :
    cost D j i ≤ ((j:ℝ)*(j+1)/D)/((j:ℝ)-i) * cost D j (i+1) := by
  have ⟨p,q⟩ := ratioBound dp (Nat.cast_nonneg i) (by exact_mod_cast hi) hj
  unfold cost
  rw [ratio dp hi,abs_mul,abs_neg,abs_of_pos p,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left q (abs_nonneg (ev D j (i+1)))]

lemma near0 (dp : 0< D) (hj : 2*(j:ℝ)< D) (hi : i< j)
    (h : (j:ℝ)*(j+1)≤(9/4)*D) :
    cost D j i ≤ ((9/4)/((j:ℝ)-i))*cost D j (i+1) := by
  apply (near dp hj hi).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((div_le_iff₀ dp).mpr h)
    (sub_nonneg.mpr (by exact_mod_cast hi.le))) (cpos _ _ _)

def startRat : ℕ → ℚ
 | 0 => 2
 | k+1 => startRat k*((9/4)/(10-(k:ℚ))) + 3*(1/16:ℚ)^k
lemma startSmall : (startRat 10:ℝ)*27≤1/2 := by
  have a : startRat 10*27≤1/2 := by decide +kernel
  have b := (Rat.cast_le (K:=ℝ)).mpr a
  push_cast at b
  exact b

lemma initial (hn : 512≤ n) (hd : (49/100)*(n:ℝ)^2 ≤ D) :
    ∑ i ∈ range (n+10+1),cost D (n+10) i*budget n i ≤ 1/2 := by
  let j := n+10
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have dp : 0< D := by nlinarith
  have nj : (j:ℝ)=(n:ℝ)+10 := by unfold j; push_cast; rfl
  have h : (j:ℝ)*(j+1)≤(9/4)*D := by nlinarith
  have hj : 2*(j:ℝ)< D := by nlinarith
  let f := fun i => cost D j i*budget n i
  have low (k : ℕ) (hk : k≤ n) : ∑ i ∈ range (k+1),f i ≤ 2*cost D j k := by
    induction k with
    | zero =>
      simp [f,budget]
      linarith only [cpos D j 0]
    | succ k ih =>
      rw [sum_range_succ]
      have y := near0 dp hj (show k< j by unfold j; omega) h
      have diff : 10≤(j:ℝ)-k := by
        have : (k:ℝ)≤ n := by exact_mod_cast (by omega : k≤ n)
        linarith
      have t : (9/4)/((j:ℝ)-k) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have z := y.trans (mul_le_mul_of_nonneg_right t (cpos D j (k+1)))
      have e : f (k+1)=cost D j (k+1) := by simp [f,budget,hk]
      linarith only [z,e,ih (by omega)]
  have mid (k : ℕ) (hk : k≤10) :
      0≤(startRat k:ℝ) ∧ ∑ i ∈ range (n+k+1), f i ≤ startRat k * cost D j (n+k) := by
    induction k with
    | zero => simpa [startRat] using And.intro (by norm_num : (0:ℝ)≤2) (low n le_rfl)
    | succ k ih =>
      obtain ⟨pp,u⟩ := ih (by omega)
      have y := near0 dp hj (show n+k< j by unfold j; omega) h
      have e : (j:ℝ)-((n+k:ℕ):ℝ)=10-(k:ℝ) := by push_cast; linarith
      rw [e] at y
      have v := mul_le_mul_of_nonneg_left y pp
      have e1 : f (n+(k+1)) = cost D j (n+k+1)*(3*(1/16:ℝ)^k) := by
        simp only [f,budget,if_neg (by omega : ¬n+(k+1)≤ n),show n+(k+1)-(n+1)=k by omega]
        rfl
      have sp : (0:ℝ)<10-k := by
        have : (k:ℝ)<10 := by exact_mod_cast (show k<10 by omega)
        linarith
      rw [startRat,sum_range_succ,e1]
      push_cast
      constructor
      · positivity
      change (∑ i ∈ range (n+k+1), f i) + cost D j (n+k+1)*(3*(1/16:ℝ)^k) ≤
        _ * cost D j (n+k+1)
      linarith only [u,v]
  obtain ⟨p,e⟩ := mid 10 le_rfl
  have t : cost D j j ≤ 27 := by
    apply (costTop dp j).trans
    have k : (j:ℝ)^2/D ≤ 3 := (div_le_iff₀ dp).mpr (by nlinarith)
    apply (Real.exp_le_exp.mpr k).trans
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1≤3 by linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
  exact e.trans ((mul_le_mul_of_nonneg_left t p).trans startSmall)

def Wratio (D y x : ℝ) :=
  (D+x)^2*(y+1)^2*(D+2*y+2*x)*(D+2*x+2)*(D+2*y+2*x+2) /
    ((D+2*y)^2*(D+2*x)*(x+1)^2*(D+y+x+1)*(D+y+x+2))

lemma move (dp : 0< D) (ij : i≤ j) (yd : 2*(j:ℝ)< D) :
    ev D (j+1) (i+1) = Wratio D j i * ev D j i := by
  have xp := Nat.cast_nonneg (α:=ℝ) i
  have yp := Nat.cast_nonneg (α:=ℝ) j
  have xy : (i:ℝ)≤ j := by exact_mod_cast ij
  have g : (0:ℝ) < j + 1 - i := by linarith
  have a : (0:ℝ) < D-2*((j:ℝ)+1)+2*i+2 := by linarith
  have p : 0< R D (j+1) i := by unfold R; positivity
  have e := ratio dp (show i< j+1 by omega)
  rw [ev,if_neg (by omega : i≠j+1),Nat.cast_succ] at e
  have m : V D j i=R D (j+1) i*Wratio D j i := by
    unfold V R Wratio
    rw [show (j:ℝ)-i+1=j+1-i by ring]
    field_simp
    <;> ring
  rw [m] at e
  apply (mul_right_inj' p.ne').mp
  linear_combination e

lemma moveBound (dp : 0< D) (xp : 0≤ x) (xy : x≤ y)
    (u : 2*y+2≤ D/32) (v : y+1≤3*(x+1)) :
    0 ≤ Wratio D y x ∧ Wratio D y x≤10 := by
  have yp := xp.trans xy
  constructor
  · unfold Wratio; positivity
  have a : (D+x)^2≤(D+y+x+1)*(D+y+x+2) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have b : (y+1)^2≤9*(x+1)^2 := by nlinarith [pow_le_pow_left₀ (by positivity) v 2]
  have c : (D+2*y+2*x)*(D+2*y+2*x+2)≤(33/32)^2*(D+2*y)^2 := by
    rw [← mul_pow,pow_two]
    gcongr <;> linarith
  have e : D+2*x+2≤(33/32)*(D+2*x) := by linarith
  have f := mul_le_mul (mul_le_mul a b (by positivity) (by positivity))
      (mul_le_mul c e (by positivity) (by positivity)) (by positivity) (by positivity)
  unfold Wratio
  rw [div_le_iff₀ (by positivity)]
  linarith only [f,show 0≤(D+2*y)^2*(D+2*x)*(x+1)^2*(D+y+x+1)*(D+y+x+2) by positivity]

lemma highCost (dp : 0< D) (ij : i≤ j) (u : 2*(j:ℝ)+2≤ D/32)
    (v : (j:ℝ)+1≤3*(i+1)) :
    cost D (j+1) (i+1)≤10*cost D j i := by
  have xy : (i:ℝ)≤ j := by exact_mod_cast ij
  obtain ⟨l,h⟩ := moveBound dp (Nat.cast_nonneg i) xy u v
  have a : ((j:ℝ)+1+1)/(i+1+1) ≤ ((j:ℝ)+1)/(i+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold cost
  rw [move dp ij (by linarith),abs_mul,abs_of_nonneg l,Nat.cast_succ,Nat.cast_succ,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (abs_nonneg _)) a (by positivity) (by positivity)

lemma stayBound (dp : 0< D) (xp : 0≤ x) (xy : x≤ y)
    (u : 2*y< D) (v : 3*(y+2)^2≤ D*(y-x+1)) :
    0 ≤ V D y x ∧ V D y x*((y+1+1)/(x+1)) ≤ 1/3*((y+1)/(x+1)) := by
  have yp := xp.trans xy
  have h : 0< y-x+1 := by linarith
  have e : 0< D-2*y+2*x := by linarith
  constructor
  · unfold V; positivity
  have a : (D-2*y+2*x)*(D+2*y+2*x)≤(D+2*y)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr xy) (show 0≤ D+x+y by positivity)]
  have f : 3*(y+1)*(y+1+1)≤(D+y+x+1)*(y-x+1) := by
    linarith [mul_nonneg (show 0≤ y+x+1 by positivity) h.le]
  have g := mul_le_mul a f (by positivity) (by positivity)
  unfold V
  field_simp
  <;> linarith only [g]

lemma lowCost (hn : 512≤ n) (hd : (49/100)*(n:ℝ)^2 ≤ D)
    (hj : n+10≤ j) (ju : j≤3*n) (il : i≤ n+1) :
    cost D (j+1) i ≤ 1/3*cost D j i := by
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have jl : (n:ℝ)+10≤ j := by exact_mod_cast hj
  have jh : (j:ℝ)≤3*n := by exact_mod_cast ju
  have uv : (i:ℝ)≤ n+1 := by exact_mod_cast il
  have dp : 0< D := by nlinarith
  have v : 3*((j:ℝ)+2)^2≤ D*(j-i+1) := by
    have a : ((j:ℝ)+2)^2≤(n:ℝ)^2+5*n*(j-n+2) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤3*n-j-2+n by linarith)
        (show (0:ℝ)≤ j-n+2 by linarith)]
    have b : (0:ℝ)≤ D-15*n := by nlinarith
    nlinarith [mul_nonneg b (show (0:ℝ)≤ j-n-10 by linarith),
      mul_nonneg dp.le (show (0:ℝ)≤ n+1-i by linarith)]
  obtain ⟨l,h⟩ := stayBound dp (Nat.cast_nonneg i) (by linarith : (i:ℝ)≤ j) (by nlinarith) v
  unfold cost
  rw [ev,if_neg (by omega : i≠j+1),abs_mul,abs_neg,abs_of_nonneg l,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (ev D j i))]

lemma nextCost (hn : 512≤ n) (hd : (49/100)*(n:ℝ)^2 ≤ D) (hj : n+10≤ j) (ju : j<3*n) :
    ∑ i ∈ range (j+1+1), cost D (j+1) i * budget n i ≤
    ∑ i ∈ range (j+1),cost D j i * budget n i := by
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have dp : 0< D := by nlinarith
  have jh : (j:ℝ)≤3*n := by exact_mod_cast ju.le
  let c := fun i => cost D j i*budget n i
  let f := fun i => if i≤ n+1 then cost D (j+1) i*budget n i else 0
  let g := fun i => if n+1< i then cost D (j+1) i*budget n i else 0
  have a (i : ℕ) : cost D (j+1) i*budget n i = f i+g i := by
    unfold f g
    split_ifs <;> first | omega | ring
  simp_rw [a]
  rw [sum_add_distrib,sum_range_succ f,sum_range_succ' g,
    show f (j+1)=0 by simp [f,show ¬j+1≤ n+1 by omega],show g 0=0 by simp [g],
    add_zero,add_zero,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have iv : i≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have p : 0≤ c i := mul_nonneg (cpos _ _ _) (bpos _ _)
  have l : f i ≤ 1/3*c i := by
    unfold f
    split_ifs with h
    · rw [show c i = cost D j i * budget n i by rfl,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (lowCost hn hd hj ju.le h) (bpos _ _)
    positivity
  have r : g (i+1) ≤ (10/16)*c i := by
    unfold g
    split_ifs with h
    · have v : (n:ℝ)+1≤ i := by exact_mod_cast (by omega : n+1≤ i)
      have q := highCost dp iv (by nlinarith) (by linarith)
      have eq : budget n (i+1)=(1/16)*budget n i := by
        unfold budget
        rw [if_neg (by omega : ¬ i+1≤ n),if_neg (by omega : ¬i≤ n),
          show i+1-(n+1)=i-(n+1)+1 by omega,pow_succ]
        ring
      rw [eq]
      unfold c
      linarith only [mul_le_mul_of_nonneg_right q (bpos n i)]
    positivity
  change f i + g (i+1) ≤ c i
  linarith only [l,r,p]

lemma total (hn : 512≤ n) (hd : (49/100)*(n:ℝ)^2 ≤ D) (hj : n+10≤ j) (ju : j≤3*n) :
    ∑ i ∈ range (j+1), cost D j i * budget n i ≤ 1/2 := by
  induction j, hj using Nat.le_induction with
  | base => exact initial hn hd
  | succ j hj ih => exact (nextCost hn hd hj (by omega)).trans (ih (by omega))

end
end BalancedZonal

open Finset BalancedZonal
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000

lemma BalancedZonal.est (d n j : ℕ) (hn : 512≤ n) (hb : n^2≤2*d)
    (hj : n+10≤ j) (ju : j≤3*n) (u : ℕ → ℝ)
    (lo : ∀ i≤ n, |u i|≤1)
    (hi : ∀ i, n< i → i≤ j → |u i|≤3*(1/16:ℝ)^(i-(n+1))) :
    let D := (d:ℝ)-2
    |∑ i ∈ range (j+1),ev D j i * u i|≤1/2 ∧
    |∑ i ∈ range (j+1),od D j i * u i|≤1 := by
  intro D
  have nv : (512:ℝ)≤ n := by exact_mod_cast hn
  have dh : (n:ℝ)^2≤2*d := by exact_mod_cast hb
  have hd : (49/100)*(n:ℝ)^2≤ D := by unfold D; nlinarith
  have dp : 0< D := by nlinarith
  have h := total hn hd hj ju
  have b (i : ℕ) (iv : i≤ j) : |u i|≤ budget n i := by
    unfold budget
    split_ifs with e
    · exact lo i e
    exact hi i (by omega) iv
  constructor
  · apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans (sum_le_sum ?_) h
    intro i h
    have p := Nat.le_of_lt_succ (mem_range.mp h)
    have a := (factors dp (Nat.cast_nonneg i) (show (i:ℝ)≤ j by exact_mod_cast p)).1
    rw [abs_mul]
    exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) a) (b i p) (abs_nonneg _) (cpos _ _ _)
  apply (abs_sum_le_sum_abs _ _).trans
  have m : 2*(∑ i ∈ range (j+1),cost D j i*budget n i)≤1 := by linarith
  rw [mul_sum] at m
  refine le_trans (sum_le_sum ?_) m
  intro i h
  have p := Nat.le_of_lt_succ (mem_range.mp h)
  obtain ⟨_,l,r⟩ := factors dp (Nat.cast_nonneg i) (show (i:ℝ)≤ j by exact_mod_cast p)
  rw [od,abs_mul,abs_mul,abs_of_nonneg l,← mul_assoc]
  apply mul_le_mul _ (b i p) (abs_nonneg _) (mul_nonneg (by norm_num) (cpos _ _ _))
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right r (abs_nonneg (ev D j i))]

theorem op4252_balanced_zonal_inverse (d : ℕ) (hd : 5≤ d) (j : ℕ) :
    let D := (d:ℝ)-2
    (∀ x, spherical_zonal_term d (2*j) x =
      ∑ i ∈ range (j+1),ev D j i*(spherical_zonal_term d i x*spherical_zonal_term d i x)) ∧
    (∀ x, spherical_zonal_term d (2*j+1) x =
      ∑ i ∈ range (j+1),od D j i*(spherical_zonal_term d i x*spherical_zonal_term d (i+1) x)) ∧
    (∀ n : ℕ, 512 ≤ n → n^2 ≤ 2*d → n+10 ≤ j → j ≤ 3*n → ∀ u : ℕ → ℝ,
      (∀ i ≤ n, |u i| ≤ 1) →
      (∀ i, n < i → i ≤ j → |u i| ≤ 3*(1/16:ℝ)^(i-(n+1))) →
      |∑ i ∈ range (j+1),ev D j i * u i| ≤ 1/2 ∧
      |∑ i ∈ range (j+1),od D j i * u i| ≤ 1) := by
  intro D
  obtain ⟨a,b⟩ := BalancedZonal.expand d hd j
  exact ⟨a,b,fun n hn hb hj ju u lo hi => BalancedZonal.est d n j hn hb hj ju u lo hi⟩
