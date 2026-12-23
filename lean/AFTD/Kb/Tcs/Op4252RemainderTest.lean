import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.SphericalZonalTailEnergy
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule

/-!
# op4252_remainder_test

Topic: combinatorics   Node: f7abd11fc619

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Let d≥5, n≥4, S>0 be natural, Z_j the normalized spherical zonal polynomials and A_n=(n+d−2)/(2n+d−2). Take a finite index type with nonnegative weights w_i and real nodes y_i, and an additional weight 0<α≤1 at one. At each node with nonzero w_i suppose |y_i|<1 and A_n Z_(n+1)(y_i)+∑_(j=0)^n t_j Z_j(y_i)=0, with common real t_j≥0. The full moments M_j=α+∑_i w_i Z_j(y_i) satisfy M_0=1 and M_j=0 for 1≤j≤n. Take integer intervals J,T_j containing S(1/α−1) and S t_j respectively for j≤n. If RemCert.certify S d n T J steps accepts for a natural step count then M_j≥0 for all j>2n+4.
-/

namespace RemCert
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
structure I where
  l : ℤ
  u : ℤ
def fixed (S : ℕ) (a : ℤ) : I := ⟨S*a,S*a⟩
def plus (a b : I) : I := ⟨a.l+b.l,a.u+b.u⟩
def minus (a b : I) : I := ⟨a.l-b.u,a.u-b.l⟩
def byNat (a : I) (m : ℕ) : I := ⟨a.l*m,a.u*m⟩
def divBox (a : I) (m : ℕ) : I := ⟨a.l/m,-((-a.u)/m)⟩
def times (S : ℕ) (a b : I) : I :=
  divBox ⟨min (a.l*b.l) (a.u*b.l),max (a.l*b.u) (a.u*b.u)⟩ S
def up (d i : ℕ) (a : I) := divBox (byNat a (d-2+i)) (d-2+2*i)
def down (d i : ℕ) (a : I) := divBox (byNat a i) (d-2+2*i)
abbrev Row := ℕ → I
def basis (S i : ℕ) : Row := fun j => if j=i then fixed S 1 else fixed S 0
def advance (S d n : ℕ) (T : Row) (k : ℕ) (a b : Row) : Row := fun i =>
  let left := if i=0 then fixed S 0 else up d (i-1) (b (i-1))
  let right := if i<n then down d (i+1) (b (i+1)) else fixed S 0
  let f := minus (plus left right) (times S (T i) (b n))
  divBox (minus (byNat f (d-2+2*k)) (byNat (a i) k)) (d-2+k)
def accum (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => accum g n + g n
def size (n : ℕ) (a : Row) := accum (fun i => max (-(a i).l) (a i).u) (n+1)
def good (S n : ℕ) (J : I) (a : Row) :=
  decide (accum (fun i => (a (i+1)).u) n ≤ (S:ℤ)+(times S J (a 0)).l)
def tiny (S n : ℕ) (J : I) (a : Row) :=
  decide (10*(n:ℤ)*size n a*(J.u+S) ≤ (S:ℤ)*S)
-- Look up the row by a canonical index to share reductions across paths.
def memo : ℕ → Row → Row
  | 0,a => a
  | m+1,a => fun i => if i=0 then a 0 else memo m (fun j => a (j+1)) (i-1)
lemma memo_eq (m : ℕ) (a : Row) : memo m a = a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    funext i
    rw [memo,ih]
    dsimp only
    split_ifs with h
    · rw [h]
    rw [show i-1+1=i by omega]
def check (S d n : ℕ) (T : Row) (J : I) : ℕ → ℕ → Row → Row → Bool
  | 0, k, a, b => decide (2*n<k) && good S n J a && tiny S n J a && tiny S n J b
  | steps+1, k, a, b =>
    (if k=2*n then decide (2*size n a ≤ (S:ℤ)) else true) &&
    (if 2*n+4<k then good S n J a else true) &&
    check S d n T J steps (k+1) b (memo (n+1) (advance S d n T (k+1) a b))
def certify (S d n : ℕ) (T : Row) (J : I) (steps : ℕ) :=
  check S d n T J steps (n-1) (basis S (n-1)) (basis S n)
end RemCert

namespace RemCert
open EvenZonal Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200

def Encl (S : ℕ) (a : I) (x : ℝ) := (a.l:ℝ) ≤ S*x ∧ S*x ≤ a.u
variable {S n d : ℕ} {a b : I} {x y : ℝ}

lemma encl_zero : Encl S (fixed S 0) 0 := by simp [Encl,fixed]
lemma encl_one : Encl S (fixed S 1) 1 := by simp [Encl,fixed]

lemma Encl.add (hx : Encl S a x) (hy : Encl S b y) : Encl S (plus a b) (x+y) := by
  simp only [Encl,plus,Int.cast_add,mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

lemma Encl.sub (hx : Encl S a x) (hy : Encl S b y) : Encl S (minus a b) (x-y) := by
  simp only [Encl,minus,Int.cast_sub,mul_sub]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

lemma Encl.byN (hx : Encl S a x) (k : ℕ) : Encl S (byNat a k) (x*k) := by
  simp only [Encl,byNat,Int.cast_mul,Int.cast_natCast,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hx.1 (by positivity),mul_le_mul_of_nonneg_right hx.2 (by positivity)⟩

lemma Encl.overN (hx : Encl S a x) {k : ℕ} (hk : 0< k) : Encl S (divBox a k) (x/k) := by
  have dn : 0<(k:ℝ) := by exact_mod_cast hk
  have lo (m : ℤ) : ((m/(k:ℤ) : ℤ):ℝ)*k ≤ m := by
    exact_mod_cast Int.ediv_mul_le m (show (k:ℤ)≠0 by omega)
  unfold Encl divBox
  dsimp only
  rw [Int.cast_neg,← mul_div_assoc,le_div_iff₀ dn,div_le_iff₀ dn]
  exact ⟨(lo a.l).trans hx.1,by
    have h := lo (-a.u)
    rw [Int.cast_neg] at h
    linarith only [hx.2,h]⟩

lemma Encl.product (hx : Encl S a x) (hy : Encl S b y) (sp : 0< S) (xp : 0≤ x) :
    Encl S (times S a b) (x*y) := by
  have s : (0:ℝ)< S := by exact_mod_cast sp
  have g : Encl S ⟨min (a.l*b.l) (a.u*b.l),max (a.l*b.u) (a.u*b.u)⟩ (x*(S*y)) := by
    unfold Encl
    simp only [Int.cast_min,Int.cast_max,Int.cast_mul,← mul_assoc (S:ℝ) x]
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_left hy.1 (mul_nonneg s.le xp))
      rcases le_total 0 (b.l:ℝ) with h|h
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 h)
      exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 h)
    · apply le_trans (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg s.le xp))
      rcases le_total 0 (b.u:ℝ) with h|h
      · exact (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_left _ _)
  convert g.overN sp using 1 <;> try rfl
  field_simp

lemma Encl.upN (hx : Encl S a x) (hd : 5 ≤ d) (k : ℕ) :
    Encl S (up d k a) (A d k*x) := by
  convert (hx.byN (d-2+k)).overN (by omega : 0< d-2+2*k) using 1 <;> try rfl
  unfold A
  simp only [Nat.cast_add,Nat.cast_sub (by omega : 2≤ d)]
  push_cast
  ring

lemma Encl.downN (hx : Encl S a x) (hd : 5 ≤ d) (k : ℕ) :
    Encl S (down d k a) (B d k*x) := by
  convert (hx.byN k).overN (by omega : 0< d-2+2*k) using 1 <;> try rfl
  unfold B
  simp only [Nat.cast_add,Nat.cast_sub (by omega : 2≤ d)]
  push_cast
  ring

def enclRow (S n : ℕ) (a : Row) (u : ℕ → ℝ) := ∀ i≤ n, Encl S (a i) (u i)
def phi (d i : ℕ) := spherical_zonal_term d i
def atRow (n d : ℕ) (u : ℕ → ℝ) (x : ℝ) := ∑ j ∈ range (n+1), u j*phi d j x
def mainRow (d n : ℕ) (t b : ℕ → ℝ) (i : ℕ) :=
  (if i=0 then 0 else A d (i-1)*b (i-1)) + (if i< n then B d (i+1)*b (i+1) else 0) - t i*b n
def newRow (d n k : ℕ) (t a b : ℕ → ℝ) (i : ℕ) :=
  (mainRow d n t b i-B d k*a i)/A d k

variable {t u v : ℕ → ℝ} {T U V : Row}

lemma step_box (sp : 0< S) (hd : 5≤ d) (k : ℕ) (tp : ∀ i≤ n, 0≤ t i)
    (ht : enclRow S n T t) (ha : enclRow S n U u) (hb : enclRow S n V v) :
    enclRow S n (advance S d n T k U V) (newRow d n k t u v) := by
  intro i hi
  have l : Encl S (if i=0 then fixed S 0 else up d (i-1) (V (i-1)))
      (if i=0 then 0 else A d (i-1)*v (i-1)) := by
    split_ifs
    · exact encl_zero
    exact (hb _ (by omega)).upN hd _
  have r : Encl S (if i< n then down d (i+1) (V (i+1)) else fixed S 0)
      (if i< n then B d (i+1)*v (i+1) else 0) := by
    split_ifs
    · exact (hb _ (by omega)).downN hd _
    exact encl_zero
  have c := (l.add r).sub ((ht i hi).product (hb n le_rfl) sp (tp i hi))
  have h := ((c.byN (d-2+2*k)).sub ((ha i hi).byN k)).overN (by omega : 0< d-2+k)
  convert h using 1 <;> try rfl
  unfold newRow mainRow A B
  simp only [Nat.cast_add,Nat.cast_sub (by omega : 2≤ d)]
  push_cast
  have hp : (5:ℝ)≤ d := by exact_mod_cast hd
  have kp : (0:ℝ)≤ k := by positivity
  field_simp (disch := (first | positivity | linarith))
  ring
end
end RemCert

namespace RemCert
open EvenZonal Finset CompactRule MonicOrder
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {S n d : ℕ}

lemma recurrence (hd : 5≤ d) (i : ℕ) (x : ℝ) :
    x*phi d i x=A d i*phi d (i+1) x + B d i*phi d (i-1) x := by
  have h := (op4040_zonal_lowering d (by omega) i x).2
  unfold A B phi
  have hi : (5:ℝ)≤ d := by exact_mod_cast hd
  have il : (0:ℝ)≤ i := by positivity
  field_simp (disch := linarith)
  linarith only [h]

variable {t : ℕ → ℝ} {x : ℝ}
def Root (d n : ℕ) (t : ℕ → ℝ) (x : ℝ) :=
  A d n*phi d (n+1) x+atRow n d t x=0

lemma multiply (hd : 5≤ d) (hx : Root d n t x) (u : ℕ → ℝ) :
    atRow n d (mainRow d n t u) x=x*atRow n d u x := by
  have l : ∑ i ∈ range (n+1), (if i=0 then 0 else A d (i-1)*u (i-1))*phi d i x =
      ∑ i ∈ range n, u i * (A d i*phi d (i+1) x) := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_true,zero_mul,add_zero]
    apply sum_congr rfl
    intro i _
    ring
  have r : ∑ i ∈ range (n+1), (if i< n then B d (i+1)*u (i+1) else 0)*phi d i x =
      ∑ i ∈ range (n+1), u i*(B d i*phi d (i-1) x) := by
    rw [sum_range_succ, sum_range_succ' (fun i => u i*(B d i*phi d (i-1) x))]
    simp only [lt_self_iff_false,if_false,zero_mul,add_zero,Nat.add_sub_cancel,
      show B d 0=0 by simp [B],mul_zero]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi)]
    ring
  have e : ∑ i ∈ range (n+1), t i*u n*phi d i x =
      u n*atRow n d t x := by
    rw [atRow,mul_sum]
    apply sum_congr rfl; intro; intro; ring
  have v : x*atRow n d u x = ∑ i ∈ range (n+1),
      (u i*(A d i*phi d (i+1) x)+u i*(B d i*phi d (i-1) x)) := by
    rw [atRow,mul_sum]
    apply sum_congr rfl
    intro i _
    linear_combination u i*recurrence hd i x
  rw [v]
  unfold atRow mainRow
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [l,r,e,sum_range_succ (fun i => u i*(A d i*phi d (i+1) x))]
  unfold Root at hx
  linear_combination -u n*hx

lemma advance_eval (hd : 5≤ d) (hx : Root d n t x) (k : ℕ)
    {u v : ℕ → ℝ} (hu : atRow n d u x=phi d k x) (hv : atRow n d v x=phi d (k+1) x) :
    atRow n d (newRow d n (k+1) t u v) x=phi d (k+2) x := by
  have a := apos hd (k+1)
  apply mul_left_cancel₀ a.ne'
  have y : A d (k+1)*atRow n d (newRow d n (k+1) t u v) x =
      atRow n d (mainRow d n t v) x-B d (k+1)*atRow n d u x := by
    unfold atRow newRow
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    field_simp
    <;> ring
  rw [y,multiply hd hx,hv,hu,recurrence hd (k+1),Nat.add_sub_cancel,add_sub_cancel_right]

lemma tally (g : ℕ → ℤ) (n : ℕ) : (accum g n:ℝ)=∑ i ∈ range n, (g i:ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ m ih => simp only [accum,Int.cast_add,sum_range_succ,ih]

lemma Zbound (hd : 5≤ d) (hx : |x|<1) (k : ℕ) :
    |phi d k x|≤1 ∧ |phi d k x-x*phi d (k+1) x|≤ Real.sqrt (1-x^2) := by
  have z : phi d 0 x = 1 := by simp [phi,(spherical_zonal_term_one d 0 (by omega)).2]
  have z1 : phi d 1 x = x := by
    have i := recurrence hd 0 x
    rw [z,show B d 0=0 by simp [B],show A d 0=1 by
      have a := splitA hd 0
      rw [show B d 0=0 by simp [B],add_zero] at a
      exact a] at i
    simpa using i.symm
  have e0 : DesignTail.E d x 0 = 1-x^2 := by
    change (1-x^2)*phi d 1 x^2+(phi d 0 x-x*phi d 1 x)^2=_
    rw [z,z1]; ring
  have xp : 0<1-x^2 := by nlinarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  constructor
  · cases k with
    | zero => simp [z]
    | succ k =>
      have e := DesignTail.dec d (by omega) x (Nat.zero_le k)
      rw [e0] at e
      change (1-x^2)*phi d (k+1) x^2+(phi d k x-x*phi d (k+1) x)^2≤_ at e
      have l : phi d (k+1) x^2≤1 := by
        apply le_of_mul_le_mul_left _ xp
        linarith only [e,sq_nonneg (phi d k x-x*phi d (k+1) x)]
      exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact l) zero_le_one
  have e := DesignTail.dec d (by omega) x (Nat.zero_le k)
  rw [e0] at e
  change (1-x^2)*phi d (k+1) x^2+(phi d k x-x*phi d (k+1) x)^2≤_ at e
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (le_add_of_nonneg_left (mul_nonneg xp.le (sq_nonneg _))).trans e

lemma size_bound {U : Row} {u : ℕ → ℝ} (hd : 5≤ d) (hx : |x|<1)
    (hu : enclRow S n U u) : (S:ℝ)*|atRow n d u x| ≤ size n U := by
  unfold atRow size
  rw [← abs_of_nonneg (Nat.cast_nonneg S : 0≤(S:ℝ)),← abs_mul,mul_sum,tally]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc,abs_mul,Int.cast_max,Int.cast_neg]
  apply (mul_le_of_le_one_right (abs_nonneg _) (Zbound hd hx i).1).trans
  obtain ⟨a,b⟩ := hu i (by simp at hi; omega)
  exact abs_le.mpr ⟨by linarith [le_max_left (-((U i).l:ℝ)) ((U i).u:ℝ)],
    b.trans (le_max_right _ _)⟩
end
end RemCert

namespace RemCert
open EvenZonal Finset MonicOrder
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
variable {S n d : ℕ} {x α : ℝ}

lemma gap (hd : 5≤ d) (hx : |x|<1) (h : |phi d (2*n) x| ≤ 1/2) :
    1 ≤ 16*(n:ℝ)^2*(1-x^2) := by
  have hp : 0<1-x^2 := by nlinarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  have telesc (k : ℕ) : 1≤|phi d k x|+k*Real.sqrt (1-x^2) := by
    induction k with
    | zero => simp [phi,(spherical_zonal_term_one d 0 (by omega)).2]
    | succ k ih =>
      have a : |phi d k x| ≤ |phi d k x-x*phi d (k+1) x|+|x*phi d (k+1) x| :=
        by simpa only [sub_add_cancel] using (abs_add_le (phi d k x-x*phi d (k+1) x) (x*phi d (k+1) x))
      rw [abs_mul] at a
      rw [Nat.cast_succ]
      linarith only [ih,a,(Zbound hd hx k).2,
        mul_le_of_le_one_left (abs_nonneg (phi d (k+1) x)) hx.le]
  have p := telesc (2*n)
  push_cast at p
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1)
    (by linarith only [p,h] : 1≤4*n*Real.sqrt (1-x^2)) 2
  rw [mul_pow,Real.sq_sqrt hp.le] at l
  linarith only [l]

lemma tails (hd : 5≤ d) (hn : 4≤ n) (hx : |x|<1) (ha : 0< α)
    (low : |phi d (2*n) x| ≤ 1/2) (j : ℕ)
    (h : 10*n*|phi d j x|≤ α) (v : 10*n*|phi d (j+1) x|≤ α) :
    ∀ k, j< k → |phi d k x| ≤ α := by
  have e := gap hd hx low
  have np : (4:ℝ)≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ) := by linarith
  let b := α/(10*n)
  have u : |phi d j x| ≤ b := (le_div_iff₀ (by positivity)).mpr (by linarith only [h])
  have w : |phi d (j+1) x| ≤ b := (le_div_iff₀ (by positivity)).mpr (by linarith only [v])
  have l : |phi d j x-x*phi d (j+1) x|≤2*b := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [u,w,mul_le_of_le_one_left (abs_nonneg (phi d (j+1) x)) hx.le]
  have f := pow_le_pow_left₀ (abs_nonneg _) l 2
  have g := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs] at f g
  apply (spherical_zonal_tail_energy d (by omega) x hx α ha).2 j
  change (1-x^2)*phi d (j+1) x^2+(phi d j x-x*phi d (j+1) x)^2 ≤ (1-x^2)*α^2
  have k : (1-x^2)*phi d (j+1) x^2≤ b^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)).trans g
  have r : 5*b^2≤(1-x^2)*α^2 := by
    unfold b
    field_simp
    <;> nlinarith [mul_nonneg (show 0≤1-x^2 by nlinarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]) (sq_nonneg (n:ℝ))]
  linarith only [f,k,r]

variable {J : I} {U : Row} {u : ℕ → ℝ}

lemma tiny_bound (sp : 0< S) (ha : 0< α) (hj : Encl S J (1/α-1))
    (h : tiny S n J U = true) (r : (S:ℝ)*|x| ≤ size n U) :
    10*n*|x|≤ α := by
  have p : (0:ℝ)< S := by exact_mod_cast sp
  have m : (S:ℝ)/α ≤ (J.u:ℝ)+S := by
    have v := hj.2
    rw [mul_sub,← mul_div_assoc,mul_one] at v
    linarith only [v]
  have v : 10*(n:ℝ)*size n U*((J.u:ℝ)+S) ≤ S*S := by
    unfold tiny at h
    exact_mod_cast of_decide_eq_true h
  have z : (0:ℝ)≤ size n U := (mul_nonneg p.le (abs_nonneg _)).trans r
  have a := mul_le_mul r m (by positivity) z
  have b : (S:ℝ)^2*(10*n*|x|/α) ≤ S^2 := by
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n),v]
  have c : 10*n*|x|/α ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact b) (pow_pos p 2)
  exact (div_le_one ha).mp c

variable {ι : Type} [Fintype ι] {w y : ι → ℝ}
def Matches (w y : ι → ℝ) (d n S k : ℕ) (U : Row) :=
  ∃ u : ℕ → ℝ, enclRow S n U u ∧
    ∀ i, w i ≠ 0 → atRow n d u (y i)=phi d k (y i)

lemma sign (sp : 0< S) (ha : 0< α) (hu : α≤1) (hj : Encl S J (1/α-1))
    (h0 : moment w y α d 0=1) (hz : ∀ i, 1≤ i → i≤ n → moment w y α d i=0)
    (k : ℕ) (h : good S n J U=true) (r : Matches w y d n S k U) :
    0≤ moment w y α d k := by
  obtain ⟨u,us,atx⟩ := r
  have eq : moment w y α d k =
      α+∑ i ∈ range (n+1), u i*(moment w y α d i-α) := by
    simp only [moment,add_sub_cancel_left,mul_sum]
    rw [sum_comm (s:=range (n+1))]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases b : w j=0
    · simp [b]
    change w j*phi d k (y j) = _
    rw [← atx j b,atRow,mul_sum]
    exact sum_congr rfl fun i _ => by unfold phi; ring
  rw [eq,sum_range_succ',h0]
  have z : ∑ i ∈ range n,u (i+1)*(moment w y α d (i+1)-α) =
      -(∑ i ∈ range n,u (i+1))*α := by
    rw [neg_mul,Finset.sum_mul,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hz _ (by omega) (by simp at hi; omega)]
    ring
  rw [z]
  have a := (hj.product (us 0 (by omega)) sp (by rw [sub_nonneg,le_div_iff₀ ha]; linarith)).1
  have b : (S:ℝ)*(∑ i ∈ range n,u (i+1)) ≤ S+((times S J (U 0)).l:ℝ) := by
    have h1 : (accum (fun i => (U (i+1)).u) n:ℝ) ≤ S+((times S J (U 0)).l:ℝ) := by
      unfold good at h
      exact_mod_cast of_decide_eq_true h
    rw [tally] at h1
    rw [mul_sum]
    exact (sum_le_sum (fun i hi => (us _ (by simp at hi; omega)).2)).trans h1
  have p : (0:ℝ)< S := by exact_mod_cast sp
  have c : ∑ i ∈ range n,u (i+1) ≤ 1+(1/α-1)*u 0 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [a,b]
  have m := mul_le_mul_of_nonneg_left c ha.le
  rw [mul_add,mul_one,← mul_assoc,mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at m
  linarith only [m]

lemma run {t : ℕ → ℝ} {T : Row} (sp : 0< S) (hd : 5≤ d) (hn : 4≤ n)
    (ha : 0< α) (hu : α≤1) (hj' : Encl S J (1/α-1)) (tp : ∀ i≤ n, 0≤ t i)
    (ht : enclRow S n T t) (wp : ∀ i, 0≤ w i) (inside : ∀ i,w i≠0 → |y i|<1)
    (root : ∀ i,w i≠0 → Root d n t (y i))
    (h0 : moment w y α d 0=1) (hz : ∀ i, 1≤ i → i≤ n → moment w y α d i=0)
    (steps k : ℕ) (U V : Row) (m : Matches w y d n S k U) (m' : Matches w y d n S (k+1) V)
    (gap0 : 2*n< k → ∀ i, w i≠0 → |phi d (2*n) (y i)| ≤ 1/2)
    (ok : check S d n T J steps k U V=true) :
    ∀ j, 2*n+4< j → k≤ j → 0≤ moment w y α d j := by
  induction steps generalizing k U V with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hk,hg⟩,a⟩,b⟩ := ok
    intro j hj hu'
    by_cases eq : k=j
    · subst j; exact sign sp ha hu hj' h0 hz k hg m
    have total : ∑ i, w i=1-α := by
      simp only [moment,(spherical_zonal_term_one d 0 (by omega)).2,mul_one] at h0
      linarith
    obtain ⟨u,us,ue⟩ := m
    obtain ⟨v,vs,ve⟩ := m'
    have h : ∑ i,w i*(-α) ≤ ∑ i, w i*spherical_zonal_term d j (y i) := by
      apply sum_le_sum
      intro i _
      by_cases p : w i=0
      · simp [p]
      have l := size_bound hd (inside i p) us
      have r := size_bound hd (inside i p) vs
      rw [ue i p] at l
      rw [ve i p] at r
      exact mul_le_mul_of_nonneg_left (abs_le.mp (tails hd hn (inside i p) ha (gap0 hk i p) k
        (tiny_bound sp ha hj' a l) (tiny_bound sp ha hj' b r) j (by omega))).1 (wp i)
    rw [← sum_mul,total] at h
    unfold moment
    nlinarith
  | succ steps ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,memo_eq] at ok
    obtain ⟨⟨eq,g⟩,ok⟩ := ok
    intro j hj1 hj2
    by_cases e : k=j
    · subst j
      rw [if_pos hj1] at g
      exact sign sp ha hu hj' h0 hz k g m
    obtain ⟨u,hs,us⟩ := m
    obtain ⟨v,ht',vs⟩ := m'
    apply ih _ V _ ⟨v,ht',vs⟩ _ _ ok j hj1 (by omega)
    · exact ⟨_,step_box sp hd _ tp ht hs ht',fun i p => advance_eval hd (root i p) k (us i p) (vs i p)⟩
    intro lim i p
    by_cases l : 2*n< k
    · exact gap0 l i p
    have h : k=2*n := by omega
    rw [if_pos h,decide_eq_true_eq] at eq
    have u' : 2*(size n U:ℝ) ≤ S := by exact_mod_cast eq
    have z := size_bound hd (inside i p) hs
    rw [us i p,h] at z
    apply le_of_mul_le_mul_left _ (by exact_mod_cast sp : (0:ℝ)< S)
    linarith only [u',z]

lemma init (w y : ι → ℝ) (S d n k : ℕ) (hk : k≤ n) : Matches w y d n S k (basis S k) := by
  refine ⟨fun j => if j=k then 1 else 0,?_,?_⟩
  · intro i h
    dsimp only [basis]; split_ifs
    · exact encl_one
    exact encl_zero
  intro i _
  simp [atRow,ite_mul,mem_range,show k< n+1 by omega]

end
end RemCert
open RemCert MonicOrder
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

theorem op4252_remainder_test {ι : Type} [Fintype ι] {w y : ι → ℝ} {d n S : ℕ} {α : ℝ} {J : RemCert.I}
    {t : ℕ → ℝ} {T : RemCert.Row} (sp : 0< S) (hd : 5≤ d) (hn : 4≤ n)
    (ha : 0< α) (hu : α≤1) (hj : Encl S J (1/α-1)) (tp : ∀ i≤ n, 0≤ t i)
    (ht : enclRow S n T t) (wp : ∀ i, 0≤ w i) (inside : ∀ i,w i≠0 → |y i|<1)
    (root : ∀ i,w i≠0 → Root d n t (y i))
    (h0 : moment w y α d 0=1) (hz : ∀ i, 1≤ i → i≤ n → moment w y α d i=0)
    (steps : ℕ) (ok : certify S d n T J steps=true) :
    ∀ j, 2*n+4< j → 0≤ moment w y α d j := by
  have e : Matches w y d n S (n-1+1) (basis S n) := by
    rw [show n-1+1=n by omega]; exact RemCert.init _ _ _ _ _ _ le_rfl
  intro j h
  exact RemCert.run sp hd hn ha hu hj tp ht wp inside root h0 hz steps _ _ _
    (RemCert.init _ _ _ _ _ _ (by omega : n-1≤ n)) e (fun u => by omega) ok j h (by omega)
