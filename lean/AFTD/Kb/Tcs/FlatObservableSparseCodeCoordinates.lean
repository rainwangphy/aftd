import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy

/-!
# flat_observable_sparse_code_coordinates

Topic: quantum   Node: 65e937039828

Provenance: original. Related work: OP-4066. Related to Pauli invariants in arXiv:2610.36076, Theorem 2, and stabilizer anticliques of Pauli channels in arXiv:2004.07884. Uses the AFTD scalar compression residual and triple energy identities.

Let k, r, m be natural numbers, k ≥ 3 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Write b_i=Re tr(P A_i) and u_ijl=FlatSparse.u A k i j l=k Re tr(A_l A_i A_j). Suppose |b_i|≤1 for each i. For each i let FlatSparse.degree A P k i count the ordered pairs (j,l) with both b_i b_j b_l≠0 and u_ijl≠0. Suppose each count is at most k−2. Then m=(k−1)(r+1), exactly k−1 coordinates b_i are nonzero and all those coordinates have absolute value one. For each i with b_i≠0, for all j,l, either u_ijl=0 or b_j≠0, b_l≠0 and |u_ijl|=1.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSparse
noncomputable section
open QUniform FlatCode FlatAction FlatPair
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t : ℝ} {P B : Mat r}

def b (A : Fam r m) (P : Mat r) (i : Fin m) : ℝ := (P * A i).trace.re
def u (A : Fam r m) (k : ℕ) (i j h : Fin m) : ℝ := (k:ℝ) * (A h * (A i * A j)).trace.re

def active (A : Fam r m) (P : Mat r) (k : ℕ) (i j h : Fin m) : ℝ :=
  if b A P i * b A P j * b A P h = 0 then 0 else u A k i j h

def weight (A : Fam r m) (P : Mat r) (k : ℕ) (i : Fin m) : ℝ :=
  ∑ j, ∑ h, |active A P k i j h|

def degree (A : Fam r m) (P : Mat r) (k : ℕ) (i : Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    active A P k i p.1 p.2 ≠ 0).card

lemma cyclic (A : Fam r m) (P : Mat r) (k : ℕ) (i j h : Fin m) :
    active A P k i j h = active A P k j h i := by
  have rot : (A h * (A i * A j)).trace = (A i * (A j * A h)).trace := by
    rw [trace_mul_comm (A h),Matrix.mul_assoc]
  unfold active u
  rw [rot, show b A P i * b A P j * b A P h = b A P j * b A P h * b A P i by ring]


lemma tensor_bound (b : Fin m → ℝ) (u : Fin m → Fin m → Fin m → ℝ)
    (rot : ∀ i j h, u i j h = u j h i) :
    (∑ i, ∑ j, ∑ h, b i * b j * b h * u i j h) ≤
      ∑ i, |b i|^3 * ∑ j, ∑ h, |u i j h| := by
  have am (x y z : ℝ) : 3 * (|x| * |y| * |z|) ≤ |x|^3 + |y|^3 + |z|^3 := by
    have p := mul_nonneg (show 0 ≤ |x| + |y| + |z| by positivity)
      (show 0 ≤ (|x|-|y|)^2 + (|y|-|z|)^2 + (|z|-|x|)^2 by positivity)
    linarith only [p]
  have cyc (f : Fin m → Fin m → Fin m → ℝ) :
      (∑ i, ∑ j, ∑ h, f j h i) = ∑ i, ∑ j, ∑ h, f i j h := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  let F := fun i j h => |b i|^3 * |u i j h|
  have step : 3 * (∑ i, ∑ j, ∑ h, b i * b j * b h * u i j h) ≤
      ∑ i, ∑ j, ∑ h, (F i j h + F j h i + F h i j) := by
    simp only [Finset.mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun h _ => ?_
    have p := mul_le_mul_of_nonneg_right (am (b i) (b j) (b h)) (abs_nonneg (u i j h))
    have q := le_abs_self (b i * b j * b h * u i j h)
    simp only [abs_mul] at q
    unfold F
    rw [← rot i j h, rot h i j]
    linarith only [p,q]
  have c2 : (∑ i, ∑ j, ∑ h, F h i j) = ∑ i, ∑ j, ∑ h, F j h i :=
    cyc (fun i j h => F j h i)
  have gather : (∑ i, ∑ j, ∑ h, F i j h) = ∑ i, |b i|^3 * ∑ j, ∑ h, |u i j h| := by
    simp only [F,Finset.mul_sum]
  simp only [sum_add_distrib] at step
  rw [c2,cyc F,gather] at step
  linarith only [step]

lemma row_sq (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (hr : r=k^2) (et : t=c*r) (i : Fin m) :
    ∑ j, ∑ h, (u A k i j h)^2 ≤ t*(t+3)-r := by
  calc
    _ ≤ (k:ℝ)^2 * ∑ j, ∑ h, Complex.normSq (A h * (A i * A j)).trace := by
      simp only [u,mul_pow,Finset.mul_sum]
      refine sum_le_sum fun j _ => sum_le_sum fun h _ => ?_
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg (k:ℝ))
      rw [sq]
      exact Complex.re_sq_le_normSq _
    _ = _ := by
      rw [(flat_observable_triple_energy A ha ht hg hf).2 i,
        show (k:ℝ)^2 = (r:ℝ) by exact_mod_cast hr.symm,et]
      ring

lemma support_norm {f : Fin m → Fin m → ℝ} {D L : ℝ} (_hd : 0 ≤ D) (hL : 0 ≤ L)
    (hs : ∑ i, ∑ j, f i j ^2 ≤ L)
    (hc : (((Finset.univ : Finset (Fin m × Fin m)).filter fun p => f p.1 p.2 ≠ 0).card:ℝ) ≤ D) :
    (∑ i, ∑ j, |f i j|)^2 ≤ D*L := by
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => f p.1 p.2 ≠ 0
  have s₁ : (∑ p ∈ S, |f p.1 p.2|) = ∑ i, ∑ j, |f i j| := by
    unfold S
    rw [Finset.sum_filter_of_ne,Fintype.sum_prod_type]
    intro p _ hn hz
    exact hn (by simp [hz])
  have s₂ : (∑ p ∈ S, |f p.1 p.2|^2) = ∑ i, ∑ j, f i j ^2 := by
    unfold S
    simp only [sq_abs]
    rw [Finset.sum_filter_of_ne,Fintype.sum_prod_type]
    intro p _ hn hz
    exact hn (by simp [hz])
  have z := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun p => |f p.1 p.2|)
  rw [s₁,s₂] at z
  exact z.trans ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg S.card)).trans
    (mul_le_mul_of_nonneg_right hc hL))

private lemma sparse_pair (ha : ∀ i, (A i).IsHermitian)
    (z : Mark A k t P B) (X : Mat r) :
    (B * X).trace.re = ∑ i, (k:ℝ) * b A P i * (A i * X).trace.re := by
  rw [z.link, part, Matrix.smul_mul, Matrix.sum_mul, trace_smul, trace_sum,
    smul_eq_mul, Finset.mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm (A i) P,
    ← FlatCode.hermreal z.ph (ha i)]
  simp only [b, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma cubic_exp (ha : ∀ i, (A i).IsHermitian)
    (z : Mark A k t P B) (hr : r=k^2) :
    (B*B*B).trace.re = (r:ℝ) * ∑ i, ∑ j, ∑ h,
      b A P i * b A P j * b A P h * u A k i j h := by
  rw [Matrix.mul_assoc, sparse_pair ha z, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mul_comm (A i), Matrix.mul_assoc B B (A i), sparse_pair ha z]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [trace_mul_comm (A j), Matrix.mul_assoc B (A i) (A j), sparse_pair ha z]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have rr : (r:ℝ) = (k:ℝ)^2 := by exact_mod_cast hr
  rw [rr, u]
  ring

lemma norm_exp (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (hr : r=k^2) (hk : 0<k) :
    ∑ i, b A P i ^ 2 = t := by
  have coef (i : Fin m) : (A i * B).trace.re = (k:ℝ) * b A P i := by
    rw [z.link, Matrix.mul_smul, trace_smul, smul_eq_mul, FlatAction.part_coeff hg,
      trace_mul_comm (A i) P]
    simp only [b, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have n : (B*B).trace.re = (r:ℝ)*t := by
    simpa only [FlatAction.energy, z.bh.eq] using z.bn
  rw [sparse_pair ha z] at n
  simp only [coef, ← sq, mul_pow] at n
  have rr : (r:ℝ) = (k:ℝ)^2 := by exact_mod_cast hr
  rw [← Finset.mul_sum, rr] at n
  exact mul_left_cancel₀ (show (k:ℝ)^2 ≠ 0 by positivity) n

lemma upper (ha : ∀ i, (A i).IsHermitian) (z : Mark A k t P B) (hr : r=k^2) :
    (B*B*B).trace.re ≤ (r:ℝ) * ∑ i, |b A P i| ^ 3 * weight A P k i := by
  rw [cubic_exp ha z hr]
  have e (i j h : Fin m) :
      b A P i * b A P j * b A P h * u A k i j h =
        b A P i * b A P j * b A P h * active A P k i j h := by
    unfold active
    split
    · rename_i ez
      rw [ez,zero_mul,zero_mul]
    · rfl
  simp_rw [e]
  exact mul_le_mul_of_nonneg_left
    (tensor_bound (b A P) (active A P k) (cyclic A P k)) (Nat.cast_nonneg r)

lemma numeric {x s y : ℝ} (hx : 3 ≤ x) (ht : 0 < s) (hup : s+1 ≤ x)
    (lo : s*(2*x*(s+1)^2-x^2*(s+3)) ≤ y)
    (hi : y ≤ x^2*(s*((x-2+(s*(s+3)-x^2))/2))) :
    s=x-1 ∧ x^2*(s*((x-2+(s*(s+3)-x^2))/2)) ≤ y := by
  have f : 0 < x*(2*x-5)+(4-x)*(x-1-s) := by
    by_cases h : x ≤ 4
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    · nlinarith only [hx, h, mul_nonneg (show 0 ≤ x-4 by linarith) ht.le,
        mul_nonneg (show 0 ≤ x-4 by linarith) (show 0 ≤ x+4 by linarith)]
  have eq : s=x-1 := by
    by_contra ne
    have hlt : s < x-1 := lt_of_le_of_ne (by linarith) ne
    have p := mul_pos (mul_pos ht (show 0 < x by linarith))
      (mul_pos (show 0 < x-1-s by linarith) f)
    linarith only [p,lo,hi]
  refine ⟨eq,?_⟩
  rw [eq] at lo ⊢
  linarith only [lo]

lemma rigid (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (hr : r=k^2) (hk : 3≤k) (tp : 0<t)
    (cap : ∀ i, |b A P i| * weight A P k i ≤ ((k:ℝ)-2+(t*(t+3)-r))/2) :
    t=(k:ℝ)-1 ∧ ∀ i, b A P i ≠ 0 →
      |b A P i| * weight A P k i = (k:ℝ)-2 := by
  let L := ((k:ℝ)-2+(t*(t+3)-r))/2
  have hh : ∀ i, |b A P i| ^ 3 * weight A P k i ≤ b A P i ^ 2 * L := by
    intro i
    have d := mul_le_mul_of_nonneg_left (cap i) (sq_nonneg (b A P i))
    rw [pow_succ, sq_abs,mul_assoc]
    exact d
  have ke : (3:ℝ) ≤ k := by exact_mod_cast hk
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  have kp : 0 < (k:ℝ) := by linarith
  have rr : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  obtain ⟨hup,lo⟩ := residual z.bh z.bn z.bt z.ph z.pp z.pk z.be tp z.pos
  have htk : t+1 ≤ (k:ℝ) := by
    exact le_of_mul_le_mul_left (by simpa only [rr,sq] using hup) kp
  have ev : (∑ i, b A P i ^ 2 * L) = t*L := by
    rw [← sum_mul, norm_exp ha hg z hr (by omega)]
  have base := upper ha z hr
  have hi := base.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum (s:=univ) fun i _ => hh i).trans_eq ev) rp.le)
  have res : t=(k:ℝ)-1 ∧ (r:ℝ)*(t*L) ≤ (B*B*B).trace.re := by
    unfold L at hi ⊢
    rw [rr] at lo hi ⊢
    exact numeric ke tp htk lo hi
  refine ⟨res.1,?_⟩
  have eq : (∑ i, |b A P i| ^ 3 * weight A P k i) = ∑ i, b A P i ^ 2 * L := by
    refine le_antisymm (sum_le_sum fun i _ => hh i) ?_
    rw [ev]
    exact le_of_mul_le_mul_left (res.2.trans base) rp
  intro i hi
  have hli := (Finset.sum_eq_sum_iff_of_le (s:=univ) (fun j _ => hh j)).mp eq i
    (mem_univ i)
  rw [pow_succ,sq_abs,mul_assoc] at hli
  have lval : L = (k:ℝ)-2 := by unfold L; rw [res.1,rr]; ring
  rw [← lval]
  exact mul_left_cancel₀ (pow_ne_zero 2 hi) hli

lemma active_sq (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (hr : r=k^2) (et : t=c*r) (P : Mat r) (i : Fin m) :
    ∑ j, ∑ h, (active A P k i j h)^2 ≤ t*(t+3)-r := by
  refine le_trans ?_ (row_sq ha ht hg hf hr et i)
  refine sum_le_sum fun j _ => sum_le_sum fun h _ => ?_
  unfold active
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · exact le_rfl

variable {i : Fin m}

lemma entry {D L : ℝ} (hd : 0<D)
    (hc : (degree A P k i:ℝ) ≤ D)
    (hs : ∑ j, ∑ h, (active A P k i j h)^2 ≤ L) :
    weight A P k i ≤ (D+L)/2 := by
  have n : 0 ≤ L := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans hs
  have e := support_norm hd.le n hs hc
  change weight A P k i ^ 2 ≤ D*L at e
  apply le_of_mul_le_mul_left _ hd
  linarith only [sq_nonneg (weight A P k i-D), e]

lemma sat {D : ℝ} (hc : (degree A P k i:ℝ) ≤ D)
    (hs : ∑ j, ∑ h, (u A k i j h)^2 ≤ D)
    (hw : weight A P k i = D) (j h : Fin m) :
    u A k i j h = 0 ∨
      (b A P j ≠ 0 ∧ b A P h ≠ 0 ∧ |u A k i j h|=1) := by
  let q (v w : Fin m) : ℝ := if active A P k i v w ≠ 0 then 1 else 0
  have ev : ∑ v, ∑ w, q v w = (degree A P k i:ℝ) := by
    unfold degree q
    rw [← Fintype.sum_prod_type' (f:=fun v w => if active A P k i v w ≠ 0 then (1:ℝ) else 0)]
    simp only [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one]
  have le (v w : Fin m) :
      2 * |active A P k i v w| ≤ (u A k i v w)^2 + q v w := by
    unfold q active
    split
    · simp [sq_nonneg]
    · by_cases z : u A k i v w = 0
      · simp [z]
      simp only [if_pos z]
      nlinarith only [sq_nonneg (|u A k i v w|-1),sq_abs (u A k i v w)]
  have e : (∑ v, ∑ w, 2 * |active A P k i v w|) =
      ∑ v, ∑ w, ((u A k i v w)^2 + q v w) := by
    refine le_antisymm (sum_le_sum fun v _ => sum_le_sum fun w _ => le v w) ?_
    unfold weight at hw
    simp only [← Finset.mul_sum,sum_add_distrib,ev,hw]
    linarith only [hc,hs]
  have e1 := (Finset.sum_eq_sum_iff_of_le (s:=univ)
    (fun v _ => sum_le_sum (s:=univ) fun w _ => le v w)).mp e j (mem_univ j)
  have e2 := (Finset.sum_eq_sum_iff_of_le (s:=univ)
    (fun w _ => le j w)).mp e1 h (mem_univ h)
  by_cases z : u A k i j h = 0
  · exact Or.inl z
  right
  have ea : active A P k i j h ≠ 0 := by
    intro az
    simp [q,az] at e2
    nlinarith only [e2,sq_pos_of_ne_zero z]
  have nz : b A P i * b A P j * b A P h ≠ 0 := by
    intro bn
    exact ea (if_pos bn)
  have q1 : q j h = 1 := if_pos ea
  have e3 : active A P k i j h = u A k i j h := if_neg nz
  rw [q1,e3] at e2
  refine ⟨fun x => nz (by rw [x,mul_zero,zero_mul]),fun x => nz (by rw [x,mul_zero]),?_⟩
  nlinarith only [e2,sq_abs (u A k i j h)]

end
end FlatSparse

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

theorem flat_observable_sparse_code_coordinates {r m k : ℕ} (hr : r=k^2) (hk : 3 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P)
    (hb : ∀ i, |(P * A i).trace.re| ≤ 1)
    (hd : ∀ i, FlatSparse.degree A P k i ≤ k-2) :
    m=(k-1)*(r+1) ∧
    ((Finset.univ : Finset (Fin m)).filter fun i => (P * A i).trace.re ≠ 0).card = k-1 ∧
    ∀ i, (P * A i).trace.re ≠ 0 →
      |(P * A i).trace.re|=1 ∧
      ∀ j l, FlatSparse.u A k i j l = 0 ∨
        ( (P * A j).trace.re ≠ 0 ∧ (P * A l).trace.re ≠ 0 ∧ |FlatSparse.u A k i j l| = 1) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  let t := c*r
  let L := t*(t+3)-r
  have tp : 0 < t := by unfold t; rw [hr]; positivity
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hd' (i : Fin m) : (FlatSparse.degree A P k i:ℝ) ≤ (k:ℝ)-2 := by
    simpa only [Nat.cast_sub (show 2≤k by omega),Nat.cast_ofNat] using
      Nat.cast_le (α:=ℝ) |>.mpr (hd i)
  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  have w (i : Fin m) : FlatSparse.weight A P k i ≤ ((k:ℝ)-2+L)/2 :=
    FlatSparse.entry (by linarith) (hd' i) (FlatSparse.active_sq ha ht hg hf hr rfl P i)
  have wn (i : Fin m) : 0 ≤ FlatSparse.weight A P k i :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have cap (i : Fin m) :
      |FlatSparse.b A P i| * FlatSparse.weight A P k i ≤ ((k:ℝ)-2+L)/2 :=
    (mul_le_of_le_one_left (wn i) (hb i)).trans (w i)
  obtain ⟨te,loc⟩ := FlatSparse.rigid ha hg z hr hk tp cap
  have rr : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have le : L=(k:ℝ)-2 := by unfold L; rw [te,rr]; ring
  have wp (i : Fin m) (nz : FlatSparse.b A P i ≠ 0) :
      |FlatSparse.b A P i| = 1 ∧ FlatSparse.weight A P k i = (k:ℝ)-2 := by
    have ub := w i
    rw [le] at ub
    have eq := loc i nz
    have e : FlatSparse.weight A P k i = (k:ℝ)-2 := by
      have e0 : |FlatSparse.b A P i| ≤ 1 := hb i
      linarith only [eq,ub,mul_le_of_le_one_left (wn i) e0]
    rw [e] at eq
    exact ⟨mul_right_cancel₀ (show (k:ℝ)-2 ≠ 0 by linarith) (eq.trans (one_mul _).symm),e⟩
  refine ⟨?_,?_,?_⟩
  · apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,Nat.cast_add,
      Nat.cast_one,QUniform.scale h ht hg,← te]
    unfold t
    ring
  · change ((univ : Finset (Fin m)).filter fun i => FlatSparse.b A P i ≠ 0).card = k-1
    have sqb (i : Fin m) :
        FlatSparse.b A P i ^ 2 = if FlatSparse.b A P i ≠ 0 then (1:ℝ) else 0 := by
      split
      · rename_i nz
        rw [←sq_abs,(wp i nz).1,one_pow]
      · rename_i hn
        rw [not_ne_iff.mp hn]; norm_num
    have d := FlatSparse.norm_exp ha hg z hr (by omega)
    simp only [sqb,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one] at d
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    exact d.trans te
  · intro i nz
    refine ⟨(wp i nz).1, FlatSparse.sat (hd' i) ?_ (wp i nz).2⟩
    rw [← le]
    exact FlatSparse.row_sq ha ht hg hf hr rfl i
