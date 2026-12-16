import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.JacobiFisherMixedBalance

/-!
# jacobi_fisher_mixed_regularity

Topic: combinatorics   Node: 558f6f703e0e

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Telescope the horizontal ratio on the first tilted row, then take a vertical step to control the second row. The zeroth row uses its first difference and monotonicity.

For a,b,z positive, q≥3 and d≥128(a+b+3)q², a nonnegative array M with additive splitting, M(0,0)=z, M(0,1)=bz/d, and the three balance estimates after one second-coordinate tilt satisfies the mixed-moment bounds Reg.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1700000
variable {a b d l r z : ℝ} {W : Func} {f : ℝ[X]} {q : ℕ} {M : ℕ → ℕ → ℝ}

structure Reg (a b d z : ℝ) (q : ℕ) (M : ℕ → ℕ → ℝ) : Prop where
  ha : 0<a
  hb : 0<b
  hd : 0<d
  pq : 3≤q
  pz : 0<z
  nn : ∀ i j, 0≤M i j
  x : ∀ i j, i+j<q → 4*q*(a+i)*M i j ≤ d*M (i+1) j
  y : ∀ i j, 0 < j → i+j<q → 4*q*(b+j)*M i j ≤ d*M i (j+1)
  p0 : ∀ i, i≤q → z/2 ≤ M i 0 ∧ M i 0 ≤ z
  p2 : ∀ i, i+2≤q → 16*(b+1)*(b*z/d) < d*M i 2
  endpos : 0 < M 0 q

def Balanced (q : ℕ) (M : ℕ → ℕ → ℝ) : Prop :=
    ∀ i j : ℕ, i+j<q →
    |(2*i+1)*M i (j+2)-(2*j+1)*M (i+1) (j+1)| ≤ M i (j+1)/4 ∧
    ((i:ℝ)+1)*M i (j+1) ≤ 4*q*M (i+1) (j+1) ∧
    ((j:ℝ)+1)*M i (j+1) ≤ 4*q*M i (j+2)

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_regularity {a b d z : ℝ} {q : ℕ} {M : ℕ → ℕ → ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d) (pq : 3≤q) (pz : 0<z)
    (pl : 128*(a+b+3)*q^2 ≤ d)
    (nn : ∀ i j, 0≤M i j) (s : ∀ i j, M (i+1) j + M i (j+1)=M i j)
    (z0 : M 0 0=z) (z1 : M 0 1=b*z/d) (u : JFLate.Balanced q M) :
    JFLate.Reg a b d z q M := by
  have hq : (3:ℝ) ≤ q := by exact_mod_cast pq
  have q' : (0:ℝ)<q := by linarith
  have aq : 16*(a+1)*q^2 ≤ d := by
    linarith only [pl,mul_nonneg (show 0≤112*a+128*b+368 by positivity) (sq_nonneg (q:ℝ))]
  have bq : 128*(b+1)*q^2 < d := by
    linarith only [pl,mul_pos (show 0<128*a+256 by positivity) (sq_pos_of_pos q')]
  have xmon (i j : ℕ) : M i j ≤ M 0 j := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => linarith only [s i j,nn i (j+1),ih]
  have mx (i : ℕ) : z-(i:ℝ)*M 0 1 ≤ M i 0 := by
    induction i with
    | zero => simp [z0]
    | succ i ih =>
      push_cast
      linarith only [s i 0,xmon i 1,ih]
  have p0 (i : ℕ) (hi : i≤q) : z/2 ≤ M i 0 ∧ M i 0 ≤ z := by
    refine ⟨le_trans ?_ (mx i),(xmon i 0).trans_eq z0⟩
    have e : (i:ℝ)≤q := by exact_mod_cast hi
    have z' : (q:ℝ)≤(q:ℝ)^2 := by nlinarith
    have t : 2*(i:ℝ)*b≤d := by
      linarith only [bq,mul_le_mul_of_nonneg_right (e.trans z') hb.le,
        mul_nonneg (show 0≤126*b+128 by positivity) (sq_nonneg (q:ℝ))]
    rw [z1]
    field_simp
    linarith
  have m1 (i : ℕ) (hi : i≤q) : M 0 1 ≤ (2*i+1)*M i 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t := (abs_le.mp (u i 0 (by omega)).1).2
      simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,zero_add,one_mul] at t
      have v := s i 1
      have tn : (2*(i:ℝ)+2)*M i 2 ≤ 5/4*M i 1 := by linarith only [t,v]
      have m : (2*(i:ℝ)+3)*M i 2 ≤ 2*M i 1 := by
        linarith only [tn,nn i 1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (nn i 2)]
      push_cast
      linarith only [ih (by omega),m,congrArg (fun x => (2*(i:ℝ)+3)*x) v]
  have ep (j : ℕ) (hj : j<q) : 0<M 0 (j+1) := by
    induction j with
    | zero => rw [z1];positivity
    | succ j ih =>
      have m := (u 0 j (by omega)).2.2
      exact pos_of_mul_pos_right
        (lt_of_lt_of_le (mul_pos (by positivity) (ih (by omega))) m) (by positivity)
  refine ⟨ha,hb,hd,pq,pz,nn,?_,?_,p0,?_,?_⟩
  · intro i j ij
    cases j with
    | zero =>
      have a1 : a+i ≤ (a+1)*q := by
        have : (i:ℝ)<q := by exact_mod_cast (show i<q by omega)
        nlinarith
      have t := mul_le_mul_of_nonneg_left a1 (show (0:ℝ)≤4*q by positivity)
      have c : 2*(4*q*(a+i)) ≤ d := by linarith only [aq,t,show 0≤d from hd.le]
      have p := mul_le_mul_of_nonneg_left (p0 (i+1) (by omega)).1 hd.le
      have r' := mul_le_mul_of_nonneg_left (p0 i (by omega)).2
        (show 0≤4*q*(a+i) by positivity)
      linarith only [p,r',mul_le_mul_of_nonneg_right c pz.le]
    | succ j =>
      have t := (u i j (by omega)).2.1
      have c : a+i ≤ (a+1)*(i+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) i]
      linarith only [mul_le_mul_of_nonneg_left t (show 0≤4*q*(a+1) by positivity),
        mul_le_mul_of_nonneg_right c (mul_nonneg (show (0:ℝ)≤4*q by positivity) (nn i (j+1))),
        mul_le_mul_of_nonneg_right aq (nn (i+1) (j+1))]
  · intro i j pj ij
    obtain ⟨j,rfl⟩ : ∃ n, j=n+1 := ⟨j-1,by omega⟩
    have t := (u i j (by omega)).2.2
    push_cast
    have c : b+(j+1:ℝ) ≤ (b+1)*(j+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    have bq' : 16*(b+1)*q^2 ≤ d := by linarith
    linarith only [mul_le_mul_of_nonneg_left t (show 0≤4*q*(b+1) by positivity),
      mul_le_mul_of_nonneg_right c (mul_nonneg (show (0:ℝ)≤4*q by positivity) (nn i (j+1))),
      mul_le_mul_of_nonneg_right bq' (nn i (j+2))]
  · intro i hi
    have t := (u i 0 (by omega)).2.2
    norm_num at t
    have l : (2*i+1:ℝ)≤2*q := by
      have : (i:ℝ)+2≤q := by exact_mod_cast hi
      linarith
    have z2 : b*z/d ≤ 8*(q:ℝ)^2*M i 2 := by
      rw [← z1]
      linarith only [m1 i (by omega),mul_le_mul_of_nonneg_right l (nn i 1),
        mul_le_mul_of_nonneg_left t q'.le]
    have p : 0<M i 2 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) z2) (by positivity)
    linarith only [mul_lt_mul_of_pos_right bq p,
      mul_le_mul_of_nonneg_left z2 (show 0≤16*(b+1) by positivity)]
  simpa only [Nat.sub_add_cancel (show 1≤q by omega)] using ep (q-1) (by omega)
