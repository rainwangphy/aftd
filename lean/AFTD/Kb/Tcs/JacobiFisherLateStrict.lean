import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.JacobiFisherMixedBalance
import AFTD.Kb.Tcs.JacobiFisherMixedRegularity
import AFTD.Kb.Tcs.JacobiFisherMixedStart
import AFTD.Kb.Tcs.JacobiFisherMixedBounds
import AFTD.Kb.Tcs.JacobiFisherMixedRecursion
import AFTD.Kb.Tcs.JacobiFisherMixedTransfer
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# jacobi_fisher_late_strict

Topic: combinatorics   Node: 5f80b239af4f

Provenance: original. Related work: OP-3727. Partial result on the Jacobi iterate question raised here from arXiv:2612.17520, Section 4. The beta moment estimates and the subtraction recurrences bound every normalized mixed derivative coefficient. Group the first three terms as a quadratic, using two consecutive beta ratios to control its discriminant. Treat zero by its last coefficient.

For all positive a,b, natural q≥3 and p≥128((a+b+3)q)², the Jacobi–Fisher iterate after p−q steps is strictly positive everywhere on [0,1]. The start is X^e times the square of the shifted Jacobi polynomial of degree floor(p/2) with parameters b,a−1+e, where e is the parity of p. At remaining degree n the lowering is x(1−x)F″+(a−(a+b)x)F′+n(n+a+b−1)F.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1800000
variable {a b d z : ℝ} {q : ℕ} {W : Func} {M : ℕ → ℕ → ℝ} {F : ℕ → ℕ → ℕ → ℕ → ℝ}

lemma weights (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (i j : ℕ) :
    (b+j)*V W (i+1) j 1=(a+i)*V W i (j+1) 1 := by
  have e := (beta ha hb w pw i j).1.mean
  rw [vx,vy,mul_one,mul_one,Y,map_sub]
  linarith

lemma bw (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1) (q : ℕ) (pq : 3≤q) :
    b*V W q 0 1*V W (q-2) 2 1 ≤ 2*(b+1)*(V W (q-1) 1 1)^2 := by
  have e := weights ha hb w pw (q-1) 0
  have f := weights ha hb w pw (q-2) 1
  rw [Nat.sub_add_cancel (by omega : 1≤q),Nat.cast_zero,add_zero] at e
  rw [show q-2+1=q-1 by omega,Nat.cast_one] at f
  have h : a+↑(q-1:ℕ) ≤ 2*(a+↑(q-2:ℕ)) := by
    rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub (by omega : 2≤q)]
    push_cast
    have : (3:ℝ)≤q := by exact_mod_cast pq
    linarith
  rw [e]
  have p := (beta ha hb w pw (q-1) 1).2
  have t := (beta ha hb w pw (q-2) 2).2
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos p t).le,
    congrArg (fun z => V W (q-1) 1 1*z) f]

lemma boundQuad {n x y u v t : ℝ} (pn : 3≤n) (pd : 0<d) (pz : 0<z) (pb : 0<b)
    (pu : 0<u) (pv : 0<v) (pt : 0<t) (px : 0<x)
    (pw : b*u*t ≤ 2*(b+1)*v^2) :
    0 < z/4/u*x^2 + n*(-(b*z/d)/v*x*y) +
      (n*(n-1)/2)*(8*(b+1)*(b*z/d)/d/t*y^2) := by
  let A := z/4/u
  let B := n*(b*z/d)/v
  let C := (n*(n-1)/2)*(8*(b+1)*(b*z/d)/d/t)
  have n0 : 0<n := by linarith
  have n1 : 0<n-1 := by linarith
  have pc : 0<C := by unfold C;positivity
  have e : B^2 < 4*A*C := by
    have g : n*(b*u*t)<4*(n-1)*((b+1)*v^2) := by
      have l : 2*n<4*(n-1) := by linarith
      linarith only [mul_le_mul_of_nonneg_left pw n0.le,
        mul_lt_mul_of_pos_right l (show 0<(b+1)*v^2 by positivity)]
    unfold B A C
    field_simp
    linarith only [g]
  have h : 0 < (4*A*C-B^2)*x^2+(2*C*y-B*x)^2 := by
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) (sq_pos_of_pos px)) (sq_nonneg _)
  rw [show z/4/u*x^2 + n*(-(b*z/d)/v*x*y) +
      (n*(n-1)/2)*(8*(b+1)*(b*z/d)/d/t*y^2)=A*x^2-B*x*y+C*y^2 by unfold A B C;ring]
  apply pos_of_mul_pos_right _ (show 0≤4*C by positivity)
  linarith only [h]

lemma three (w : good W a b) (pw : 0<W 1) (r : Reg a b d z q M)
    (t : Chain a b d M F) (x : ℝ) (px : 0<x) (py : x≤1) :
    0 < ∑ j ∈ range 3, (q.choose j:ℝ)*(F (q-j) j (q-j) j/V W (q-j) j 1*x^(q-j)*(1-x)^j) := by
  have hq := r.pq
  have hq' : (3:ℝ)≤q := by exact_mod_cast hq
  have pq : (0:ℝ)<q := by linarith
  have p0 := (beta r.ha r.hb w pw q 0).2
  have p1 := (beta r.ha r.hb w pw (q-1) 1).2
  have p2 := (beta r.ha r.hb w pw (q-2) 2).2
  have o : z/4≤F q 0 q 0 := by
    have a1 := (leftbd r t q q 0 le_rfl (by omega)).1
    linarith only [a1,(r.p0 q le_rfl).1,
      mul_le_mul_of_nonneg_right (fraclo hq (le_refl q)) (r.nn q 0)]
  have l := (onebd r t (q-1) (q-1) 1 le_rfl le_rfl (by omega)).1
  have b' : 8*(b+1)*(b*z/d)/d≤F (q-2) 2 (q-2) 2 := by
    have a1 := (jacobi_fisher_mixed_bounds r t (q-2) 2 (q-2) 2 le_rfl le_rfl (by omega) (by omega)).1
    have c := r.p2 (q-2) (by omega)
    have h : 8*(b+1)*(b*z/d)/d ≤ M (q-2) 2/2 := by
      rw [div_le_iff₀ r.hd]
      linarith only [c]
    linarith only [a1,h,mul_le_mul_of_nonneg_right
      (fraclo hq (show q-2+2≤q by omega)) (r.nn (q-2) 2)]
  have e := boundQuad (y:=1-x) hq' r.hd r.pz r.hb p0 p1 p2 px (bw r.ha r.hb w pw q hq)
  have z2 : ((q.choose 2):ℝ)=q*(q-1:ℝ)/2 := by
    have v := Nat.choose_succ_right_eq q 1
    rw [Nat.choose_one_right] at v
    rw [eq_div_iff (by norm_num : (2:ℝ)≠0),←Nat.cast_one (R:=ℝ),
      ← Nat.cast_sub (by omega : 1≤q)]
    exact_mod_cast v
  have ex : x^q=x^(q-2)*x^2 := by rw [←pow_add, Nat.sub_add_cancel (by omega : 2≤q)]
  have ey : x^(q-1)=x^(q-2)*x := by rw [←pow_succ,show q-2+1=q-1 by omega]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,Nat.sub_zero,pow_zero,mul_one,one_mul,pow_one,z2]
  have y : 0≤1-x := sub_nonneg.mpr py
  have h0 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right o p0.le)
    (pow_nonneg px.le q)
  have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l p1.le)
    (show (0:ℝ)≤q*x^(q-1)*(1-x) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b' p2.le)
    (show (0:ℝ)≤(q*(q-1:ℝ)/2)*x^(q-2)*(1-x)^2 by
      have : 0<(q:ℝ)-1 := by linarith
      positivity)
  rw [ex] at h0 ⊢
  rw [ey] at h1 ⊢
  linarith only [mul_pos (pow_pos px (q-2)) e,h0,h1,h2]

lemma allpos (w : good W a b) (pw : 0<W 1) (r : Reg a b d z q M)
    (t : Chain a b d M F) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 < poly W q (fun i j => F i j i j) x := by
  unfold poly
  have pq := r.pq
  rcases hx.1.eq_or_lt with h|h
  · subst x
    rw [sum_eq_single q]
    · have e := (jacobi_fisher_mixed_bounds r t 0 q 0 q le_rfl le_rfl (by omega) (by omega)).1
      have l := fraclo pq (le_refl q)
      simp only [zero_add] at e
      have p := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by norm_num) l) r.endpos) e
      simpa using div_pos p (beta r.ha r.hb w pw 0 q).2
    · intro i hi ne
      simp [zero_pow (show q-i≠0 by have := mem_range.mp hi;omega)]
    simp
  apply lt_of_lt_of_le (three w pw r t x h hx.2)
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro i hi hn'
  have le := mem_range.mp hi
  have ge : 3 ≤ i := le_of_not_gt (by simpa using hn')
  have e := (jacobi_fisher_mixed_bounds r t (q-i) i (q-i) i le_rfl le_rfl (by omega) (by omega)).1
  have f := fraclo pq (show q-i+i≤q by omega)
  have g := le_trans (mul_nonneg (le_trans (by norm_num) f) (r.nn (q-i) i)) e
  have u := (beta r.ha r.hb w pw (q-i) i).2
  have v := sub_nonneg.mpr hx.2
  positivity

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_late_strict (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (p q : ℕ) (pq : 3≤q) (big : 128*((a+b+3)*q)^2 ≤ p)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 < (jacobi_fisher_iterate a b p (p-q)).eval x := by
  obtain ⟨W,pw,w⟩ := JF.exists_weight ha hb
  have v : 0<W 1 := pw.symm ▸ one_pos
  have le : q≤p := by
    have q0 : (3:ℝ)≤q := by exact_mod_cast pq
    have e : (q:ℝ)≤(a+b+3)*q := by nlinarith
    exact_mod_cast (show (q:ℝ)≤p by nlinarith)
  have r := jacobi_fisher_mixed_start a b ha hb w v p q pq big
  apply jacobi_fisher_mixed_transfer ha hb w v p q (by omega) le x
  exact JFLate.allpos w v r (jacobi_fisher_mixed_recursion a b p W ha hb (by positivity) w v _) x hx
