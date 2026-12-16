import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularMultiplier
import AFTD.Kb.Tcs.JacobiFisherAngularProjection
import AFTD.Kb.Tcs.JacobiFisherAngularSquareSeries
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_angular_linear_projection

Topic: combinatorics   Node: 1804fb04f3e0

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Track the coefficients of each reflected iterate by the angular multiplier recurrence. The linear survivor is a multiple of X, so the first projection vanishes at remaining degree one.

For L≥1 and k≥1 the angular moment sequence Z(L,1,k) has zero first projection at μ=L+k/2.
-/

open Finset Polynomial
namespace JFAng
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def A (L : ℝ) (k q j : ℕ) :=
  (-1:ℝ)^j*r (q+k+2*L) j*r L j/(r (2*L+k) j*r (L+k+1/2) j)*P L q k (L+j)

lemma astep {L : ℝ} (hl : 0<L) (k q j : ℕ) (hq : 1≤(q:ℝ)) :
    (q+j+L:ℝ)*A L k (q+1) j+(L-1/2+j)*A L k (q+1) (j+1) =
    q*(L+k+1)/((2*L+k)*(L+k+1/2))*A L (k+1) q j := by
  let U := (-1:ℝ)^j*r (q+1+k+2*L) j*r L j/(r (2*L+k) (j+1)*r (L+k+1/2) (j+1))
  have h := jacobi_fisher_angular_multiplier hl hq k (L+j)
  refine Eq.trans (b := U * (q*(L+k+1)*P L q (k+1) (L+j))) ?_ ?_
  · rw [h]
    unfold A U
    push_cast
    rw [rl (q+1+k+2*L) j,rl L,rl (2*L+k),rl (L+k+1/2),pow_succ]
    have h1 := rp (show 0<2*L+k by positivity) j
    have h2 := rp (show 0<L+k+1/2 by positivity) j
    field_simp
    ring
  unfold A U
  push_cast
  rw [rf (2*L+k),rf (L+k+1/2),show (q:ℝ)+(k+1)+2*L=q+1+k+2*L by ring,
    ←add_assoc (2*L) (↑k) 1,show L+(↑k+1)+1/2=L+k+1/2+1 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma rstep (L : ℝ) (k q j : ℕ) :
    (R L (q+1+k) (k+1)).coeff j =
    ((j:ℝ)+1)*(L-1/2+j)*(R L (q+1+k) k).coeff (j+1) +
    (q+1-(j:ℝ))*(q+j+L)*(R L (q+1+k) k).coeff j := by
  let p := R L (q+1+k) k
  have e : R L (q+1+k) (k+1) =
      derivative (X*derivative p) - X*derivative (X*derivative p) +
      C (L-1/2-1)*derivative p - C (L-1)*(X*derivative p) + C ((q+1:ℝ)*(q+L))*p := by
    apply Polynomial.funext
    intro x
    unfold p R
    rw [jacobi_fisher_iterate]
    simp [derivative_comp,derivative_mul]
    ring
  rw [e]
  simp only [p,coeff_add,coeff_sub,coeff_C_mul,JF.euler_coeff,coeff_derivative]
  push_cast
  ring

lemma rrep {L : ℝ} (hl : 1≤L) (k q : ℕ) (hq : 1≤q) :
    ∃ c : ℝ, 0<c ∧ ∀ j, (R L (q+k) k).coeff j = c*((q.choose j:ℝ)*A L k q j) := by
  have hl' : 0<L := by linarith
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  induction k generalizing q with
  | zero =>
    have a := rpos hl q
    have b := wp hl' hq' (le_refl 0)
    refine ⟨(R L q 0).coeff 0/w L q 0 0,div_pos a b,fun j => ?_⟩
    rw [Nat.add_zero,gcoeff hl' q j]
    simp only [G,A,P,bz,rz,Nat.cast_zero,add_zero,one_mul,mul_one]
    have u := rp (show 0<L+1/2 by positivity) j
    have v := rp (show 0<2*L by positivity) j
    field_simp
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := ih (q+1) (by omega) (by push_cast;linarith)
    have q' : 0<(q:ℝ) := by linarith
    refine ⟨c*(q+1:ℝ)*(q*(L+k+1)/((2*L+k)*(L+k+1/2))),by positivity,fun j => ?_⟩
    rw [show q+(k+1)=q+1+k by omega,rstep,e,e]
    have a : (q+1:ℝ)*q.choose j=((q+1).choose (j+1):ℝ)*(j+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq q j
    have b : (q.choose j:ℝ)*(q+1:ℝ)=((q+1).choose j:ℝ)*(q+1-(j:ℝ)) := by
      rcases le_or_gt j (q+1) with l|l
      · rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,←Nat.cast_sub l]
        exact_mod_cast Nat.choose_mul_succ_eq q j
      rw [Nat.choose_eq_zero_of_lt l,Nat.choose_eq_zero_of_lt (show q<j by omega)]
      simp
    linear_combination
      c*(q+1:ℝ)*q.choose j*astep hl' k q j hq' -
      c*(L-1/2+j)*A L k (q+1) (j+1)*a - c*(q+j+L)*A L k (q+1) j*b

def F (μ : ℝ) (z : ℕ → ℝ) (n : ℕ) (y : ℝ) :=
  B n (fun j _ => (-1:ℝ)^j*r (n+2*μ) j/r (μ+1/2) j*z j*y^j)

lemma represent {L : ℝ} (hl : 1≤L) (k q : ℕ) (hq : 1≤q) :
    ∃ c : ℝ, 0<c ∧ ∀ y : ℝ, (R L (q+k) k).eval y =
      c*F (L+k/2) (Z L q k) q y := by
  obtain ⟨c,hc,e⟩ := rrep hl k q hq
  have d : (R L (q+k) k).natDegree ≤ q := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [e,Nat.choose_eq_zero_of_lt hj]
    simp
  refine ⟨c,hc,fun y => ?_⟩
  unfold F B
  rw [evalsum _ q d,mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [e,A,Z,show (q:ℝ)+2*(L+k/2)=q+k+2*L by ring,show 2*(L+k/2)=2*L+k by ring]
  have hl' : 0<L := by linarith
  have v := rp (show 0<L+k/2+1/2 by positivity) j
  have inv := inv_mul_cancel₀ v.ne'
  generalize r (L+k/2+1/2) j = W at inv ⊢
  generalize r (L+k+1/2) j = T
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination -c * (q.choose j:ℝ)*(-1:ℝ)^j * r (q+k+2*L) j * r L j *
    (r (2*L+k) j)⁻¹ * T⁻¹ * P L q k (L+j) * y^j * inv
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_linear_projection {L : ℝ} (hl : 1≤L) (k : ℕ) (hk : 1≤k) : D (L+k/2) (Z L 1 k) 1=0 := by
  have p := (jacobi_fisher_last_three_formulas (1/2) (L-1/2) (by norm_num)
    (by linarith) (1+k) (by omega)).2
  obtain ⟨r',_,e,_⟩ := p
  rw [show 1+k-1=k by omega] at e
  obtain ⟨c,hc,u⟩ := represent hl k 1 le_rfl
  have z := u 1
  rw [R,eval_comp,e] at z
  have hz : JFAng.F (L+k/2) (Z L 1 k) 1 1 = 0 := by
    apply mul_left_cancel₀ hc.ne'
    simpa using z.symm
  have m : 0<L+k/2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [←hz]
  generalize Z L 1 k = z'
  simp [D,JFAng.F,bs,rl]
  field_simp
  ring_nf
  simp
