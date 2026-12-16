import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularKernel
import AFTD.Kb.Tcs.JacobiFisherAngularWeightShift
import AFTD.Kb.Tcs.JacobiFisherAngularProjection
import AFTD.Kb.Tcs.JacobiFisherAngularTransfer
import AFTD.Kb.Tcs.JacobiFisherAngularMultiplier
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# jacobi_fisher_angular_projection_sign

Topic: combinatorics   Node: 83747be2b8f4

Provenance: helper lemma. OP-3727. Auxiliary calculation for the all-orders ultraspherical case suggested by arXiv:2612.17520, Section 4. Compare the first projection to q=1 by the monotone ratio property of the weights. Log-convexity gives a single sign change in the remaining sum, so angular transfer with the nondecreasing kernel preserves the sign.

For L>0, real q≥1 and natural k, if the first projection at q=1 vanishes, then all projections of Z(L,q,k) are nonnegative, at every natural degree.
-/

open Finset
namespace JFAng
noncomputable section
set_option maxHeartbeats 1200000

def wt (L q : ℝ) (k h : ℕ) :=
  (k.choose h:ℝ)*r (1/2) h*r L (k-h)*w L q k h
lemma wtpos {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k h : ℕ) (hk : h≤k) :
    0<wt L q k h :=
  mul_pos (mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk)
    (rp (by norm_num) _)) (rp hl _)) (wp hl hq hk)
lemma tilt {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k i j : ℕ) (ij : i≤j) (jk : j≤k) :
    wt L q k i*wt L 1 k j ≤ wt L q k j*wt L 1 k i := by
  have s : w L q k i*w L 1 k j ≤ w L q k j*w L 1 k i := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij e =>
      apply le_of_mul_le_mul_right _ (wp hl hq (show j≤k by omega))
      have a := mul_le_mul_of_nonneg_right (order hl le_rfl hq (le_refl j) jk) (wp hl hq (show i≤k by omega)).le
      have b := mul_le_mul_of_nonneg_right (e (by omega)) (wp hl hq jk).le
      linarith only [a,b]
  unfold wt
  have p := rp (show (0:ℝ)<1/2 by norm_num) i
  have q' := rp (show (0:ℝ)<1/2 by norm_num) j
  have u := rp hl (k-i)
  have v := rp hl (k-j)
  have e := mul_le_mul_of_nonneg_left s (show 0 ≤
    ((k.choose i:ℝ)*r (1/2) i*r L (k-i))*((k.choose j:ℝ)*r (1/2) j*r L (k-j)) by positivity)
  linarith only [e]

lemma vmass (L q : ℝ) (k : ℕ) :
    (∑ h ∈ range (k+1), wt L q k h*(k/2-(2*(L+k/2+1/2))*h)) =
      -B k (V L q k) := by
  have v := vmom L q k 0
  simp only [Nat.cast_zero,add_zero,rz,mul_one,one_mul] at v
  rw [v]
  unfold M P
  simp only [B,mul_sum,←sum_sub_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro h _
  unfold wt
  ring

lemma vtotal {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k : ℕ)
    (hz : D (L+k/2) (Z L 1 k) 1 = 0) : 0 ≤ B k (V L q k) := by
  have z := jacobi_fisher_angular_projection hl 1 k 0
  simp only [zero_add,hz,mul_zero,K,S,bz,pow_zero,rz,mul_one,div_one] at z
  have e := cov (k+1) (wt L q k) (wt L 1 k)
    (fun h => k/2-(2*(L+k/2+1/2))*h)
    (fun i j ij jk => tilt hl hq k i j ij (by omega))
    (fun i j ij _ => sub_le_sub_left
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ij) (by positivity)) _)
  rw [vmass,vmass,z.symm,neg_zero,mul_zero] at e
  have p : 0 < ∑ i ∈ range (k+1), wt L 1 k i := by
    exact sum_pos (fun i hi => wtpos hl le_rfl k i (Nat.le_of_lt_succ (mem_range.mp hi)))
      ⟨0,mem_range.mpr (by omega)⟩
  exact nonneg_of_mul_nonneg_left (by linarith only [e]) p
end
end JFAng
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

open Finset JFAng in
theorem jacobi_fisher_angular_projection_sign {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k : ℕ)
    (hz : D (L+k/2) (Z L 1 k) 1 = 0) (n : ℕ) :
    0 ≤ D (L+k/2) (Z L q k) n := by
  cases n with
  | zero =>
    simp [D,Z,P]
    apply sum_nonneg
    intro i hi
    have s := wtpos hl hq k i (Nat.le_of_lt_succ (mem_range.mp hi))
    unfold JFAng.wt at s
    linarith only [s]
  | succ d =>
    apply nonneg_of_mul_nonneg_right _ (show 0<L+k/2 by positivity)
    apply nonneg_of_mul_nonneg_right _ (show 0<2*(L+k+1/2) by positivity)
    rw [jacobi_fisher_angular_projection hl]
    have hk := jacobi_fisher_angular_kernel d (L+k/2+1/2) (d+2*(L+k/2)+1) (L+k)
      (2*(L+k/2)) (L+k/2+1) (L+k+3/2) (by positivity) (by positivity)
      (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by linarith)
      (by linarith) (by ring)
    have f := jacobi_fisher_angular_transfer k (w L q k)
      (fun h => (k.choose h:ℝ)*(r (3/2) h*r L (k-h))) (K L k d)
      (fun _ h => wp hl hq h) (fun _ _ ij jk => order hl hq le_rfl ij jk)
      (fun h _ => mul_nonneg (by positivity)
        (mul_nonneg (rn (by norm_num) _) (rn hl.le _))) (fun i _ => (hk.1 i).le)
      (fun i j ij _ => hk.2.1 ij)
    simp only [B,JFAng.V,← mul_assoc] at f ⊢
    apply f
    simpa only [B,JFAng.V,← mul_assoc] using vtotal hl hq k hz
