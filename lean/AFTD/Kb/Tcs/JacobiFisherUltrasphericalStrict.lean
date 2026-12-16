import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherAngularKernel
import AFTD.Kb.Tcs.JacobiFisherAngularWeightShift
import AFTD.Kb.Tcs.JacobiFisherAngularMultiplier
import AFTD.Kb.Tcs.JacobiFisherAngularProjection
import AFTD.Kb.Tcs.JacobiFisherAngularProjectionSign
import AFTD.Kb.Tcs.JacobiFisherAngularSquareSeries
import AFTD.Kb.Tcs.JacobiFisherAngularLinearProjection
import AFTD.Kb.Tcs.JacobiFisherAngularAddition
import AFTD.Kb.Tcs.JacobiFisherAngularTransfer
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt

/-!
# jacobi_fisher_ultraspherical_strict

Topic: combinatorics   Node: e53374294c39

Provenance: original. Related work: OP-3727. A strict all-orders partial result on the two-parameter problem proposed here from the angular tests motivated by arXiv:2612.17520, Section 4. Use the shifted Jacobi square series to represent the reflected iterate by angular moments. The strictly increasing kernel gives a strictly positive final projection by truncating its last value and applying the sign transfer estimate. Remove a positive multiple of the last monomial, which changes only that projection. The remaining angular expansion is nonnegative by successive subtraction of shifted squares. At the right endpoint use the positive total mass.

For every real b≥1/2, all natural p,k with 1≤k and k+2≤p and every x in [0,1], the Jacobi–Fisher iterate with a=1/2 is strictly positive. The initial polynomial is X^(p mod 2) times the square of the degree floor(p/2) shifted Jacobi polynomial with parameters b, −1/2+(p mod 2). At each step i use x(1−x)F″+(1/2−(b+1/2)x)F′+(p−i)(p−i+b−1/2)F.
-/

open Finset Polynomial
namespace JFAng
noncomputable section
set_option maxHeartbeats 1400000

lemma lastproj {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k : ℕ) (pk : 1≤k)
    (hz : D (L+k/2) (Z L 1 k) 1 = 0) (d : ℕ) (hd : 1≤d) :
    0 < D (L+k/2) (Z L q k) (d+1) := by
  apply pos_of_mul_pos_right _ (show 0≤L+k/2 by positivity)
  apply pos_of_mul_pos_right _ (show 0≤2*(L+k+1/2) by positivity)
  rw [jacobi_fisher_angular_projection hl]
  have hk := jacobi_fisher_angular_kernel d (L+k/2+1/2) (d+2*(L+k/2)+1) (L+k)
    (2*(L+k/2)) (L+k/2+1) (L+k+3/2) (by positivity) (by positivity)
    (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by linarith)
    (by linarith) (by ring)
  let T := K L k d
  have hm : StrictMono T := hk.2.2 hd
  have z : 0 ≤ B k (fun i l => V L q k i l * T (min i (k-1))) := by
    have f := jacobi_fisher_angular_transfer k (w L q k)
      (fun h => (k.choose h:ℝ)*(r (3/2) h*r L (k-h))) (fun i => T (min i (k-1)))
      (fun _ h => wp hl hq h) (fun _ _ ij jk => order hl hq le_rfl ij jk)
      (fun h _ => mul_nonneg (by positivity)
        (mul_nonneg (rn (by norm_num) _) (rn hl.le _))) (fun i _ => (hk.1 _).le)
      (fun i j ij _ => hm.monotone (min_le_min_right _ ij))
    simp only [B,V,←mul_assoc] at f ⊢
    apply f
    simpa only [B,V,←mul_assoc] using vtotal hl hq k hz
  apply lt_of_le_of_lt z
  unfold B
  rw [sum_range_succ,sum_range_succ]
  apply add_lt_add_of_le_of_lt
  · apply le_of_eq
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [min_eq_left (show i≤k-1 by have := mem_range.mp hi;omega)]
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,
    min_eq_right (Nat.sub_le k 1)]
  apply mul_lt_mul_of_pos_left (hm (show k-1<k by omega))
  simp only [V,rz,mul_one,sub_self,zero_mul,add_zero]
  have p : (0:ℝ)<k := by exact_mod_cast pk
  exact mul_pos (rp (by norm_num) _) (mul_pos (by linarith) (wp hl hq le_rfl))

def spike (n j : ℕ) := if j=n then (-1:ℝ)^n else 0
lemma spike_eval (n : ℕ) (f : ℕ → ℝ) :
    B n (fun i _ => f i*spike n i) = f n*(-1)^n := by
  simp [B,spike]

lemma fp {μ y : ℝ} (hm : 1≤μ) (hy : 0<y) (hy' : y≤1) (n : ℕ) (z : ℕ → ℝ)
    (hd : ∀ m ≤ n, 0 ≤ D μ z m) (hn : 0 < D μ z n) : 0 < F μ z n y := by
  have h : 0<μ := by linarith
  have sw : (-1:ℝ)^n*(-1:ℝ)^n=1 := by rw [←pow_add,←two_mul,pow_mul];norm_num
  have dp : 0 < D μ (spike n) n := by
    rw [D,spike_eval]
    rw [show (-1:ℝ)^n*r (↑n+2*μ-1) n/r μ n*(-1)^n =
          ((-1:ℝ)^n*(-1)^n)*(r (↑n+2*μ-1) n/r μ n) by ring,sw,one_mul]
    exact div_pos (rp (by linarith [Nat.cast_nonneg (α:=ℝ) n]) _) (rp h _)
  have fp' : 0 < F μ (spike n) n y := by
    unfold F
    simp_rw [mul_right_comm _ (spike n _) (y^_)]
    rw [spike_eval]
    rw [show (-1:ℝ)^n*r (↑n+2*μ) n/r (μ+1/2) n*y^n*(-1)^n =
          ((-1:ℝ)^n*(-1)^n)*(r (↑n+2*μ) n/r (μ+1/2) n)*y^n by ring,sw,one_mul]
    exact mul_pos (div_pos (rp (by positivity) _) (rp (by positivity) _)) (pow_pos hy _)
  let c := D μ z n / D μ (spike n) n
  let v := fun j => z j - c*spike n j
  have cp : 0<c := div_pos hn dp
  have e (m : ℕ) (mn : m≤n) : 0 ≤ D μ v m := by
    have e' : D μ v m = D μ z m-c*D μ (spike n) m := by
      simp only [D,v,B,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intros;ring
    rw [e']
    rcases mn.eq_or_lt with rfl|lt
    · simp [c,dp.ne']
    have a : D μ (spike n) m=0 := by
      unfold D B
      apply sum_eq_zero
      intro i hi
      simp [spike,show i≠n by have := mem_range.mp hi;omega]
    rw [a,mul_zero,sub_zero]
    exact hd m mn
  refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos
    (jacobi_fisher_angular_addition hm hy.le hy' n v e) (mul_pos cp fp')) ?_
  simp only [F,v,B,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intros;ring

lemma mass {L q : ℝ} (hl : 0<L) (hq : 1≤q) (k n : ℕ) :
    0 < F (L+k/2) (Z L q k) n 0 := by
  unfold F B
  rw [sum_eq_single 0]
  · simp [Z,P]
    apply sum_pos
    · intro i hi
      have p := wtpos hl hq k i (Nat.le_of_lt_succ (mem_range.mp hi))
      unfold JFAng.wt at p
      linarith only [p]
    exact ⟨0,mem_range.mpr (by omega)⟩
  · intro i _ hi
    simp [zero_pow hi]
  simp
end
end JFAng

open JFAng in
theorem jacobi_fisher_ultraspherical_strict
    (b : ℝ) (hb : 1/2 ≤ b) (p k : ℕ) (hk : 1 ≤ k) (hp : k+2 ≤ p)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 < (jacobi_fisher_iterate (1/2) b p k).eval x := by
  let L := b+1/2
  have hl : 1≤L := by unfold L;linarith
  have h : 0<L := by linarith
  obtain ⟨d,eq⟩ : ∃ d : ℕ, p=d+1+k := ⟨p-k-1,by omega⟩
  have hq : 1≤d+1 := by omega
  have hq' : (1:ℝ)≤↑(d+1:ℕ) := by exact_mod_cast hq
  obtain ⟨c,hc,u⟩ := JFAng.represent hl k (d+1) hq
  have hz := jacobi_fisher_angular_linear_projection hl k hk
  have a := jacobi_fisher_angular_projection_sign h hq' k hz
  have b' := JFAng.lastproj h hq' k hk hz d (by omega)
  have y : 0 < JFAng.F (L+k/2) (JFAng.Z L ↑(d+1:ℕ) k) (d+1) (1-x) := by
    rcases hx.2.eq_or_lt with e|e
    · rw [e,sub_self]
      exact JFAng.mass h hq' k _
    exact JFAng.fp (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by linarith)
      (by linarith [hx.1]) _ _ (fun j _ => a j) b'
  have g := mul_pos hc y
  rw [←u,JFAng.R,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,
    sub_sub_cancel,show L-1/2=b by unfold L;ring,←eq] at g
  exact g
