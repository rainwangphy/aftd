import AFTD.Prelude
import AFTD.Kb.Physics.CradleCauchyDifferenceBound
import AFTD.Kb.Physics.CradleQuarticRounding
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# cradle_cumulative_response_rounding

Topic: classical_mechanics   Node: b6c4e7ea1be6

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

With fixed separated nodes and moving nodes as specified, consider the response of each adjacent pair of rows of two real arrays U,Z through the Cauchy kernel. Assume the stated uniform bounds and dual squared increment bounds with weights X. Round an arbitrary vector of cumulative errors to zeros and ones so that all the signed responses to the consecutive differences, including the terminal term, are simultaneously bounded by 540√M, independently of the number of rows and both grid sizes.
-/

namespace CradleResponse
open Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ}

def tail (f : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := fun i =>
  if e : i.val<n then f i-f ⟨i.val+1,Nat.succ_lt_succ e⟩ else f i

theorem cost (f : Fin (n+1) → ℝ) :
    ∑ i, (tail f i)^2 = (∑ i : Fin n, (f i.castSucc-f i.succ)^2)+f (Fin.last n)^2 := by
  rw [Fin.sum_univ_castSucc]
  have e (i : Fin n) : tail f i.castSucc = f i.castSucc - f i.succ := by
    rw [tail,dif_pos (show i.castSucc.val<n from i.isLt)]
    rfl
  simp only [e]
  simp [tail]

theorem dot (f g : Fin (n+1) → ℝ) (i) :
    tail (fun k => f k - g k) i = tail f i - tail g i := by
  unfold tail;split_ifs <;> ring

def wave (U Z : ℕ → Fin d → ℝ) (i : ℕ) (k : Fin d) :=
  U i k*Z (i+1) k + U (i+1) k*Z i k

structure Bounds (U Z : ℕ → Fin d → ℝ) (X : Fin d → ℝ) (L : ℕ) : Prop where
  p : ∀ k, 0 < X k
  z : ∀ k, Z 0 k=0
  u : ∀ i, i ≤ 2^L → ∀ k, (U i k)^2 ≤ 1/(2:ℝ)^L
  v : ∀ i, i ≤ 2^L → ∀ k, X k*(Z i k)^2 ≤ 1/(2:ℝ)^L
  us : ∀ i j, i ≤ j → j ≤ 2^L → ∑ k, (U j k-U i k)^2/X k ≤ (j:ℝ)-i
  vs : ∀ i j, i ≤ j → j ≤ 2^L → ∑ k, (Z j k-Z i k)^2 ≤ (j:ℝ)-i

variable {U Z : ℕ → Fin d → ℝ} {X : Fin d → ℝ}
    (b : Bounds U Z X L)
include b

theorem piece {i j : ℕ} (ij : i ≤ j) (hj : j ≤ 2^L)
    {r s : ℕ} (rs : r ≤ s) (hs : s ≤ 2^L) :
    ∑ k, (U j k*Z s k-U i k*Z r k)^2 ≤
    2*(1/(2:ℝ)^L)*(((j:ℝ)-i)+((s:ℝ)-r)) := by
  have h (k) :
      (U j k*Z s k-U i k*Z r k)^2 ≤ 2*(1/(2:ℝ)^L)*
        ((U j k-U i k)^2/X k+(Z s k-Z r k)^2) := by
    have t : (U j k-U i k)^2*(Z s k)^2 ≤ (1/(2:ℝ)^L)*((U j k-U i k)^2/X k) := by
      rw [←mul_div_assoc,le_div_iff₀ (b.p k)]
      linarith only [mul_le_mul_of_nonneg_left (b.v s hs k) (sq_nonneg (U j k-U i k))]
    have g := mul_le_mul_of_nonneg_right (b.u i (ij.trans hj) k) (sq_nonneg (Z s k-Z r k))
    linarith only [t,g,sq_nonneg ((U j k-U i k)*Z s k-U i k*(Z s k-Z r k))]
  refine (sum_le_sum (s:=univ) (fun k _ => h k)).trans ?_
  rw [←mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (b.us _ _ ij hj) (b.vs _ _ rs hs)) (by positivity)

theorem start : ∑ k, (wave U Z 0 k)^2 ≤ 1/(2:ℝ)^L := by
  have v := b.vs 0 1 (by omega) (one_le_pow₀ (by decide))
  simp only [b.z,sub_zero,Nat.cast_one,Nat.cast_zero] at v
  calc
    _ ≤ ∑ k, 1/(2:ℝ)^L*(Z 1 k)^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [wave,b.z,mul_zero,add_zero,mul_pow]
      exact mul_le_mul_of_nonneg_right (b.u 0 (Nat.zero_le _) k) (sq_nonneg _)
    _ ≤ _ := by rw [←mul_sum];exact mul_le_of_le_one_right (by positivity) v

theorem inc {i j : ℕ} (ij : i ≤ j) (hj : j < 2^L) :
    ∑ k, (wave U Z j k - wave U Z i k)^2 ≤ 16*(((j:ℝ)-i)/2^L) := by
  let A := fun k => U j k*Z (j+1) k - U i k*Z (i+1) k
  let B := fun k => U (j+1) k*Z j k - U (i+1) k*Z i k
  have g : ∑ k, (wave U Z j k-wave U Z i k)^2 ≤ 2*∑ k, A k^2 + 2*∑ k, B k^2 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [show wave U Z j k-wave U Z i k = A k+B k by unfold A B wave;ring]
    linarith only [sq_nonneg (A k-B k)]
  have a := piece b ij hj.le (Nat.succ_le_succ ij) hj
  have c := piece b (Nat.succ_le_succ ij) hj ij hj.le
  push_cast at a c
  unfold A B at g
  refine (g.trans (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)))).trans (le_of_eq ?_)
  ring

end
end CradleResponse

open Finset

theorem cradle_cumulative_response_rounding {n d L : ℕ} {M : ℝ}
    (x : Fin d → ℝ) (y : Fin (n+1) → ℝ)
    (sep : ∀ i j, i ≠ j → 1 ≤ |x i-x j|) (far : ∀ j i, 1 ≤ |x j-y i|)
    (hy : Monotone y) (pM : 1 ≤ M)
    (gap : ∀ i : Fin n, y i.succ-y i.castSucc ≤ M)
    (U Z : ℕ → Fin d → ℝ) (X : Fin d → ℝ)
    (px : ∀ k, 0 < X k) (z0 : ∀ k, Z 0 k=0)
    (u0 : ∀ i, i ≤ 2^L → ∀ k, (U i k)^2 ≤ 1/(2:ℝ)^L)
    (v0 : ∀ i, i ≤ 2^L → ∀ k, X k*(Z i k)^2 ≤ 1/(2:ℝ)^L)
    (us : ∀ i j, i ≤ j → j ≤ 2^L → ∑ k, (U j k-U i k)^2/X k ≤ (j:ℝ)-i)
    (vs : ∀ i j, i ≤ j → j ≤ 2^L → ∑ k, (Z j k-Z i k)^2 ≤ (j:ℝ)-i)
    (u : Fin (n+1) → ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1) :
    let f := fun i j => ∑ k, (U i k*Z (i+1) k + U (i+1) k*Z i k)*(1/(x k-y j))
    ∃ a : Fin (n+1) → ℝ, (∀ j, a j = 0 ∨ a j = 1) ∧
      ∀ i, i < 2^L →
        |(∑ j : Fin n, (a j.castSucc-u j.castSucc)*(f i j.castSucc - f i j.succ))
          + (a (Fin.last n)-u (Fin.last n))*f i (Fin.last n)| ≤ 540*Real.sqrt M := by
  let b : CradleResponse.Bounds U Z X L := ⟨px,z0,u0,v0,us,vs⟩
  let R := 20*Real.sqrt M
  have pm : 0 < M := by linarith
  have pr : 0 < R := by unfold R;positivity
  have rr : R^2=400*M := by unfold R;rw [mul_pow,Real.sq_sqrt pm.le];ring
  let F := fun (w : Fin d → ℝ) j => ∑ k, w k*(1/(x k-y j))
  let A := fun i => CradleResponse.wave U Z i
  let B := fun i j => CradleResponse.tail (F (A i)) j/R
  have h (w : Fin d → ℝ) :
      ∑ j, (CradleResponse.tail (F w) j/R)^2 ≤ (∑ k, w k^2)/16 := by
    simp only [div_pow,←sum_div,CradleResponse.cost,rr]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have t : (∑ i : Fin n, (F w i.castSucc-F w i.succ)^2)+(F w (Fin.last n))^2 ≤
        20*M*∑ k, w k^2 := cradle_cauchy_difference_bound x y sep far hy pM gap w
    linarith only [t,mul_nonneg pm.le (sum_nonneg (s:=univ) fun k _ => sq_nonneg (w k))]
  have h0 : ∑ j, B 0 j^2 ≤ 1 := by
    have t : ∑ k, A 0 k^2 ≤ 1/(2:ℝ)^L := CradleResponse.start b
    have v : 1/(2:ℝ)^L ≤ 1 := one_div_le_one_div_of_le one_pos (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
    exact (h (A 0)).trans (by linarith)
  have step (i j : ℕ) (ij : i ≤ j) (hj : j < 2^L) :
      ∑ k, (B j k-B i k)^2 ≤ ((j:ℝ)-i)/2^L := by
    let w := fun k => A j k-A i k
    have eq : F w = fun k => F (A j) k - F (A i) k := by
      funext k
      unfold w F
      simp only [sub_mul,sum_sub_distrib]
    have g (k) : B j k-B i k = CradleResponse.tail (F w) k/R := by
      rw [eq,CradleResponse.dot]
      unfold B;ring
    simp only [g]
    have t : ∑ k, w k^2 ≤ 16*(((j:ℝ)-i)/2^L) := CradleResponse.inc b ij hj
    exact (h w).trans (by linarith only [t])
  obtain ⟨a,ha,q⟩ := cradle_quartic_rounding B u hu h0 step
  refine ⟨a,ha,fun i hi => ?_⟩
  have e := q i hi
  unfold B at e
  simp only [←mul_div_assoc,←sum_div,abs_div,abs_of_pos pr,div_le_iff₀ pr] at e
  have t : 27*R=540*Real.sqrt M := by unfold R;ring
  rw [Fin.sum_univ_castSucc,t] at e
  have z (j : Fin n) : CradleResponse.tail (F (A i)) j.castSucc =
      F (A i) j.castSucc - F (A i) j.succ := by
    rw [CradleResponse.tail,dif_pos (show j.castSucc.val<n from j.isLt)]
    rfl
  have z' : CradleResponse.tail (F (A i)) (Fin.last n) = F (A i) (Fin.last n) := by
    simp [CradleResponse.tail]
  simp only [z,z'] at e
  exact e
