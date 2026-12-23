import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTerm

/-!
# op4252_monic_zonal_products

Topic: combinatorics   Node: e35ea21d1c6c

Provenance: helper lemma. OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

In dimension d ≥ 5 let A(k)=(k+d−2)/(2k+d−2), b(k)=k A(k−1)/(2k+d−2), R(k)=k(k−1)/(2(2k+d−4)). There are real sequences h,M starting at one with h(k+1)=A(k) h(k) and M(k+1)=b(k+1) M(k). Write P_k=h(k) times the normalized zonal mode. For i ≤ j the product P_i P_j expands, through any cutoff at least i+j, in P_k with coefficients zero above i+j and off parity. The constant is M(i) if i=j and zero otherwise, the leading coefficient is one, and the coefficient at k with k+2=i+j is R(i+j)−R(i)−R(j).
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace EvenZonal
noncomputable section

def A (d k : ℕ) : ℝ := ((k:ℝ)+d-2)/(2*k+d-2)
def B (d k : ℕ) : ℝ := (k:ℝ)/(2*k+d-2)
def b (d k : ℕ) : ℝ := B d k * A d (k-1)
def h (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => A d k * h d k
def mass (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => b d (k+1) * mass d k
def R (d k : ℕ) : ℝ := (k:ℝ)*(k-1)/(2*(2*k+d-4))
def P (d k : ℕ) (x : ℝ) := h d k * spherical_zonal_term d k x

variable {d : ℕ} (hd : 5 ≤ d)
include hd
lemma apos (k : ℕ) : 0 < A d k := by
  have : (5:ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by linarith)
lemma bpos {k : ℕ} (hk : 0 < k) : 0 < b d k := by
  have : (5:ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (div_pos (by positivity) (by linarith)) (apos hd _)
lemma hpos (k : ℕ) : 0 < h d k := by
  induction k with
  | zero => simp [h]
  | succ k ih => exact mul_pos (apos hd _) ih
lemma mpos (k : ℕ) : 0 < mass d k := by
  induction k with
  | zero => simp [mass]
  | succ k ih => exact mul_pos (bpos hd (Nat.succ_pos _)) ih

lemma rstep (k : ℕ) : R d (k+1) = R d k + b d k := by
  have : (5:ℝ) ≤ d := by exact_mod_cast hd
  by_cases hk : k = 0
  · subst k; simp [R,b,B]
  unfold R b A B
  rw [Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  have d1 : 0 < 2*(k:ℝ)+d-2 := by linarith
  have d2 : 0 < 2*(k:ℝ)+d-4 := by linarith
  rw [show 2*((k:ℝ)+1)+d-4 = 2*k+d-2 by ring,
      show 2*((k:ℝ)-1)+d-2 = 2*k+d-4 by ring]
  field_simp (disch := (first | positivity | linarith))
  ring

lemma pzero (x : ℝ) : P d 0 x = 1 := by
  simp [P,h,(spherical_zonal_term_one d 0 (by omega)).2]
lemma pone (k : ℕ) : P d k 1 = h d k := by
  simp [P,(spherical_zonal_term_one d k (by omega)).1]
lemma step (k : ℕ) (x : ℝ) :
    x * P d k x = P d (k+1) x + b d k * P d (k-1) x := by
  have H : h d k = A d (k-1)*h d (k-1) := by
    cases k with
    | zero =>
      have t : (d:ℝ) - 2 ≠ 0 := by
        have : (5:ℝ) ≤ d := by exact_mod_cast hd
        linarith
      simp [h,A,t]
    | succ k => simp [h]
  have L := (op4040_zonal_lowering d (by omega) k x).2
  have r : x * spherical_zonal_term d k x =
      A d k * spherical_zonal_term d (k+1) x + B d k * spherical_zonal_term d (k-1) x := by
    have : (5:ℝ) ≤ d := by exact_mod_cast hd
    have den : 0 < 2*(k:ℝ)+d-2 := by linarith
    unfold A B
    field_simp (disch := (first | positivity | linarith))
    linarith only [L]
  unfold P b
  rw [h,H]
  linear_combination (A d (k-1) * h d (k-1)) * r

end
end EvenZonal

namespace EvenZonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
noncomputable section
variable {d : ℕ} (hd : 5 ≤ d)
structure Expansion (d i j : ℕ) (u : ℕ → ℝ) : Prop where
  eval : ∀ m, i+j ≤ m → ∀ x : ℝ, (∑ k ∈ Finset.range (m+1), u k * P d k x) = P d i x * P d j x
  high : ∀ k, i+j < k → u k = 0
  odd : ∀ k, (i+j)%2 ≠ k%2 → u k = 0
  const : u 0 = if i = j then mass d i else 0
  top : u (i+j) = 1
  penult : ∀ k, k+2 = i+j → u k = R d (i+j) - R d i - R d j

include hd in
theorem expand (i j : ℕ) (ij : i ≤ j) : ∃ u, Expansion d i j u := by
  classical
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero =>
      refine ⟨fun k => if k = j then 1 else 0,?_,?_,?_,?_,?_,?_⟩
      · intro m hm x
        simp [pzero hd,ite_mul,Finset.mem_range,show j < m+1 by omega]
      · intro k hk; simp [show k ≠ j by omega]
      · intro k hk; simp [show k ≠ j by omega]
      · simp [mass]
      · simp
      · intro k hk; simp [show k ≠ j by omega,show R d 0 = 0 by simp [R]]
    | succ i =>
      obtain _ | j := j
      · omega
      obtain ⟨u,U⟩ := ih i (by omega) (j+2) (by omega)
      obtain ⟨v,V⟩ := ih i (by omega) j (by omega)
      obtain ⟨w,W⟩ := ih (i-1) (by omega) (j+1) (by omega)
      refine ⟨fun k => u k + b d (j+1) * v k - b d i * w k,?_,?_,?_,?_,?_,?_⟩
      · intro m hm x
        simp only [sub_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        rw [U.eval m (by omega),V.eval m (by omega),W.eval m (by omega)]
        have st := step hd (j+1) x
        rw [Nat.add_sub_cancel] at st
        linear_combination P d (j+1) x * step hd i x - P d i x * st
      · intro k hk
        simp only [U.high k (by omega),V.high k (by omega),W.high k (by omega),mul_zero,
          add_zero,sub_zero]
      · intro k hk
        rw [U.odd k (by omega),V.odd k (by omega)]
        by_cases hi : i=0
        · subst i; simp [b,B]
        · simp [W.odd k (by omega)]
      · rw [U.const,V.const,W.const,if_neg (by omega : i ≠ j+2),
          if_neg (by omega : i-1 ≠ j+1)]
        by_cases he : i = j
        · subst j; simp [mass]
        · simp [he]
      · have eq : i.succ + j.succ = i+(j+2) := by omega
        rw [eq,U.top,V.high _ (by omega),W.high _ (by omega)]
        ring
      · intro k hk
        have ek : k = i+j := by omega
        rw [U.penult k (by omega),ek,V.top,
          show i.succ+j.succ=i+(j+2) by omega,rstep hd (j+1),rstep hd i]
        by_cases hi : i=0
        · subst i; simp [b,B]; ring
        · rw [show w (i+j)=1 by rw [show i+j = i-1+(j+1) by omega,W.top]]
          ring
end
end EvenZonal

theorem op4252_monic_zonal_products (d : ℕ) (hd : 5 ≤ d) :
    let A (k : ℕ) := ((k:ℝ)+d-2)/(2*k+d-2)
    let b (k : ℕ) := (k:ℝ)/(2*k+d-2) * A (k-1)
    let R (k : ℕ) := (k:ℝ)*(k-1)/(2*(2*k+d-4))
    ∃ h M : ℕ → ℝ, h 0 = 1 ∧ M 0 = 1 ∧
      (∀ k, h (k+1) = A k * h k ∧ M (k+1) = b (k+1) * M k) ∧
      ∀ i j : ℕ, i ≤ j → ∃ u : ℕ → ℝ,
        (∀ m, i+j ≤ m → ∀ x : ℝ,
          (∑ k ∈ Finset.range (m+1), u k * (h k * spherical_zonal_term d k x)) =
            (h i * spherical_zonal_term d i x) * (h j * spherical_zonal_term d j x)) ∧
        (∀ k, i+j < k → u k = 0) ∧ (∀ k, (i+j)%2 ≠ k%2 → u k = 0) ∧
        u 0 = (if i=j then M i else 0) ∧ u (i+j) = 1 ∧
        ∀ k, k+2 = i+j → u k = R (i+j)-R i-R j := by
  intro A b R
  refine ⟨EvenZonal.h d,EvenZonal.mass d,rfl,rfl,fun k => ⟨rfl,rfl⟩,?_⟩
  intro i j hij
  obtain ⟨u,U⟩ := EvenZonal.expand hd i j hij
  exact ⟨u,U.eval,U.high,U.odd,U.const,U.top,U.penult⟩
