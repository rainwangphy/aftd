import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583EdgeMultipliers

/-!
# op3583_edge_iterate

Topic: combinatorics   Node: 0cd6f85a06bb

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

Writing y=m−l for l=i+1, the same hypothesis on the lower basis elements gives nonnegative values on the degree m element multiplied by y(y+k)(y+k+1) or by y³/(c+l) for c positive.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_edge_iterate (k : ℝ) (hk : 1 ≤ k) (m : ℕ)
    (ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ j < m, 0 ≤ ψ (op3583_edge_basis k j)) :
    let E := op3583_edge_basis k m
    let y := fun i : ℕ => (m:ℝ)-(i+1)
    (0 ≤ ψ (fun i : ℕ => y i*(y i+k)*(y i+k+1)*E i)) ∧
    (∀ c : ℝ, 0 < c → 0 ≤ ψ (fun i : ℕ => (y i)^3/(c+(i:ℝ)+1)*E i)) := by
  let E := op3583_edge_basis k
  let y := fun i : ℕ => (m:ℝ)-(i+1)
  let L := fun (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) => φ.comp (LinearMap.mulLeft ℝ y)
  have hs (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ j < m, 0 ≤ φ (E j)) (j) (hj : j < m) :
      0 ≤ L φ (E j) := by
    have ht := (op3583_edge_multipliers k hk j φ (fun t ht => h t (by omega))).2.1
    have he : y * E j = ((m:ℝ)-j) • E j + (fun i : ℕ => ((j:ℝ)-(i+1))*E j i) := by
      ext i
      simp only [y,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change 0 ≤ φ (y * E j)
    rw [he,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le)) (h j hj)) ht
  have h1 : 0 ≤ L ψ (E m) := (op3583_edge_multipliers k hk m ψ hp).2.1
  have h2 : 0 ≤ L (L ψ) (E m) := (op3583_edge_multipliers k hk m _ (hs ψ hp)).2.1
  have h3 : 0 ≤ L (L (L ψ)) (E m) := (op3583_edge_multipliers k hk m _ (hs _ (hs ψ hp))).2.1
  constructor

  · have hw : (fun i : ℕ => y i*(y i+k)*(y i+k+1)*E m i) =
        y * (y * (y * E m)) + (2*k+1) • (y * (y * E m)) + (k*(k+1)) • (y * E m) := by
      ext i
      simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change 0 ≤ ψ (fun i : ℕ => y i*(y i+k)*(y i+k+1)*E m i)
    rw [hw,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hk' : 0 < k := by linarith
    exact add_nonneg (add_nonneg h3 (mul_nonneg (by positivity) h2)) (mul_nonneg (by positivity) h1)
  · intro c hc
    have hh := (op3583_edge_multipliers k hk m (L (L (L ψ)))
      (hs _ (hs _ (hs ψ hp)))).2.2 c hc h3
    change 0 ≤ ψ (fun i : ℕ => (y i)^3/(c+(i:ℝ)+1)*E m i)
    exact hh.trans_eq (congrArg ψ (show y * (y * (y *
      (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E m i))) = _ by
        ext i
        simp only [Pi.mul_apply,div_eq_mul_inv]
        ring))
