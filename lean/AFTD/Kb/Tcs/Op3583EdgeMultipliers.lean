import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarNeighbors

/-!
# op3583_edge_multipliers

Topic: combinatorics   Node: 054e34b05978

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

A real linear functional nonnegative on the edge basis below m is nonnegative on the degree m element multiplied by m²−l² or m−l, where l=i+1. If also nonnegative on the degree m element, it remains so on division by c+l for any c > 0.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_edge_multipliers (k : ℝ) (hk : 1 ≤ k) (m : ℕ)
    (ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ j < m, 0 ≤ ψ (op3583_edge_basis k j)) :
    let E := op3583_edge_basis k m
    0 ≤ ψ (fun i : ℕ => ((m:ℝ)^2-((i:ℝ)+1)^2)*E i) ∧
    0 ≤ ψ (fun i : ℕ => ((m:ℝ)-(i+1))*E i) ∧
    (∀ c : ℝ, 0 < c → 0 ≤ ψ E → 0 ≤ ψ (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E i)) := by
  let E := op3583_edge_basis k
  let D := fun (n i : ℕ) => ((n:ℝ)^2-((i:ℝ)+1)^2)*E n i
  have hz : E 0 = 0 := by ext i; simp [E,op3583_edge_basis,op3583_slice]
  have hd (n : ℕ) (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ j < n, 0 ≤ φ (E j)) :
      0 ≤ φ (D n) := by
    induction n with
    | zero => simp [D,hz]; exact le_of_eq (map_zero φ).symm
    | succ n ih =>
      have hrec : D (n+1) = (k*(2*n+k)) • E n + D n := by
        ext i
        have h1 := (op3583_planar_neighbors k hk n i).2.2.2
        simp only [D,E,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        linear_combination -h1
      have hk' : 0 < k := by linarith
      rw [hrec,map_add,map_smul,smul_eq_mul]
      exact add_nonneg (mul_nonneg (by positivity) (h n (by omega))) (ih (fun j hj => h j (by omega)))
  induction m using Nat.strong_induction_on generalizing ψ with
  | h m ih =>
    have hy (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ j < m, 0 ≤ φ (E j)) :
        0 ≤ φ (fun i : ℕ => ((m:ℝ)-(i+1))*E m i) := by
      by_cases hm : m = 0
      · simp [hm,hz]; exact le_of_eq (map_zero φ).symm
      have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      let f := fun i : ℕ => ((m:ℝ)+i+1)⁻¹
      have he : (fun i : ℕ => ((m:ℝ)-(i+1))*E m i) = f * D m := by
        ext i
        simp only [Pi.mul_apply,D,f]
        field_simp
        ring
      rw [he]
      apply hd m (φ.comp (LinearMap.mulLeft ℝ f))
      intro j hj
      exact (ih j hj φ (fun l hl => h l (by omega))).2.2 _ hm' (h _ hj)
    refine ⟨hd m ψ hp,hy ψ hp,?_⟩
    intro c hc he
    let f := fun i : ℕ => (c+(i:ℝ)+1)⁻¹
    have hf := hy (ψ.comp (LinearMap.mulLeft ℝ f)) (fun j hj =>
      (ih j hj ψ (fun l hl => hp l (by omega))).2.2 c hc (hp j hj))
    have hpos : 0 < c+(m:ℝ) := by positivity
    apply nonneg_of_mul_nonneg_right _ hpos
    rw [← smul_eq_mul,← map_smul]
    have hw : (c+(m:ℝ)) • (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E m i) =
        E m + f * (fun i : ℕ => ((m:ℝ)-(i+1))*E m i) := by
      ext i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,f]
      field_simp
      ring
    change 0 ≤ ψ ((c+(m:ℝ)) • (fun i : ℕ => (c+(i:ℝ)+1)⁻¹ * E m i))
    rw [hw,map_add]
    exact add_nonneg he hf
