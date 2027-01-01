import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricFrameReciprocal
import AFTD.Kb.Tcs.HypermetricStationaryReverseTest

/-!
# hypermetric_stationary_variance_reduction

Topic: combinatorics   Node: c4e4c0136c5d

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

Assume the stationary coordinate hypotheses, and for every i,j,l with exactly one of Lᵢⱼ,Lᵢₗ strictly positive assume Xᵢⱼ²/Bⱼₗ ≤ ∑ₖ Aᵢₖ²Lₖⱼ/Xₖₗ. Then all entries of L are nonnegative.
-/

open Matrix Finset in
theorem hypermetric_stationary_variance_reduction
    (s : ℕ) (hs : 1 ≤ s)
    (A : Fin (s+1) → Fin (s+1) → ℝ)
    (B : Fin s → Fin s → ℝ)
    (X L : Fin (s+1) → Fin s → ℝ)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i) (bsym : ∀ j l, B j l = B l j)
    (neg : ∀ v : Fin (s+1) → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
      (∑ i, ∑ k, v i * v k * A i k) < 0)
    (mass : ∀ j, ∑ i, L i j = 1)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1)
    (test : ∀ i j l, ¬ (0 < L i j ↔ 0 < L i l) →
      X i j ^ 2 / B j l ≤ ∑ k, A i k ^ 2 * L k j / X k l) :
    ∀ i j, 0 ≤ L i j := by
  let D : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := of A
  let C : Matrix (Fin s) (Fin s) ℝ := of fun j l => (B j l)⁻¹
  let M : Matrix (Fin (s+1)) (Fin s) ℝ := of L
  have d : Dᵀ = D := by ext i k; exact asym k i
  have n (u : Fin (s+1) → ℝ) (hu : (∑ i, u i) = 0) (e : u ≠ 0) : u ⬝ᵥ D *ᵥ u < 0 := by
    simpa only [D, mulVec, dotProduct, of_apply, mul_sum, mul_assoc, mul_comm, mul_left_comm]
      using neg u e hu
  have x (i j) : D i ⬝ᵥ Mᵀ j = X i j := mix i j
  have div (j l) : Mᵀ j ⬝ᵥ D *ᵥ Mᵀ l =
      (if j = l then 2 else 1) * B j l := by
    rw [dotProduct_comm]
    have v : (∑ i, X i l * L i j) = (if l = j then 2 else 1) * B l j :=
      (div_eq_iff (hb l j).ne').mp (q l j)
    calc
      _ = ∑ i, X i l * L i j := sum_congr rfl fun i _ => congrArg (· * L i j) (x i l)
      _ = _ := by rw [v,bsym l j]; simp only [eq_comm (a:=l) (b:=j)]
  let G := Matrix.of fun j l => ((if j = l then 2 else 1) : ℝ) * B j l
  have cpos : C.PosDef := by
    have pd := hypermetric_frame_reciprocal D M d (0 : Fin (s+1)) (aa 0)
      (fun u hu => by
        by_cases z : u = 0
        · simp [z]
        exact (n u hu z).le) mass G div (by
          intro j l
          simp only [G, Matrix.of_apply]
          split
          · exact mul_pos (by norm_num) (hb _ _)
          · exact mul_pos (by norm_num) (hb _ _))
    convert pd using 1
    ext j l
    change (B j l)⁻¹ = (if j = l then (2:ℝ) else 1) * (((if j = l then 2 else 1) : ℝ) * B j l)⁻¹
    split <;> field_simp [(hb j l).ne']
  exact hypermetric_stationary_reverse_test s hs A B X L ha hb hx aa asym bsym
    neg mass mix dual p q cpos test
