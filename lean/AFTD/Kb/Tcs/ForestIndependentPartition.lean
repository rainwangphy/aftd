import AFTD.Prelude
import AFTD.Kb.Tcs.ForestReductionStable
import AFTD.Kb.Tcs.ForestRealStable
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestDisjointReduction
import AFTD.Kb.Tcs.ForestEdgePolynomial
import AFTD.Kb.Tcs.ForestGramPolynomial

/-!
# forest_independent_partition

Topic: combinatorics   Node: f73d63338fb7

Provenance: original. Related work: arXiv:2612.21051, Section 8, OP-3677. A necessary equality in the five independent partitions follows from the comparisons of Section 6. This is the elementary part of the screening calculation, without assuming equality in any loop case.

For any natural m, complex m by 4 matrix W and real-linear map Ψ from real polynomials in m variables to real bivariate polynomials satisfying forest_disjoint_reduction W Ψ, take any π from Fin 4 to Fin 4 with π 0≠π 1 and π 2≠π 3 and neither (π 0=π 2 and π 1=π 3) nor (π 0=π 3 and π 1=π 2). Then Ψ applied to forest_gram_polynomial W (forest_block_matrix π) equals forest_edge_polynomial 1 1 1 1.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_edge_stability (a b c d : ℝ) (hd : 0 < d)
    (hs : forest_real_stable (forest_edge_polynomial a b c d)) : a*d ≤ b*c := by
  have he (x y : ℂ) :
      MvPolynomial.eval₂ Complex.ofRealHom ![x,y] (forest_edge_polynomial a b c d) =
        a*x*y + b*x + c*y + d := by
    simp [forest_edge_polynomial,MvPolynomial.eval₂_add,MvPolynomial.eval₂_mul]
  rcases hs with h|h
  · specialize he 0 0
    rw [h] at he
    simp at he
    exact (hd.ne (by exact_mod_cast he)).elim
  by_contra! hh
  let x : ℂ := -((c:ℂ)*Complex.I+d)/((a:ℂ)*Complex.I+b)
  have ha : 0 < a^2+b^2 := by
    by_cases h0 : b = 0
    · have he : a ≠ 0 := by intro h1; rw [h1,h0] at hh; linarith
      positivity
    positivity
  have hx : 0 < x.im := by
    simp [x,Complex.div_im,Complex.normSq_apply]
    apply div_lt_div_of_pos_right <;> nlinarith
  apply h ![x,Complex.I] (by intro i; fin_cases i <;> simp [hx])
  rw [he]
  have hz : (a:ℂ)*Complex.I+b ≠ 0 := by
    intro e
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp at h1 h2
    simp [h1,h2] at ha
  unfold x
  field_simp
  ring

theorem forest_independent_exact (a b c d : ℝ) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hb' : b ≤ 1) (hc' : c ≤ 1)
    (hs : forest_real_stable (forest_edge_polynomial a b c d)) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have h := forest_edge_stability a b c d (by linarith) hs
  have h1 : 1 ≤ a*d := one_le_mul_of_one_le_of_one_le ha hd
  have h2 : b*c ≤ 1 := mul_le_one₀ hb' hc hc'
  have h3 := mul_le_mul_of_nonneg_left hc' hb
  have h4 := mul_le_mul_of_nonneg_right hb' hc
  have h5 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ a)
  have h6 := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ d)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem forest_independent_partition {m : ℕ} {W : Matrix (Fin m) (Fin 4) ℂ}
    {Ψ : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ}
    (h : forest_disjoint_reduction W Ψ)
    (π : Fin 4 → Fin 4) (he : π 0 ≠ π 1) (hf : π 2 ≠ π 3)
    (hp : ¬ ((π 0 = π 2 ∧ π 1 = π 3) ∨ (π 0 = π 3 ∧ π 1 = π 2))) :
    Ψ (forest_gram_polynomial W (forest_block_matrix π)) =
      forest_edge_polynomial 1 1 1 1 := by
  obtain ⟨a,b,c,d,eq,_,hb,hc,hd,ha,hb',hc'⟩ := h.2.1 π
  have hs := forest_reduction_stable h (forest_block_positive π)
  rw [eq] at hs ⊢
  simp [he,hf,hp] at ha hb' hc'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := forest_independent_exact a b c d ha hd hb hc hb' hc' hs
  rfl
