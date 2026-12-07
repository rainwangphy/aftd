import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2NoThreeColoringColumnGap
import AFTD.Kb.Tcs.Ks2PaperGapParameters

/-!
# ks2_sparse_blocks_soundness

Topic: np_completeness   Node: 68c8115a0ee3

Provenance: helper lemma. arXiv:2611.27740, Section 3, Lemmas 3.3–3.5. Hypergraph rounding, sparse column identities and flat orthogonal blocks in the repeated-frame soundness proof.

For a uniform hypergraph with no proper three-coloring, unit real local columns meeting only on the distinguished edge coordinate, with common vertex averages there and an auxiliary signed sum in [-2,2], force spectral norm at least beta_r for the assembled complex matrix. The exact column energy follows by summing disjoint off-diagonal contributions.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_square_disjoint_column_sum {V : Type*} (S : Finset V) (f : V → ℝ)
    (hf : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u * f v = 0) :
    (∑ v ∈ S,f v)^2 = ∑ v ∈ S,(f v)^2 := by
  classical
  rw [sq, sum_mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [sum_eq_single u]
  · ring
  · intro v hv hn
    exact hf u hu v hv hn.symm
  · exact fun h => (h hu).elim

theorem ks2_sparse_column_identity {V D : Type*} [Fintype D] [DecidableEq D]
    (S : Finset V) (j : D) (w : V → D → ℝ) (a t : ℝ)
    (hw : ∀ v ∈ S, ∑ i, (w v i)^2 = 1)
    (hsep : ∀ i, i ≠ j → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → w u i * w v i = 0) :
    (∑ i, (a*((∑ v ∈ S, w v i) + (if i = j then t else 0)))^2) =
      a^2 * (((∑ v ∈ S, w v j)+t)^2 + (S.card:ℝ) - ∑ v ∈ S,(w v j)^2) := by
  classical
  simp only [mul_pow, ← mul_sum]
  congr 1
  let U := (univ : Finset D).erase j
  have he (g : D → ℝ) : (∑ i ∈ U, g i) + g j = ∑ i, g i :=
    sum_erase_add _ _ (mem_univ j)
  have hlocal (v) (hv : v ∈ S) : (∑ i ∈ U, (w v i)^2) = 1-(w v j)^2 := by
    linarith [he (fun i => (w v i)^2), hw v hv]
  have hoff : (∑ i ∈ U, ((∑ v ∈ S, w v i) + (if i = j then t else 0))^2) =
      (S.card:ℝ) - ∑ v ∈ S,(w v j)^2 := calc
    _ = ∑ i ∈ U, ∑ v ∈ S,(w v i)^2 := by
      apply sum_congr rfl
      intro i hi
      have hh : i ≠ j := (mem_erase.mp hi).1
      simpa [hh] using ks2_square_disjoint_column_sum S (fun v => w v i) (hsep i hh)
    _ = ∑ v ∈ S, ∑ i ∈ U,(w v i)^2 := sum_comm
    _ = ∑ v ∈ S, (1-(w v j)^2) := sum_congr rfl hlocal
    _ = _ := by simp [sum_sub_distrib]
  have h := he (fun i => ((∑ v ∈ S, w v i) + (if i = j then t else 0))^2)
  rw [hoff,if_pos rfl] at h
  linarith

theorem ks2_sparse_blocks_soundness {V D E : Type*} [Fintype D] [DecidableEq D]
    (r : ℕ) (hr : 4 ≤ r) (edge : E → Finset V) (coord : E → D) (hc : ∀ e, (edge e).card = r)
    (hbad : ∀ f : V → Fin 3, ∃ e a, ∀ v ∈ edge e, f v = a)
    (w : E → V → D → ℝ) (y : V → ℝ) (aux : E → ℝ) (haux : ∀ e, |aux e| ≤ 2)
    (hd : ∀ e v, v ∈ edge e → w e v (coord e) = y v)
    (hw : ∀ e v, v ∈ edge e → ∑ i, (w e v i)^2 = 1)
    (hsep : ∀ e i, i ≠ coord e → ∀ u ∈ edge e, ∀ v ∈ edge e, u ≠ v → w e u i * w e v i = 0)
    (Z : Matrix D D ℂ)
    (hz : ∀ e i, Z i (coord e) = (((ks2_paper_alpha r : ℝ)*
      ((∑ v ∈ edge e,w e v i)+(if i = coord e then aux e else 0)) : ℝ):ℂ)) :
    ks2_paper_beta r ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D) Z‖ := by
  apply ks2_no_three_coloring_column_gap r hr edge coord hc hbad y aux haux Z
  intro e
  simp only [hz,Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [ks2_sparse_column_identity (edge e) (coord e) (w e) _ _ (hw e) (hsep e), hc e]
  have h1 := sum_congr (s₁ := edge e) rfl (hd e)
  have h2 := sum_congr (s₁ := edge e) rfl (fun v hv => congrArg (·^2) (hd e v hv))
  rw [h1,h2]
