import AFTD.Prelude
import AFTD.Kb.Physics.CompleteBipartitePtMatrix
import AFTD.Kb.Physics.CompleteBipartiteEdgeDiff
import AFTD.Kb.Physics.CompleteBipartiteIndex
import AFTD.Kb.Physics.CompleteBipartiteRandomizedNegativity
import AFTD.Kb.Physics.BipartiteNegativity
import AFTD.Kb.Tcs.MatrixTraceNorm

/-!
# complete_bipartite_randomized_negativity_eq_traceNorm_pt

Topic: quantum_mechanics   Node: 05cbab74d531

Provenance: helper lemma. step towards op_2906_randomized_complete_bipartite_negativity_rare_failure_sqrt_law

For all m and all p, the randomized K_{m,m} negativity equals one half of the trace norm of the explicit partial-transpose matrix minus one: N_m(p) = (‖M_m(p)‖₁ - 1)/2.
-/

open Matrix Finset
set_option maxHeartbeats 1800000

/-- Rewrites the randomized negativity as half the trace norm of the explicit partial-transpose matrix minus one. -/
theorem complete_bipartite_randomized_negativity_eq_traceNorm_pt (m : ℕ) (p : ℝ) :
    complete_bipartite_randomized_negativity m p =
      (Matrix.traceNorm (complete_bipartite_pt_matrix m p) - 1) / 2 := by
  unfold complete_bipartite_randomized_negativity bipartite_negativity
  congr 3
  ext x y
  let a := fun e : Fin m × Fin m => if y.1 e.1=1 ∧ x.2 e.2=1 then (-1 : ℂ) else 1
  let b := fun e : Fin m × Fin m => if x.1 e.1=1 ∧ y.2 e.2=1 then (-1 : ℂ) else 1
  have e (i : Fin m × Fin m) : (p : ℂ)*(a i*b i)+(1-(p : ℂ)) =
      (1-2*(p:ℂ))^complete_bipartite_edge_diff x y i := by
    by_cases h : y.1 i.1=1 ∧ x.2 i.2=1 <;> by_cases g : x.1 i.1=1 ∧ y.2 i.2=1 <;>
      simp [a,b,complete_bipartite_edge_diff,h,g] <;> ring
  rw [Matrix.of_apply,Matrix.sum_apply,complete_bipartite_pt_matrix,Matrix.of_apply,
    ←Finset.prod_pow_eq_pow_sum,←show (∏ i, ((p:ℂ)*(a i*b i)+(1-(p:ℂ)))) =
      ∏ i, (1-2*(p:ℂ))^complete_bipartite_edge_diff x y i from prod_congr rfl fun i _ => e i,
    Finset.prod_add,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro F _
  have bc : star (∏ i ∈ F, b i) = ∏ i ∈ F, b i := by
    rw [Complex.star_def,map_prod]
    apply prod_congr rfl
    intro i _
    unfold b
    split <;> simp
  rw [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,prod_mul_distrib,prod_const,prod_const,
    prod_mul_distrib,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod,
    Fintype.card_fin,pow_two]
  change _ * ((1/(2:ℂ)^m * ∏ i ∈ F, a i) * star (1/(2:ℂ)^m * ∏ i ∈ F, b i)) = _
  rw [star_mul,bc,show star (1/(2:ℂ)^m)=1/(2:ℂ)^m by simp,
    show ((1:ℂ)/4)^m = 1/(2:ℂ)^m * (1/(2:ℂ)^m) by
      rw [div_pow,one_pow,div_mul_div_comm,←mul_pow];norm_num]
  push_cast
  ring
