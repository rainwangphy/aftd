import AFTD.Prelude
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart

/-!
# even_normal_quadrature_positive_part_one

Topic: online_algorithms   Node: f825cd8df447

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

The two-node positive-part standard normal quadrature coefficient is one half.
-/

open Finset Filter

theorem even_normal_quadrature_positive_part_one :
    even_normal_quadrature_positive_part 1 = 1/2 := by
  classical
  let H : Polynomial ℝ := (Polynomial.hermite 2).map (Int.castRingHom ℝ)
  have hp : H=(Polynomial.X-1)*(Polynomial.X+1) := by
    change (Polynomial.hermite (1+1)).map (Int.castRingHom ℝ)=_
    rw [Polynomial.hermite_succ,Polynomial.hermite_one]
    simp only [Polynomial.derivative_X,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_one]
    ring
  have hn : H ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0:ℝ)) h
    simp [hp] at he
  have hr : H.roots.toFinset.filter (fun z => 0<z) = {1} := by
    ext z
    rw [Finset.mem_filter,Multiset.mem_toFinset,Polynomial.mem_roots hn,Finset.mem_singleton]
    simp only [Polynomial.IsRoot,hp,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,mul_eq_zero]
    constructor
    · rintro ⟨h,hz⟩; rcases h with h|h <;> linarith
    · rintro rfl; norm_num
  change (∑ z ∈ H.roots.toFinset.filter (fun z => 0<z),
    ((2:ℕ).factorial:ℝ)*z/(H.derivative.eval z)^2)=_
  rw [hr,Finset.sum_singleton,hp]
  norm_num [Polynomial.derivative_mul]
