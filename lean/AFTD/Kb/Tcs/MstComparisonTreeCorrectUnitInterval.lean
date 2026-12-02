import AFTD.Prelude
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.ComparisonDecisionTreeEvalPositiveAffine
import AFTD.Kb.Tcs.ComparisonWeightsFitOpenInterval
import AFTD.Kb.Tcs.MstTreeOptimalityPositiveAffine
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# mst_comparison_tree_correct_unit_interval

Topic: algorithms   Node: 6d8519b0974c

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; separated-interval comparison adversary.

For a finite connected simple graph, a comparison tree correctly computes minimum spanning trees for all distinct edge weights if and only if it does so when all edge weights lie strictly between zero and one.
-/

open scoped Classical
open Finset

theorem mst_comparison_tree_correct_unit_interval {n m : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (edges : Fin m ≃ G.edgeSet)
    (t : ComparisonDecisionTree m (SimpleGraph (Fin n))) :
    mst_comparison_tree_correct G edges t ↔
    ∀ w : Sym2 (Fin n) → ℝ, Function.Injective (fun i => w (edges i).val) →
      (∀ i, 0 < w (edges i).val ∧ w (edges i).val < 1) →
      let T := comparison_decision_tree_eval (fun i => w (edges i).val) t
      T ≤ G ∧ T.IsTree ∧ (∑ e ∈ T.edgeFinset, w e) = mst_weight G w := by
  constructor
  · intro h w hinj _
    exact h w hinj
  · intro h w hinj
    obtain ⟨a,b,ha,hinterval⟩ := comparison_weights_fit_open_interval
      (fun i => w (edges i).val) 0 1 (by norm_num)
    let w' : Sym2 (Fin n) → ℝ := fun e => a * w e + b
    have inj' : Function.Injective (fun i => w' (edges i).val) := by
      intro i j eq
      apply hinj
      dsimp [w'] at eq
      nlinarith
    have h' := h w' inj' hinterval
    have heval : comparison_decision_tree_eval (fun i => w' (edges i).val) t =
        comparison_decision_tree_eval (fun i => w (edges i).val) t := by
      exact comparison_decision_tree_eval_positive_affine t (fun i => w (edges i).val) a b ha
    dsimp only at h'
    rw [heval] at h'
    refine ⟨h'.1, h'.2.1, ?_⟩
    exact (mst_tree_optimality_positive_affine G _ hG h'.2.1 w a b ha).mp h'.2.2
