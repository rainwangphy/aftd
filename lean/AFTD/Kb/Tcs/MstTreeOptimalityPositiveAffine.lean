import AFTD.Prelude
import AFTD.Kb.Tcs.MstWeightPositiveAffine
import AFTD.Kb.Tcs.MstWeight

/-!
# mst_tree_optimality_positive_affine

Topic: algorithms   Node: 27ce0e037068

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; separated-interval comparison adversary.

For a connected finite graph and a spanning tree, the tree has minimum weight before a positive affine weight transformation if and only if it does afterward.
-/

open scoped Classical
open Finset

theorem mst_tree_optimality_positive_affine {n : ℕ} (G T : SimpleGraph (Fin n))
    (hG : G.Connected) (hT : T.IsTree) (w : Sym2 (Fin n) → ℝ)
    (a b : ℝ) (ha : 0 < a) :
    ((∑ e ∈ T.edgeFinset, (a * w e + b)) = mst_weight G (fun e => a * w e + b)) ↔
      ((∑ e ∈ T.edgeFinset, w e) = mst_weight G w) := by
  have hc : T.edgeFinset.card = n - 1 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  have hw : (∑ e ∈ T.edgeFinset, (a * w e + b)) =
      a * (∑ e ∈ T.edgeFinset, w e) + b * (n-1 : ℕ) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hc]
    ring
  rw [hw, mst_weight_positive_affine G hG w a b ha]
  constructor <;> intro h <;> nlinarith
