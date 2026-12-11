import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraphAdjIff
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraph

/-!
# marked_adjacency_sharpness_graph_not_pos_semidef

Topic: graphs   Node: 4a6b9d38caa8

Provenance: helper lemma. steps 5-6 of the proof of arXiv:2612.10969, Theorem 4.1: I - A(G*) + J is not positive semidefinite

For `marked_adjacency_sharpness_graph` (the graph K_86 ∨ (K_{6,2,1} ∪ K_1) on `Fin 96`), the real 96×96 matrix I - A + J (identity minus adjacency matrix plus the all-ones matrix) is not positive semidefinite.
-/

def in1832_x (i : Fin 96) : ℤ :=
  if i.val < 86 then 0 else if i.val < 92 then -6 else if i.val < 94 then -14
  else if i.val < 95 then -21 else 42

def in1832_adjb (u v : Fin 96) : Bool :=
  decide (u ≠ v ∧ (u.val < 86 ∨ v.val < 86 ∨ (u.val < 95 ∧ v.val < 95 ∧
    ¬ (u.val < 92 ∧ v.val < 92) ∧ ¬ (92 ≤ u.val ∧ u.val < 94 ∧ 92 ≤ v.val ∧ v.val < 94))))

def in1832_m (u v : Fin 96) : ℤ :=
  (if u = v then 1 else 0) - (if in1832_adjb u v then 1 else 0) + 1

theorem in1832_q :
    ∑ i : Fin 96, ∑ j : Fin 96, in1832_x i * (in1832_m i j * in1832_x j) = -42 := by
  decide +kernel

theorem marked_adjacency_sharpness_graph_not_pos_semidef :
    open scoped Classical in
    ¬ ((1 : Matrix (Fin 96) (Fin 96) ℝ) - marked_adjacency_sharpness_graph.adjMatrix ℝ +
      Matrix.of (fun _ _ : Fin 96 => (1 : ℝ))).PosSemidef := by
  classical
  intro h
  have hx := h.dotProduct_mulVec_nonneg (fun i => (in1832_x i : ℝ))
  have hentry : ∀ i j : Fin 96, ((1 : Matrix (Fin 96) (Fin 96) ℝ) -
      marked_adjacency_sharpness_graph.adjMatrix ℝ +
      Matrix.of (fun _ _ : Fin 96 => (1 : ℝ))) i j = (in1832_m i j : ℝ) := by
    intro i j
    have hadj : marked_adjacency_sharpness_graph.Adj i j ↔ in1832_adjb i j = true := by
      rw [marked_adjacency_sharpness_graph_adj_iff]
      simp only [in1832_adjb, decide_eq_true_eq]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply, Matrix.of_apply, in1832_m, hadj]
    push_cast
    rfl
  have hq : (star fun i => (in1832_x i : ℝ)) ⬝ᵥ (Matrix.mulVec ((1 : Matrix (Fin 96) (Fin 96) ℝ) -
      marked_adjacency_sharpness_graph.adjMatrix ℝ +
      Matrix.of (fun _ _ : Fin 96 => (1 : ℝ))) fun i => (in1832_x i : ℝ)) = ((-42 : ℤ) : ℝ) := by
    rw [← in1832_q]
    simp only [dotProduct, Matrix.mulVec, hentry, Pi.star_apply, star_trivial]
    push_cast
    simp only [Finset.mul_sum]
  rw [hq] at hx
  norm_num at hx
