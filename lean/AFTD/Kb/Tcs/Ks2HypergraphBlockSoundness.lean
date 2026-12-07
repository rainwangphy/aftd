import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2PaperGapParameters
import AFTD.Kb.Tcs.Ks2RectBlockColumns
import AFTD.Kb.Tcs.Ks2SparseBlocksSoundness

/-!
# ks2_hypergraph_block_soundness

Topic: np_completeness   Node: 388677ba6b21

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

In an r-uniform linear incidence layout, embed a flat orthogonal block at each vertex and add diagonal auxiliary signs of total absolute value at most two on edge coordinates. If every three-coloring has a monochromatic edge then every signed assembly has spectral norm at least the explicit beta_r.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable def ks2_blocks_assembled {V D : Type*} [Fintype V] [DecidableEq D] {T : V → Type*}
    [∀ v, Fintype (T v)] [∀ v, DecidableEq (T v)] (B : ∀ v, Matrix D (T v) ℝ)
    (s : ∀ v, T v → ℝ) (u : D → ℝ) (a : ℝ) : Matrix D D ℂ :=
  fun i j => ((a*((∑ v, ks2_signed_block (B v) (s v) i j) + (if i = j then u j else 0)) : ℝ):ℂ)

theorem ks2_hypergraph_block_soundness {V D E : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] {T : V → Type*} [∀ v, Fintype (T v)] [∀ v, DecidableEq (T v)]
    (r : ℕ) (hr : 4 ≤ r) (edge : E → Finset V) (j : E → D) (hc : ∀ e, (edge e).card = r)
    (hbad : ∀ f : V → Fin 3, ∃ e a, ∀ v ∈ edge e, f v = a)
    (S : V → Finset D) (hinc : ∀ e v, j e ∈ S v ↔ v ∈ edge e)
    (hlin : ∀ e i, i ≠ j e → ∀ u ∈ edge e, ∀ v ∈ edge e, u ≠ v → i ∉ S u ∨ i ∉ S v)
    (B : ∀ v, Matrix D (T v) ℝ) (q : V → ℝ)
    (h0 : ∀ v i, i ∉ S v → ∀ k, B v i k = 0)
    (h1 : ∀ v, (B v).transpose * B v = 1)
    (h2 : ∀ v, B v * (B v).transpose = Matrix.diagonal (fun i => if i ∈ S v then (1:ℝ) else 0))
    (hflat : ∀ v i, i ∈ S v → ∀ k, (B v i k)^2 = q v)
    (s : ∀ v, T v → ℝ) (hs : ∀ v k, (s v k)^2 = 1)
    (u : D → ℝ) (hu : ∀ e, |u (j e)| ≤ 2) :
    ks2_paper_beta r ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := D)
      (ks2_blocks_assembled B s u (ks2_paper_alpha r : ℝ))‖ := by
  let w := fun e v i => ks2_signed_block (B v) (s v) i (j e)
  let y := fun v => q v * ∑ k, s v k
  have hblock (e v) (hv : v ∈ edge e) :=
    ks2_rect_block_columns (S v) (B v) (h1 v) (h2 v) (q v) (hflat v) (s v) (hs v) (j e) ((hinc e v).mpr hv)
  apply ks2_sparse_blocks_soundness r hr edge j hc hbad w y (fun e => u (j e)) hu
    (fun e v hv => (hblock e v hv).1) (fun e v hv => (hblock e v hv).2)
  · intro e i hi v hv v' hv' hne
    rcases hlin e i hi v hv v' hv' hne with h|h
    · simp [w,ks2_signed_block_apply,h0 v i h]
    · simp [w,ks2_signed_block_apply,h0 v' i h]
  · intro e i
    have H : (∑ v ∈ edge e, w e v i) = ∑ v, w e v i :=
      sum_subset (subset_univ _) fun v _ hv => by
        have hj : j e ∉ S v := fun hi => hv ((hinc e v).mp hi)
        simp [w,ks2_signed_block_apply,h0 v (j e) hj]
    simp only [ks2_blocks_assembled, H, w]
