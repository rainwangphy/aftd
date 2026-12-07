import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2HypergraphBlockSoundness
import AFTD.Kb.Tcs.Ks2RectBlockColumns
import AFTD.Kb.Tcs.Ks2RotationUniformLoss

/-!
# ks2_hypergraph_block_completeness

Topic: np_completeness   Node: e58d733a6970

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

Suppose every coordinate belongs to the vertex supports specified by its incidence fiber. If one vertex two-coloring has signed sum zero, two, or minus two on each shared coordinate and private coordinates have singleton fibers, the two edge indicators and r+1 private indicators can be signed so that the entire scaled block matrix vanishes, for even r.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_sum_balanced_signs (a b : ℕ) :
    ∃ s : Fin (a+b) → Bool, ∑ i, ks2_sign (s i) = (a:ℝ) - (b:ℝ) := by
  refine ⟨Fin.addCases (fun _ => true) (fun _ => false),?_⟩
  rw [Fin.sum_univ_add]
  simp [ks2_sign,sub_eq_add_neg]

theorem ks2_odd_auxiliary_signs (r : ℕ) (hr : Even r) (b : Bool) :
    ∃ s : Fin (r+1) → Bool, ∑ i, ks2_sign (s i) = -(ks2_sign b) := by
  obtain ⟨k,hk⟩ := hr
  cases b
  · rw [show r+1=(k+1)+k by omega]
    simpa [ks2_sign] using ks2_sum_balanced_signs (k+1) k
  · rw [show r+1=k+(k+1) by omega]
    simpa [ks2_sign] using ks2_sum_balanced_signs k (k+1)

theorem ks2_signed_block_const {D T : Type*} [Fintype T] [DecidableEq T]
    (B : Matrix D T ℝ) (b : ℝ) (i j : D) :
    ks2_signed_block B (fun _ => b) i j = b*(B * B.transpose) i j := by
  rw [ks2_signed_block_apply, Matrix.mul_apply, mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Matrix.transpose_apply]
  ring

theorem ks2_two_auxiliary_signs (b : ℝ) (h : b=0 ∨ b=2 ∨ b= -2) :
    ∃ s : Fin 2 → Bool, ∑ i, ks2_sign (s i) = -b := by
  rcases h with h|h|h <;> subst b
  · simpa using ks2_sum_balanced_signs 1 1
  · simpa using ks2_sum_balanced_signs 0 2
  · simpa using ks2_sum_balanced_signs 2 0

theorem ks2_hypergraph_block_completeness {V D : Type*} [Fintype V] [DecidableEq V] [DecidableEq D]
    {T : V → Type*} [∀ v,Fintype (T v)] [∀ v,DecidableEq (T v)]
    (r : ℕ) (hr : Even r) (S : V → Finset D) (fiber : D → Finset V)
    (hinc : ∀ j v, j ∈ S v ↔ v ∈ fiber j) (shared : D → Bool)
    (B : ∀ v, Matrix D (T v) ℝ)
    (hg : ∀ v, B v * (B v).transpose = Matrix.diagonal (fun i => if i ∈ S v then (1:ℝ) else 0))
    (f : V → Bool) (hgood : ∀ i, shared i = true →
      (∑ v ∈ fiber i,ks2_sign (f v)) = 0 ∨ (∑ v ∈ fiber i,ks2_sign (f v)) = 2 ∨
        (∑ v ∈ fiber i,ks2_sign (f v)) = -2)
    (hprivate : ∀ i, shared i = false → ∃ v, fiber i = {v}) (a : ℝ) :
    ∃ aux : (i : D) → Fin (if shared i then 2 else r+1) → Bool,
      ks2_blocks_assembled B (fun v _ => ks2_sign (f v))
        (fun i => ∑ k, ks2_sign (aux i k)) a = 0 := by
  classical
  have hh (i : D) : ∃ s : Fin (if shared i then 2 else r+1) → Bool,
      (∑ k, ks2_sign (s k)) = -(∑ v ∈ fiber i, ks2_sign (f v)) := by
    cases h : shared i
    · obtain ⟨v,hv⟩ := hprivate i h
      simpa [hv] using ks2_odd_auxiliary_signs r hr (f v)
    · exact ks2_two_auxiliary_signs _ (hgood i h)
  choose aux haux using hh
  refine ⟨aux,?_⟩
  ext i j
  simp only [ks2_blocks_assembled,ks2_signed_block_const,hg,Matrix.diagonal_apply, Matrix.zero_apply]
  by_cases hij : i=j
  · subst j
    simp only [if_pos rfl, haux, mul_ite, mul_one, mul_zero]
    have hf : (univ.filter fun v => i ∈ S v) = fiber i := by ext v; simp [hinc]
    simp [← sum_filter,hf]
  · simp [hij]
