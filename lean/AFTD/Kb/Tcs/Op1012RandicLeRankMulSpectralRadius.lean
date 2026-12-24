import AFTD.Prelude
import AFTD.Kb.Tcs.RandicIndex
import AFTD.Kb.Tcs.AdjacencySpectralRadius

/-!
# op1012_randic_le_rank_mul_spectral_radius

Topic: graphs   Node: 44de6ba938d7

Provenance: formalization of a published result. Source: arXiv:2611.03879 Conjecture 3 (#501193). This follows directly from arXiv:2009.08041 Theorem 6, since graph energy has rank(A) nonzero summands bounded by the spectral radius. The Lean proof derives the energy bound independently by expanding each adjacency entry in an orthonormal eigenbasis.

For any connected simple graph G on a finite vertex set V with at least 2 vertices, twice the Randić index of G is at most the matrix rank of its real adjacency matrix times the real adjacency spectral radius of G: 2 * randic_index G ≤ (Matrix.rank (G.adjMatrix ℝ) : ℝ) * (adjacency_spectral_radius G).toReal.
-/

namespace RankRandic
open Finset Matrix

attribute [local instance] Classical.propDecidable in
private lemma two_mul_edge_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → V → ℝ) (hf : ∀ a b, f a b = f b a) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e = ∑ d : G.Dart, f d.fst d.snd := by
  classical
  have hinner : ∀ e ∈ G.edgeFinset,
      ∑ d ∈ (univ : Finset G.Dart).filter (fun d => d.edge = e), f d.fst d.snd
        = 2 * Sym2.lift ⟨f, hf⟩ e := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      have hadde : G.Adj u v := by
        rw [← SimpleGraph.mem_edgeSet]
        exact (SimpleGraph.mem_edgeFinset).1 he
      let d0 : G.Dart := ⟨(u, v), hadde⟩
      have hfilter : (univ : Finset G.Dart).filter (fun d => d.edge = s(u, v)) = {d0, d0.symm} :=
        SimpleGraph.Dart.edge_fiber d0
      rw [hfilter, Finset.sum_pair (SimpleGraph.Dart.symm_ne d0).symm]
      rw [Sym2.lift_mk]
      show f u v + f v u = 2 * f u v
      rw [hf v u]
      ring
  calc 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e
      = ∑ e ∈ G.edgeFinset, 2 * Sym2.lift ⟨f, hf⟩ e := by rw [Finset.mul_sum]
    _ = ∑ e ∈ G.edgeFinset, ∑ d ∈ (univ : Finset G.Dart).filter (fun d => d.edge = e),
          f d.fst d.snd := by
        refine Finset.sum_congr rfl ?_
        intro e he
        rw [hinner e he]
    _ = ∑ d : G.Dart, f d.fst d.snd := by
        rw [Finset.sum_congr rfl (fun e he => Finset.sum_filter _ _), Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro d _
        rw [Finset.sum_ite_eq]
        simp [SimpleGraph.Dart.edge_mem]

attribute [local instance] Classical.propDecidable in
private lemma sum_dart_fst {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℝ) :
    ∑ d : G.Dart, a d.fst = ∑ v, (G.degree v : ℝ) * a v := by
  classical
  let ee : G.Dart ≃ Σ v : V, G.neighborSet v :=
    { toFun := fun d => ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := by intro d; rfl
      right_inv := by intro s; rfl }
  rw [Fintype.sum_equiv ee (fun d : G.Dart => a d.fst) (fun s => a s.1) (by intro d; rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hc : (∑ y : G.neighborSet v, a ((⟨v, y⟩ : Σ w : V, G.neighborSet w).fst))
      = ∑ _y : G.neighborSet v, a v :=
    Finset.sum_congr rfl (fun y _ => rfl)
  rw [hc]
  rw [show (∑ _y : G.neighborSet v, a v) = (Fintype.card (G.neighborSet v) : ℝ) * a v from by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
  rw [SimpleGraph.card_neighborSet_eq_degree]

attribute [local instance] Classical.propDecidable in
private lemma sum_dart_snd {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V → ℝ) :
    ∑ d : G.Dart, a d.snd = ∑ d : G.Dart, a d.fst := by
  classical
  let σ : G.Dart ≃ G.Dart :=
    { toFun := SimpleGraph.Dart.symm
      invFun := SimpleGraph.Dart.symm
      left_inv := fun d => SimpleGraph.Dart.symm_symm d
      right_inv := fun d => SimpleGraph.Dart.symm_symm d }
  have h := Equiv.sum_comp σ (fun d : G.Dart => a d.fst)
  simpa [σ] using h

variable {V : Type*} [Fintype V]

attribute [local instance] Classical.propDecidable in
private lemma normalized_bound (G : SimpleGraph V) (x : V → ℝ) (hx : ∑ v, x v ^ 2 = 1) :
    |∑ d : G.Dart, (x d.fst / Real.sqrt (G.degree d.fst)) *
      (x d.snd / Real.sqrt (G.degree d.snd))| ≤ 1 := by
  classical
  let y (v : V) := x v / Real.sqrt (G.degree v)
  have h : ∑ d : G.Dart, y d.fst ^ 2 ≤ 1 := by
    rw [sum_dart_fst G (fun v => y v ^ 2), ← hx]
    refine sum_le_sum fun v _ => ?_
    by_cases hd : G.degree v = 0
    · simp [hd, sq_nonneg]
    · have hn : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast hd
      dsimp [y]
      rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn]
  calc
    _ ≤ ∑ d : G.Dart, |y d.fst * y d.snd| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d : G.Dart, (y d.fst ^ 2 + y d.snd ^ 2) / 2 := by
      refine sum_le_sum fun d _ => abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (y d.fst + y d.snd)]
      · nlinarith [sq_nonneg (y d.fst - y d.snd)]
    _ ≤ 1 := by
      rw [← Finset.sum_div, sum_add_distrib, sum_dart_snd G (fun v => y v ^ 2)]
      linarith

variable [DecidableEq V]

private lemma spectral_entry {A : Matrix V V ℝ} (h : A.IsHermitian) (i j : V) :
    A i j = ∑ k, h.eigenvalues k * (h.eigenvectorBasis k i * h.eigenvectorBasis k j) := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, star_trivial]
  ring

private lemma unit_vector {A : Matrix V V ℝ} (h : A.IsHermitian) (k : V) :
    ∑ v, (h.eigenvectorBasis k v) ^ 2 = 1 := by
  have hq := real_inner_self_eq_norm_sq (h.eigenvectorBasis k)
  rw [h.eigenvectorBasis.orthonormal.1 k, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at hq
  simpa only [star_trivial, dotProduct, pow_two] using hq

open scoped NNReal ENNReal in
private lemma energy_bound {A : Matrix V V ℝ} (h : A.IsHermitian) :
    ∑ i, |h.eigenvalues i| ≤ (A.rank : ℝ) * (spectralRadius ℝ A).toReal := by
  classical
  have ht : spectralRadius ℝ A ≠ ⊤ := by
    obtain ⟨r, hr⟩ := (Set.finite_range (fun j => ‖h.eigenvalues j‖₊)).bddAbove
    suffices spectralRadius ℝ A ≤ (r : ℝ≥0∞) from ne_of_lt (lt_of_le_of_lt this ENNReal.coe_lt_top)
    rw [spectralRadius, h.spectrum_real_eq_range_eigenvalues]
    refine iSup₂_le ?_
    rintro _ ⟨j, rfl⟩
    exact ENNReal.coe_le_coe.mpr (hr ⟨j, rfl⟩)
  have hb (i : V) : |h.eigenvalues i| ≤ (spectralRadius ℝ A).toReal := by
    have he : (‖h.eigenvalues i‖₊ : ℝ≥0∞) ≤ spectralRadius ℝ A :=
      le_iSup₂ (α := ℝ≥0∞) _ (h.eigenvalues_mem_spectrum_real i)
    simpa using ENNReal.toReal_mono ht he
  let s := univ.filter fun i => h.eigenvalues i ≠ 0
  have hs : A.rank = s.card := by rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc
    _ = ∑ i ∈ s, |h.eigenvalues i| := by
      symm
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      simp [s] at hi
      simp [hi]
    _ ≤ ∑ _i ∈ s, (spectralRadius ℝ A).toReal := sum_le_sum (fun i _ => hb i)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hs]

attribute [local instance] Classical.propDecidable in
private lemma randic_energy (G : SimpleGraph V) (h : (G.adjMatrix ℝ).IsHermitian) :
    2 * randic_index G ≤ ∑ k, |h.eigenvalues k| := by
  classical
  let y (k v : V) := h.eigenvectorBasis k v / Real.sqrt (G.degree v)
  unfold randic_index
  rw [two_mul_edge_sum]
  calc
    _ = ∑ d : G.Dart, ∑ k, h.eigenvalues k * (y k d.fst * y k d.snd) := by
      refine sum_congr rfl fun d _ => ?_
      have h1 : (1 : ℝ) = ∑ k, h.eigenvalues k *
          (h.eigenvectorBasis k d.fst * h.eigenvectorBasis k d.snd) := by
        rw [← spectral_entry h, SimpleGraph.adjMatrix_apply, if_pos d.adj]
      rw [h1, Finset.sum_div, Real.sqrt_mul (by positivity)]
      refine sum_congr rfl fun k _ => ?_
      dsimp [y]
      rw [div_mul_div_comm, mul_div_assoc]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← Finset.mul_sum]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (normalized_bound G _ (unit_vector h k))

end RankRandic

attribute [local instance] Classical.propDecidable in
/-- Conjecture 3 (arXiv:2611.03879): for any connected simple graph G on at least 2 vertices, 2 * R(G) ≤ rank(A) * lambda_1(G). -/
theorem op1012_randic_le_rank_mul_spectral_radius
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 * randic_index G ≤ (Matrix.rank (G.adjMatrix ℝ) : ℝ) * (adjacency_spectral_radius G).toReal := by
  classical
  have h : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix)
  exact (RankRandic.randic_energy G h).trans (RankRandic.energy_bound h)
