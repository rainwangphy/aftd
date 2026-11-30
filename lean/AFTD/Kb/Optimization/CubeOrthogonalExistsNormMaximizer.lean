import AFTD.Prelude

/-!
# cube_orthogonal_exists_norm_maximizer

Topic: convex_analysis   Node: ec9ff146af06

Provenance: helper lemma. arXiv:2611.31149 Lemma 2

Let $d$ and $r$ be natural numbers, and let $a : \mathrm{Fin}\,r \to \mathbb{R}^d$. Then there exists a vector $z \in [-1, 1]^d$ orthogonal to each $a_s$ that maximizes the Euclidean norm over all such vectors in [-1, 1]^d.
-/

open scoped RealInnerProductSpace in
/-- Norm-maximizer on the compact set of cube vectors orthogonal to a given family. -/
theorem cube_orthogonal_exists_norm_maximizer
    {d r : ℕ} (a : Fin r → EuclideanSpace ℝ (Fin d)) :
    ∃ z : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ s : Fin r, ⟪a s, z⟫ = 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, w i ∈ Set.Icc (-1 : ℝ) 1) →
        (∀ s : Fin r, ⟪a s, w⟫ = 0) →
        ‖w‖ ≤ ‖z‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let P : Set E :=
    {z | (∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ s : Fin r, ⟪a s, z⟫ = 0)}
  have hKf_compact : IsCompact {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := by
    simpa using (isCompact_pi_infinite (fun i : Fin d => (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))))
  have himage : WithLp.toLp 2 '' {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} =
      {z : E | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro i
      simpa using hx i
    · intro hz
      exact ⟨z.ofLp, hz, WithLp.toLp_ofLp 2 z⟩
  have hK_compact : IsCompact {z : E | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [← himage]
    exact hKf_compact.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  have hcube_closed : IsClosed {z : E | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [show {z : E | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ i : Fin d, {z : E | z i ∈ Set.Icc (-1 : ℝ) 1} by ext z; simp]
    exact isClosed_iInter (fun i => isClosed_Icc.preimage
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i))
  have horth_closed : IsClosed {z : E | ∀ s : Fin r, ⟪a s, z⟫ = 0} := by
    rw [show {z : E | ∀ s : Fin r, ⟪a s, z⟫ = 0} =
        ⋂ s : Fin r, {z : E | ⟪a s, z⟫ = 0} by ext z; simp]
    exact isClosed_iInter (fun s =>
      isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hPclosed : IsClosed P := by
    rw [show P = {z : E | ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1} ∩
        {z : E | ∀ s : Fin r, ⟪a s, z⟫ = 0} by
      ext z; simp [P]]
    exact hcube_closed.inter horth_closed
  have hPcompact : IsCompact P := by
    exact hK_compact.of_isClosed_subset hPclosed (fun z hz => hz.1)
  have hPne : P.Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · intro i
      simp [Set.mem_Icc]
    · intro s
      simp
  have hcont : ContinuousOn (fun z : E => ‖z‖) P := continuous_norm.continuousOn
  obtain ⟨z, hzP, hzmax⟩ := hPcompact.exists_isMaxOn hPne hcont
  refine ⟨z, hzP.1, hzP.2, ?_⟩
  intro w hw1 hw2
  exact (isMaxOn_iff.mp hzmax) w ⟨hw1, hw2⟩
