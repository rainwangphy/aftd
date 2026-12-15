import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# perfect_cradle_minimum_mass_units_one

Topic: classical_mechanics   Node: 2af7583e716e

Provenance: formalization of a published result. Source: knowledgebase

For n = 1, the minimum total integer mass among all reflection-symmetric free chains of 2 positive integer masses and 1 positive real spring constant with an odd integer frequency gap is exactly 2.
-/

/-- The n = 1 case of the minimum integer mass problem: the minimum total mass is 2. -/
theorem perfect_cradle_minimum_mass_units_one :
    (∀ (D : ℕ) (m : Fin 2 → ℕ) (k : Fin 1 → ℝ),
      is_odd_gap_symmetric_spring_chain 1 D (fun i => (m i : ℝ)) k →
      2 ≤ ∑ i, m i) ∧
    ∃ (D : ℕ) (m : Fin 2 → ℕ) (k : Fin 1 → ℝ),
      is_odd_gap_symmetric_spring_chain 1 D (fun i => (m i : ℝ)) k ∧
      (∑ i, m i) = 2 := by
  constructor
  · intro D m k h
    obtain ⟨hm, -, -, -, -⟩ := h
    have h0 : 1 ≤ m 0 := by
      have h := hm 0
      dsimp at h
      have h' : 0 < m 0 := by exact_mod_cast h
      omega
    have h1 : 1 ≤ m 1 := by
      have h := hm 1
      dsimp at h
      have h' : 0 < m 1 := by exact_mod_cast h
      omega
    rw [Fin.sum_univ_two]
    omega
  · use 1, (fun _ => 1), (fun _ => 1/2)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i; norm_num
    · intro i; norm_num
    · intro i; rfl
    · intro i; rfl
    · use fun i => (i.val : ℝ)
      refine ⟨by norm_num, ?_, ?_⟩
      · intro j
        rw [Matrix.det_fin_two]
        fin_cases j
        · dsimp [spring_chain_stiffness, Matrix.diagonal]
          simp only [Fin.sum_univ_one]
          dsimp
          ring
        · dsimp [spring_chain_stiffness, Matrix.diagonal]
          simp only [Fin.sum_univ_one]
          dsimp
          ring
      · intro j
        use 1
        refine ⟨odd_one, le_rfl, ?_⟩
        fin_cases j
        dsimp
        ring
    · rw [Fin.sum_univ_two]
