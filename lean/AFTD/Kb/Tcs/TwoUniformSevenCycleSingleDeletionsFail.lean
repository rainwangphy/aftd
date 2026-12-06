import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# two_uniform_seven_cycle_single_deletions_fail

Topic: combinatorics   Node: f246fb7c6c80

Provenance: helper lemma. Seven-cycle obstruction to single-list induction toward arXiv:2612.00371, Conjecture 8.2.

For the seven two-element lists around a cycle on seven colors, the transversal number is four and the weight is 7/16; deleting any one list gives transversal number three and weight 1/2. Consequently every single deletion preserves deficit three while increasing the weight.
-/

private def two_uniform_seven_cycle_single_deletions_fail_cycF : Finset (Finset (Fin 7)) :=
  {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0}}

private lemma two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_card
    {V : Type*} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {T : Finset V}
    (h : ∀ B ∈ C, (T ∩ B).Nonempty) : finset_transversal_number C ≤ T.card := by
  classical
  unfold finset_transversal_number
  exact Nat.sInf_le ⟨T, h, rfl⟩

private lemma two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
    {V : Type*} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {k : ℕ}
    (h : ∃ T : Finset V, T.card = k ∧ ∀ B ∈ C, (T ∩ B).Nonempty) :
    finset_transversal_number C ≤ k := by
  obtain ⟨T, hT, hh⟩ := h
  rw [← hT]
  exact two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_card hh

private lemma two_uniform_seven_cycle_single_deletions_fail_le_transversal_number
    {V : Type*} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {k : ℕ}
    (hne : ∃ T : Finset V, ∀ B ∈ C, (T ∩ B).Nonempty)
    (h : ∀ T : Finset V, (∀ B ∈ C, (T ∩ B).Nonempty) → k ≤ T.card) :
    k ≤ finset_transversal_number C := by
  classical
  unfold finset_transversal_number
  obtain ⟨T0, hT0⟩ := hne
  obtain ⟨T, hT, hc⟩ := Nat.sInf_mem (s := {k | ∃ T : Finset V,
      (∀ B ∈ C, (T ∩ B).Nonempty) ∧ T.card = k}) ⟨T0.card, T0, hT0, rfl⟩
  rw [← hc]
  exact h T hT

private lemma two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
    (C : Finset (Finset (Fin 7))) (n3 n4 : ℕ)
    (hcard : ∀ T : Finset (Fin 7),
      ((∀ B ∈ C, (T ∩ B).Nonempty) ∧ (∀ U : Finset (Fin 7), U ⊂ T → ¬ (∀ B ∈ C, (U ∩ B).Nonempty))) →
      T.card = 3 ∨ T.card = 4)
    (h3 : ((Finset.univ.filter (fun T : Finset (Fin 7) =>
      (∀ B ∈ C, (T ∩ B).Nonempty) ∧ (∀ U : Finset (Fin 7), U ⊂ T → ¬ (∀ B ∈ C, (U ∩ B).Nonempty)))).filter
      (fun T => T.card = 3)).card = n3)
    (h4 : ((Finset.univ.filter (fun T : Finset (Fin 7) =>
      (∀ B ∈ C, (T ∩ B).Nonempty) ∧ (∀ U : Finset (Fin 7), U ⊂ T → ¬ (∀ B ∈ C, (U ∩ B).Nonempty)))).filter
      (fun T => T.card = 4)).card = n4) :
    uniform_minimal_transversal_weight 2 C
      = (n3 : ℝ) * (1 / (2:ℝ))^3 + (n4 : ℝ) * (1 / (2:ℝ))^4 := by
  classical
  have hunfold : uniform_minimal_transversal_weight 2 C
      = ∑ T ∈ (Finset.univ.filter (fun T : Finset (Fin 7) =>
          (∀ B ∈ C, (T ∩ B).Nonempty) ∧ (∀ U : Finset (Fin 7), U ⊂ T → ¬ (∀ B ∈ C, (U ∩ B).Nonempty)))),
          (1 / (2:ℝ))^T.card := rfl
  rw [hunfold]
  set p : Finset (Fin 7) → Prop := fun T =>
    (∀ B ∈ C, (T ∩ B).Nonempty) ∧ (∀ U : Finset (Fin 7), U ⊂ T → ¬ (∀ B ∈ C, (U ∩ B).Nonempty)) with hp
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter p)
    (f := fun T : Finset (Fin 7) => (1 / (2:ℝ))^T.card) (p := fun T => T.card = 3)
  rw [← hsplit]
  have hcount3 : ((Finset.univ.filter p).filter (fun T => T.card = 3)).card = n3 := h3
  have hcount4 : ((Finset.univ.filter p).filter (fun T => T.card = 4)).card = n4 := h4
  have heq4 : (Finset.univ.filter p).filter (fun T => ¬ T.card = 3)
      = (Finset.univ.filter p).filter (fun T => T.card = 4) := by
    refine Finset.filter_congr (fun T hT => ?_)
    have := hcard T (Finset.mem_filter.mp hT).2
    omega
  have hsum3 : (∑ T ∈ (Finset.univ.filter p).filter (fun T => T.card = 3), (1 / (2:ℝ))^T.card)
      = (n3 : ℝ) * (1 / (2:ℝ))^3 := by
    rw [show (∑ T ∈ (Finset.univ.filter p).filter (fun T => T.card = 3), (1 / (2:ℝ))^T.card)
        = ∑ _T ∈ (Finset.univ.filter p).filter (fun T => T.card = 3), (1 / (2:ℝ))^3 from
      Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2])]
    rw [Finset.sum_const, nsmul_eq_mul, hcount3]
  have hsum4 : (∑ T ∈ (Finset.univ.filter p).filter (fun T => ¬ T.card = 3), (1 / (2:ℝ))^T.card)
      = (n4 : ℝ) * (1 / (2:ℝ))^4 := by
    rw [heq4]
    rw [show (∑ T ∈ (Finset.univ.filter p).filter (fun T => T.card = 4), (1 / (2:ℝ))^T.card)
        = ∑ _T ∈ (Finset.univ.filter p).filter (fun T => T.card = 4), (1 / (2:ℝ))^4 from
      Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2])]
    rw [Finset.sum_const, nsmul_eq_mul, hcount4]
  rw [hsum3, hsum4]

theorem two_uniform_seven_cycle_single_deletions_fail :
    let F : Finset (Finset (Fin 7)) :=
      {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0}}
    (∀ E ∈ F, E.card = 2) ∧ F.card = 7 ∧
    finset_transversal_number F = 4 ∧
    uniform_minimal_transversal_weight 2 F = (7:ℝ)/16 ∧
    ∀ E ∈ F, finset_transversal_number (F.erase E) = 3 ∧
      uniform_minimal_transversal_weight 2 (F.erase E) = (1:ℝ)/2 := by
  classical
  change (∀ E ∈ two_uniform_seven_cycle_single_deletions_fail_cycF, E.card = 2) ∧
    two_uniform_seven_cycle_single_deletions_fail_cycF.card = 7 ∧
    finset_transversal_number two_uniform_seven_cycle_single_deletions_fail_cycF = 4 ∧
    uniform_minimal_transversal_weight 2 two_uniform_seven_cycle_single_deletions_fail_cycF
      = (7:ℝ)/16 ∧
    ∀ E ∈ two_uniform_seven_cycle_single_deletions_fail_cycF,
      finset_transversal_number (two_uniform_seven_cycle_single_deletions_fail_cycF.erase E) = 3 ∧
      uniform_minimal_transversal_weight 2 (two_uniform_seven_cycle_single_deletions_fail_cycF.erase E)
        = (1:ℝ)/2
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · refine le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
      (k := 4) (by decide))
      (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 4) (by decide) (by decide))
  · rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
      two_uniform_seven_cycle_single_deletions_fail_cycF 0 7 (by decide) (by decide) (by decide)]
    norm_num
  · intro E hE
    simp only [two_uniform_seven_cycle_single_deletions_fail_cycF, Finset.mem_insert,
      Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {0,1}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {1,2}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {2,3}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {3,4}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {4,5}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {5,6}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
    · refine ⟨le_antisymm (two_uniform_seven_cycle_single_deletions_fail_transversal_number_le_of_exists
        (k := 3) (by decide))
        (two_uniform_seven_cycle_single_deletions_fail_le_transversal_number (k := 3) (by decide) (by decide)), ?_⟩
      rw [two_uniform_seven_cycle_single_deletions_fail_cycle_weight_split
        (two_uniform_seven_cycle_single_deletions_fail_cycF.erase {6,0}) 1 6
        (by decide) (by decide) (by decide)]
      norm_num
