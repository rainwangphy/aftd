import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# op_3631_k4_deficit_two_weight

Topic: graphs   Node: 4a75caa790cb

Provenance: formalization of a published result. Source: scout/2612-00371-beyond-the-first-two-choice-number-thresholds-of-complete-b.md:753

The four-triple family on Fin 6 formed by the incident-edge lists of K4 has all lists of size 3, cardinality 4, transversal number 2 (deficit 2), and minimal-transversal weight 13/27.
-/

private def op_3631_k4_deficit_two_weight_fam : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}

private def op_3631_k4_deficit_two_weight_hits (F : Finset (Finset (Fin 6))) (T : Finset (Fin 6)) : Prop :=
  ∀ E ∈ F, (T ∩ E).Nonempty

private instance (F : Finset (Finset (Fin 6))) (T : Finset (Fin 6)) :
    Decidable (op_3631_k4_deficit_two_weight_hits F T) :=
  inferInstanceAs (Decidable (∀ E ∈ F, (T ∩ E).Nonempty))

private def op_3631_k4_deficit_two_weight_minima (F : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter (fun T => op_3631_k4_deficit_two_weight_hits F T ∧ ∀ U ⊂ T, ¬ op_3631_k4_deficit_two_weight_hits F U)

private theorem op_3631_k4_deficit_two_weight_weight_eq (F : Finset (Finset (Fin 6))) :
    uniform_minimal_transversal_weight 3 F = ∑ T ∈ op_3631_k4_deficit_two_weight_minima F, (1 / (3 : ℝ)) ^ T.card := by
  unfold uniform_minimal_transversal_weight
  congr 1

private theorem op_3631_k4_deficit_two_weight_minima_eq :
    op_3631_k4_deficit_two_weight_minima op_3631_k4_deficit_two_weight_fam =
      {{0, 5}, {1, 4}, {2, 3}, {0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}} := by
  decide

private theorem op_3631_k4_deficit_two_weight_lower :
    ∀ T : Finset (Fin 6), op_3631_k4_deficit_two_weight_hits op_3631_k4_deficit_two_weight_fam T → 2 ≤ T.card := by
  decide

private theorem op_3631_k4_deficit_two_weight_tau :
    finset_transversal_number op_3631_k4_deficit_two_weight_fam = 2 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), (∀ S ∈ op_3631_k4_deficit_two_weight_fam, (T ∩ S).Nonempty) ∧ T.card = k}
  change sInf S = 2
  have hmem : 2 ∈ S := ⟨{0, 5}, by decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨2, hmem⟩
  obtain ⟨T, hits, hcard⟩ := hh
  rw [←hcard]
  exact op_3631_k4_deficit_two_weight_lower T hits

private theorem op_3631_k4_deficit_two_weight_weight :
    uniform_minimal_transversal_weight 3 op_3631_k4_deficit_two_weight_fam = (13 : ℝ) / 27 := by
  rw [op_3631_k4_deficit_two_weight_weight_eq, op_3631_k4_deficit_two_weight_minima_eq]
  have h0 : ({0, 5} : Finset (Fin 6)) ∉ ({{1, 4}, {2, 3}, {0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by decide
  have h1 : ({1, 4} : Finset (Fin 6)) ∉ ({{2, 3}, {0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by decide
  have h2 : ({2, 3} : Finset (Fin 6)) ∉ ({{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by decide
  have h3 : ({0, 1, 2} : Finset (Fin 6)) ∉ ({{0, 3, 4}, {1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by decide
  have h4 : ({0, 3, 4} : Finset (Fin 6)) ∉ ({{1, 3, 5}, {2, 4, 5}} : Finset (Finset (Fin 6))) := by decide
  have h5 : ({1, 3, 5} : Finset (Fin 6)) ∉ ({{2, 4, 5}} : Finset (Finset (Fin 6))) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_insert h5,
      Finset.sum_singleton]
  have c0 : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
  have c1 : ({1, 4} : Finset (Fin 6)).card = 2 := by decide
  have c2 : ({2, 3} : Finset (Fin 6)).card = 2 := by decide
  have c3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  have c4 : ({0, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  have c5 : ({1, 3, 5} : Finset (Fin 6)).card = 3 := by decide
  have c6 : ({2, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  rw [c0, c1, c2, c3, c4, c5, c6]
  norm_num

/-- The K4 block of 4 triples has transversal number 2 and minimal-transversal weight 13/27. -/
theorem op_3631_k4_deficit_two_weight :
    let F : Finset (Finset (Fin 6)) :=
      {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}
    (∀ E ∈ F, E.card = 3) ∧ F.card = 4 ∧
    finset_transversal_number F = 2 ∧
    uniform_minimal_transversal_weight 3 F = (13 : ℝ) / 27 := by
  refine ⟨by decide, by decide, op_3631_k4_deficit_two_weight_tau, op_3631_k4_deficit_two_weight_weight⟩
