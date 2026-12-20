import AFTD.Prelude
import AFTD.Kb.Tcs.CliqueAggregationRun
import AFTD.Kb.Tcs.CliqueAggregationInput
import AFTD.Kb.Tcs.CliqueAggregationOutput
import AFTD.Kb.Tcs.Op75Tm2OutputLinearBound

/-!
# clique_aggregation_run_size

Topic: algorithms   Node: f53e9e61553b

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Encoding and time sanity check using the existing stack growth bound.

For every Boolean input and output machine M there is a natural B such that for any n, simple graph G on Fin n, sequence C of n vertex labelings, precision q, output list L and time T, clique_aggregation_run M G C q L T implies (n+1) times the length of L is at most n+q+2+n²+n³+B T.
-/

theorem clique_aggregation_run_size (M : Turing.TM2ComputableAux Bool Bool) :
    ∃ B : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (C : Fin n → Fin n → Fin n)
      (q : ℕ) (L : List (Finset (Fin n))) (T : ℕ),
      clique_aggregation_run M G C q L T →
      (n+1)*L.length ≤ n+q+2+n*n+n*(n*n)+B*T := by
  obtain ⟨B,hB⟩ := op75_tm2_output_linear_bound M.tm
  refine ⟨B,?_⟩
  intro n G C q L T hr
  have e : (clique_aggregation_input G C q).length = n+q+2+n*n+n*(n*n) := by
    simp [clique_aggregation_input]
    <;> omega
  have d (S : List (Finset (Fin n))) :
      (clique_aggregation_output S).length = (n+1)*S.length := by
    induction S with
    | nil => simp [clique_aggregation_output]
    | cons a l ih =>
      unfold clique_aggregation_output at *
      rw [List.flatMap_cons, List.length_append, ih]
      simp
      <;> ring
  unfold clique_aggregation_run at hr
  have h := hB _ _ _ hr
  rwa [List.length_map,List.length_map,d,e] at h
