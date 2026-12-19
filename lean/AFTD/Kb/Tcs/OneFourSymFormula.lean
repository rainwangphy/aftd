import AFTD.Prelude
import AFTD.Kb.Tcs.OneFourSymVar
import AFTD.Kb.Tcs.WeightedSatClause

/-!
# one_four_sym_formula

Topic: approximation   Node: d8ce5e493198

Provenance: helper lemma. step towards max_one_four_sat_basic_sdp_ratio_lt_seven_eighths

The symmetric MAX {1,4}-SAT blow-up formula on 3N variables with three families X, Y, W of N variables each, and five clause types: (i) ¬X_i for each i (total weight 284/1000); (ii) ¬W_i for each i (total weight 39/1000); (iii) X_a ∨ X_b ∨ X_c ∨ ¬Y over all ordered triples of pairwise distinct X-indices and all Y-indices (total weight 4985/10000); (iv) Y_a ∨ Y_b ∨ Y_c ∨ Y_d over all ordered 4-tuples of pairwise distinct Y-indices (total weight 1918/10000); (v) Y ∨ W_a ∨ W_b ∨ W_c over all Y-indices and ordered triples of pairwise distinct W-indices (total weight 631/10000). Each clause carries its family's total weight divided by the family's number of clauses.
-/

/-- The three-family symmetric blow-up formula: five clause types, weights w1=284/1000, w2=39/1000, w3=4985/10000, w4=1918/10000, w5=631/10000, spread evenly over each type's clauses. -/
noncomputable def one_four_sym_formula (N : ℕ) : List (WeightedSatClause (3 * N)) := let w1 : ℝ := (284 / 1000 : ℝ) / (N : ℝ)
  let w2 : ℝ := (39 / 1000 : ℝ) / (N : ℝ)
  let w3 : ℝ := (4985 / 10000 : ℝ) / ((N * (N - 1) * (N - 2) * N : ℕ) : ℝ)
  let w4 : ℝ := (1918 / 10000 : ℝ) / ((N * (N - 1) * (N - 2) * (N - 3) : ℕ) : ℝ)
  let w5 : ℝ := (631 / 10000 : ℝ) / ((N * (N - 1) * (N - 2) * N : ℕ) : ℝ)
  let negX : List (WeightedSatClause (3 * N)) :=
    (List.finRange N).map fun i =>
      { lits := [(one_four_sym_var N 0 i, false)]
        weight := w1
        weight_nonneg := div_nonneg (by norm_num) (Nat.cast_nonneg _)
        lits_nonempty := by simp
        nodup_vars := by simp }
  let negW : List (WeightedSatClause (3 * N)) :=
    (List.finRange N).map fun i =>
      { lits := [(one_four_sym_var N 2 i, false)]
        weight := w2
        weight_nonneg := div_nonneg (by norm_num) (Nat.cast_nonneg _)
        lits_nonempty := by simp
        nodup_vars := by simp }
  let xxxY : List (WeightedSatClause (3 * N)) :=
    (List.finRange N).flatMap fun a =>
      (List.finRange N).flatMap fun b =>
        (List.finRange N).flatMap fun c =>
          (List.finRange N).filterMap fun y =>
            if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then
              some { lits := [(one_four_sym_var N 0 a, true), (one_four_sym_var N 0 b, true),
                              (one_four_sym_var N 0 c, true), (one_four_sym_var N 1 y, false)]
                     weight := w3
                     weight_nonneg := div_nonneg (by norm_num) (Nat.cast_nonneg _)
                     lits_nonempty := by simp
                     nodup_vars := by
                       simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
                         List.not_mem_nil, or_false, not_or]
                       refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false, List.nodup_nil⟩ <;>
                         simp [one_four_sym_var] <;> omega }
            else none
  let yyyy : List (WeightedSatClause (3 * N)) :=
    (List.finRange N).flatMap fun a =>
      (List.finRange N).flatMap fun b =>
        (List.finRange N).flatMap fun c =>
          (List.finRange N).filterMap fun d =>
            if h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              some { lits := [(one_four_sym_var N 1 a, true), (one_four_sym_var N 1 b, true),
                              (one_four_sym_var N 1 c, true), (one_four_sym_var N 1 d, true)]
                     weight := w4
                     weight_nonneg := div_nonneg (by norm_num) (Nat.cast_nonneg _)
                     lits_nonempty := by simp
                     nodup_vars := by
                       simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
                         List.not_mem_nil, or_false, not_or]
                       refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false, List.nodup_nil⟩ <;>
                         simp [one_four_sym_var] <;> omega }
            else none
  let ywww : List (WeightedSatClause (3 * N)) :=
    (List.finRange N).flatMap fun y =>
      (List.finRange N).flatMap fun a =>
        (List.finRange N).flatMap fun b =>
          (List.finRange N).filterMap fun c =>
            if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then
              some { lits := [(one_four_sym_var N 1 y, true), (one_four_sym_var N 2 a, true),
                              (one_four_sym_var N 2 b, true), (one_four_sym_var N 2 c, true)]
                     weight := w5
                     weight_nonneg := div_nonneg (by norm_num) (Nat.cast_nonneg _)
                     lits_nonempty := by simp
                     nodup_vars := by
                       simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
                         List.not_mem_nil, or_false, not_or]
                       refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false, List.nodup_nil⟩ <;>
                         simp [one_four_sym_var] <;> omega }
            else none
  negX ++ negW ++ xxxY ++ yyyy ++ ywww
