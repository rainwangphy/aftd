import AFTD.Prelude

/-!
# weighted_priority_step

Topic: fair_division   Node: 660bbb5aceed

Provenance: helper lemma. step towards weighted_priority_guarantee

The single-step transition of the weighted-priority algorithm: given the current active set S and accumulated utilities u (packaged as st = (S, u)) and the arriving good's valuation column v_col, it returns (j, S', u') where j is the recipient (max of the qualifying large-good set G = {i ∈ S | a ≤ v_col i} if nonempty, else the minimum-index maximizer of w i * v_col i over S if S nonempty, else the fallback ⟨0, hp⟩), u' updates u at j by v_col j, and S' erases j from S iff j ∈ S and a ≤ u' j.
-/

/-- The state transition of the weighted-priority algorithm, extracted from the inline step in weighted_priority_allocation. -/
noncomputable def weighted_priority_step {p : ℕ} (hp : 0 < p) (a : ℝ) (w : Fin p → ℝ)
    (v_col : Fin p → ℝ) (st : Finset (Fin p) × (Fin p → ℝ)) :
    Fin p × Finset (Fin p) × (Fin p → ℝ) :=
  let S := st.1;
  have u := st.2;
  have j :=
    have G := {i ∈ S | a ≤ v_col i};
    if hG : G.Nonempty then G.max' hG
    else
      if hS : S.Nonempty then
        let maxVal := Finset.image (fun i => w i * v_col i) S;
        have hmax : maxVal.Nonempty := hS.image (fun i => w i * v_col i);
        let M := {i ∈ S | w i * v_col i = maxVal.max' hmax};
        have hM : M.Nonempty := by
          obtain ⟨k, hkS, hkmax⟩ := Finset.mem_image.mp (Finset.max'_mem maxVal hmax)
          exact ⟨k, Finset.mem_filter.mpr ⟨hkS, hkmax⟩⟩
        M.min' hM
      else ⟨0, hp⟩;
  have u' := Function.update u j (u j + v_col j);
  have S' := if j ∈ S ∧ a ≤ u' j then S.erase j else S;
  (j, S', u')
