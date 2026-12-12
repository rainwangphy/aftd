import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution
import AFTD.Kb.GameTheoryEconomics.GmmIsCaseB

/-!
# not_gmm_case_B_value_le

Topic: social_choice   Node: fca27bd79d50

Provenance: original. Related work: refutes `gmm_case_B_value_le`

The statement `gmm_case_B_value_le` is false: The statement is false. GMMExecution contains no field forcing a matched agent's `level_agent` to be finite or ≥ 1: the only level facts are `level_i_star : level_agent i_star = 0` and `level_mono : level_agent i < level_agent j → step_agent i < step_agent j`. A matched j ≠ i_star can therefore have `level_agent j = 0`. Then `level_match_ge` is vacuous (it needs `level_agent j = ↑ℓ` with `1 ≤ ℓ`) and `threshold_inv` is vacuous (it needs `↑ℓ < level_agent j = 0`), so nothing bounds `v j a` from below. Concretely take Agent = Item = ULift Bool, `level_agent ≡ 0`, `step_agent i_star = 1`, `step_agent j = 0`, `i_star = a_star = ⟨false⟩`, `j = ⟨true⟩`, and `v(⟨false⟩,⟨false⟩)=100`, `v(⟨false⟩,⟨true⟩)=0`, `v(⟨true⟩,⟨false⟩)=-200`, `v(⟨true⟩,⟨true⟩)=-100`, `r=1`, `B=100`, `tau ≡ 100`. All structure fields hold; with i = i_star, a = ⟨true⟩ and j = ⟨true⟩ we have `gmm_is_case_B E i a` (since `step_item a = step_agent j = 0 < step_agent i_star = 1`) and j ≠ i_star, but `v i a = 0 ≰ r * v j a = -100`. The recorded proof plan silently assumes `level_agent j ≥ 1` for j ≠ i_star, which is not derivable. This is the same gap that made the sibling `gmm_case_C_value_lt` false.
-/

theorem not_gmm_case_B_value_le : ¬ (∀ {Agent Item : Type*} (E : GMMExecution Agent Item) (i j : Agent) (a : Item)
    (h_match : E.match_agent a = Option.some j) (hB : gmm_is_case_B E i a), (j = E.i_star → E.v i a ≤ E.v j a) ∧
    (j ≠ E.i_star → E.v i a ≤ E.r * E.v j a)) := by
  intro h
  let V : ULift Bool → ULift Bool → ℝ :=
    fun i a => match i, a with
      | .up false, .up false => 100
      | .up false, .up true => 0
      | .up true, .up false => -200
      | .up true, .up true => -100
  let MI : ULift Bool → Option (ULift Bool) :=
    fun i => match i with | .up b => some (.up b)
  let MA : ULift Bool → Option (ULift Bool) :=
    fun a => match a with | .up b => some (.up b)
  let SA : ULift Bool → WithTop ℕ :=
    fun i => match i with | .up false => 1 | .up true => 0
  let LA : ULift Bool → WithTop ℕ := fun _ => 0
  let E : GMMExecution (ULift Bool) (ULift Bool) :=
  { v := V
    k := 2
    hk := by norm_num
    r := 1
    hr := by norm_num
    B := 100
    top_le_B := by
      intro i a; rcases i with ⟨bi⟩; rcases a with ⟨ba⟩; rcases bi with _|_ <;> rcases ba with _|_ <;>
        simp [V] <;> norm_num
    tau := fun _ => 100
    tau_step := by intro l hl; ring
    tau_one := by norm_num
    i_star := .up false
    a_star := .up false
    v_i_star := by simp [V]
    match_item := MI
    match_agent := MA
    match_symm := by
      intro i a; rcases i with ⟨bi⟩; rcases a with ⟨ba⟩; rcases bi with _|_ <;> rcases ba with _|_ <;>
        simp [MI, MA]
    match_i_star := by simp [MI]
    step_agent := SA
    level_agent := LA
    level_i_star := rfl
    level_mono := by intro i j hh; simp [LA] at hh
    level_match_ge := by
      intro j a l hm hl h1 hk
      have hz : (↑l : WithTop ℕ) = 0 := hl.symm
      have hl0 : l = 0 := by simpa using hz
      omega
    available_le := by
      intro i b a hm hs
      rcases i with ⟨bi⟩; rcases b with ⟨bb⟩; rcases a with ⟨ba⟩
      rcases bi with _|_ <;> rcases bb with _|_ <;> rcases ba with _|_ <;>
        simp [MI, SA, MA, V] at * <;> norm_num
    threshold_inv := by intro l i a h1 h2 hi ha; simp [LA] at hi }
  have hmatch : E.match_agent (.up true) = some (.up true) := by simp [E, MA]
  have hB : gmm_is_case_B E (.up false) (.up true) := by
    simp only [gmm_is_case_B, E, SA, MA]
    refine ⟨by simp, by simp⟩
  have key := h (E := E) (i := ULift.up false) (j := ULift.up true) (a := ULift.up true) hmatch hB
  have h2 : E.v (ULift.up false) (ULift.up true) ≤ E.r * E.v (ULift.up true) (ULift.up true) :=
    key.2 (by simp [E])
  simp only [E, V] at h2
  norm_num at h2
