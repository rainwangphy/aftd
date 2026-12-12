import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedBurningScheduleCode

/-!
# weighted_burning_schedule_code_injective

Topic: approximation   Node: fe6e55bb6c93

Provenance: helper lemma. Sanity lemma for the encoding used in the statement of OP-2881.

For every n, the schedule code weighted_burning_schedule_code n is injective on lists of vertices in Fin n: a machine's output word determines the schedule.
-/

theorem weighted_burning_schedule_code_injective (n : ℕ) :
    Function.Injective (weighted_burning_schedule_code n) := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons b t =>
      simp [weighted_burning_schedule_code] at h
  | cons a s ih =>
    intro t h
    cases t with
    | nil => simp [weighted_burning_schedule_code] at h
    | cons b t =>
      simp only [weighted_burning_schedule_code, List.flatMap_cons, List.append_assoc] at h
      have key : ∀ (p q : ℕ) (X Y : List Bool),
          List.replicate p true ++ ([false] ++ X) = List.replicate q true ++ ([false] ++ Y) → p = q ∧ X = Y := by
        intro p
        induction p with
        | zero =>
          intro q X Y h
          cases q with
          | zero => simpa using h
          | succ q => simp [List.replicate_succ] at h
        | succ p ihp =>
          intro q X Y h
          cases q with
          | zero => simp [List.replicate_succ] at h
          | succ q =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            obtain ⟨h1, h2⟩ := ihp q X Y h
            exact ⟨by omega, h2⟩
      obtain ⟨h1, h2⟩ := key _ _ _ _ h
      have := ih h2
      rw [Fin.ext h1, this]
