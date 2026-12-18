import AFTD.Prelude
import AFTD.Kb.Tcs.ConstantsAndSingletons
import AFTD.Kb.Tcs.HasTraceNoClashTeaching

/-!
# constants_and_singletons_has_trace_no_clash_teaching

Topic: learning   Node: 41934b6e4899

Provenance: formalization of a published result. Source: OP-3956

For every natural number n, the binary class on n points consisting of both constants and the n singleton indicators has projected no-clash teaching dimension at most 1.
-/

theorem constants_and_singletons_has_trace_no_clash_teaching_restrict
    {X : Type*} [DecidableEq X] (U : Finset X) :
    U.restrict '' (constants_and_singletons X) = constants_and_singletons ↥U := by
  ext g
  simp only [constants_and_singletons, Set.mem_image, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, (rfl | rfl) | ⟨i, rfl⟩, rfl⟩
    · left; left; rfl
    · left; right; rfl
    · by_cases hi : i ∈ U
      · right
        use ⟨i, hi⟩
        ext ⟨x, hx⟩
        dsimp [Finset.restrict]
        simp [Subtype.ext_iff]
      · left; left
        ext ⟨x, hx⟩
        dsimp [Finset.restrict]
        have : x ≠ i := by rintro rfl; exact hi hx
        simp [this]
  · rintro ((rfl | rfl) | ⟨⟨u, hu⟩, rfl⟩)
    · refine ⟨fun _ => false, Or.inl (Or.inl rfl), rfl⟩
    · refine ⟨fun _ => true, Or.inl (Or.inr rfl), rfl⟩
    · refine ⟨fun x => decide (x = u), Or.inr ⟨u, rfl⟩, ?_⟩
      ext ⟨x, hx⟩
      dsimp [Finset.restrict]
      simp [Subtype.ext_iff]

def constants_and_singletons_has_trace_no_clash_teaching_T_fun
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) (g : Y → Bool) : Finset Y :=
  let S := Finset.univ.filter (fun x => g x)
  if S = {a} then {b}
  else if S.card = 1 then S
  else {a}

theorem constants_and_singletons_has_trace_no_clash_teaching_T_fun_card
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) (g : Y → Bool) :
    (constants_and_singletons_has_trace_no_clash_teaching_T_fun a b g).card ≤ 1 := by
  dsimp [constants_and_singletons_has_trace_no_clash_teaching_T_fun]
  split_ifs with h1 h2
  · simp
  · rw [h2]
  · simp

theorem constants_and_singletons_has_trace_no_clash_teaching_T_fun_false
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) :
    constants_and_singletons_has_trace_no_clash_teaching_T_fun a b (fun _ => false) = {a} := by
  dsimp [constants_and_singletons_has_trace_no_clash_teaching_T_fun]
  have hS : Finset.univ.filter (fun _ : Y => false) = ∅ := by ext; simp
  rw [hS]
  split_ifs <;> try { exfalso; simp_all }
  rfl

theorem constants_and_singletons_has_trace_no_clash_teaching_T_fun_true
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) (hY : 2 ≤ Fintype.card Y) :
    constants_and_singletons_has_trace_no_clash_teaching_T_fun a b (fun _ => true) = {a} := by
  dsimp [constants_and_singletons_has_trace_no_clash_teaching_T_fun]
  have hS : Finset.univ.filter (fun _ : Y => true) = Finset.univ := by ext; simp
  rw [hS]
  split_ifs with h1 h2
  · exfalso
    have hc := congr_arg Finset.card h1
    simp only [Finset.card_univ, Finset.card_singleton] at hc
    omega
  · exfalso
    simp only [Finset.card_univ] at h2
    omega
  · rfl

theorem constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_a
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) :
    constants_and_singletons_has_trace_no_clash_teaching_T_fun a b (fun x => decide (x = a)) = {b} := by
  dsimp [constants_and_singletons_has_trace_no_clash_teaching_T_fun]
  have hS : Finset.univ.filter (fun x => decide (x = a)) = {a} := by ext; simp
  rw [hS]
  split_ifs with h1 h2 <;> try { exfalso; exact h1 rfl }
  rfl

theorem constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_ne
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) {u : Y} (hu : u ≠ a) :
    constants_and_singletons_has_trace_no_clash_teaching_T_fun a b (fun x => decide (x = u)) = {u} := by
  dsimp [constants_and_singletons_has_trace_no_clash_teaching_T_fun]
  have hS : Finset.univ.filter (fun x => decide (x = u)) = {u} := by ext; simp
  rw [hS]
  split_ifs with h1 h2
  · exfalso
    have : u ∈ ({a} : Finset Y) := by rw [← h1]; simp
    simp at this
    exact hu this
  · rfl
  · exfalso
    exact h2 (Finset.card_singleton u)

theorem constants_and_singletons_has_trace_no_clash_teaching_T_fun_sep
    {Y : Type*} [Fintype Y] [DecidableEq Y] (a b : Y) (hab : a ≠ b) (hY : 2 ≤ Fintype.card Y)
    (g : Y → Bool) (hg : g ∈ constants_and_singletons Y)
    (h : Y → Bool) (hh : h ∈ constants_and_singletons Y)
    (hne : g ≠ h) :
    ∃ x, (x ∈ constants_and_singletons_has_trace_no_clash_teaching_T_fun a b g ∨
          x ∈ constants_and_singletons_has_trace_no_clash_teaching_T_fun a b h) ∧ g x ≠ h x := by
  simp only [constants_and_singletons, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hg hh
  rcases hg with (rfl | rfl) | ⟨u, rfl⟩
  · -- g = fun _ => false
    rcases hh with (rfl | rfl) | ⟨v, rfl⟩
    · contradiction
    · refine ⟨a, Or.inl ?_, ?_⟩
      · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_false]; simp
      · simp
    · by_cases hva : v = a
      · subst v
        refine ⟨a, Or.inl ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_false]; simp
        · simp
      · refine ⟨v, Or.inr ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_ne a b hva]; simp
        · simp
  · -- g = fun _ => true
    rcases hh with (rfl | rfl) | ⟨v, rfl⟩
    · refine ⟨a, Or.inl ?_, ?_⟩
      · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_true a b hY]; simp
      · simp
    · contradiction
    · by_cases hva : v = a
      · subst v
        refine ⟨b, Or.inr ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_a]; simp
        · simp [hab.symm]
      · refine ⟨a, Or.inl ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_true a b hY]; simp
        · simp [Ne.symm hva]
  · -- g = singleton u
    rcases hh with (rfl | rfl) | ⟨v, rfl⟩
    · by_cases hua : u = a
      · subst u
        refine ⟨a, Or.inr ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_false]; simp
        · simp
      · refine ⟨u, Or.inl ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_ne a b hua]; simp
        · simp
    · by_cases hua : u = a
      · subst u
        refine ⟨b, Or.inl ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_a]; simp
        · simp [hab.symm]
      · refine ⟨a, Or.inr ?_, ?_⟩
        · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_true a b hY]; simp
        · simp [Ne.symm hua]
    · -- both are singletons
      by_cases huv : u = v
      · subst v; contradiction
      · by_cases hua : u = a
        · subst u
          have hva : v ≠ a := Ne.symm huv
          by_cases hvb : v = b
          · subst v
            refine ⟨b, Or.inl ?_, ?_⟩
            · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_a]; simp
            · simp [hab.symm]
          · refine ⟨v, Or.inr ?_, ?_⟩
            · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_ne a b hva]; simp
            · simpa using hva
        · refine ⟨u, Or.inl ?_, ?_⟩
          · rw [constants_and_singletons_has_trace_no_clash_teaching_T_fun_singleton_ne a b hua]; simp
          · simp [huv]

theorem constants_and_singletons_has_trace_no_clash_teaching_subsingleton
    {Y : Type*} [DecidableEq Y] [Subsingleton Y] :
    ∃ T : (Y → Bool) → Finset Y,
      (∀ g ∈ constants_and_singletons Y, (T g).card ≤ 1) ∧
      ∀ g ∈ constants_and_singletons Y, ∀ h ∈ constants_and_singletons Y,
        g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x := by
  cases isEmpty_or_nonempty Y
  · refine ⟨fun _ => ∅, fun _ _ => by simp, fun g _ h _ hne => ?_⟩
    exfalso
    exact hne (funext (fun x => isEmptyElim x))
  · obtain ⟨y0⟩ := ‹Nonempty Y›
    refine ⟨fun _ => {y0}, fun _ _ => by simp, fun g _ h _ hne => ?_⟩
    refine ⟨y0, Or.inl (by simp), ?_⟩
    intro heq
    apply hne
    ext y
    have : y = y0 := Subsingleton.elim y y0
    rw [this, heq]

/-- The constants-and-singletons class on n points has projected no-clash teaching dimension at most 1. -/
theorem constants_and_singletons_has_trace_no_clash_teaching (n : ℕ) :
    has_trace_no_clash_teaching (constants_and_singletons (Fin n)) 1 := by
  intro U
  rw [constants_and_singletons_has_trace_no_clash_teaching_restrict]
  by_cases hY : 2 ≤ Fintype.card ↥U
  · have h1 : 1 < Fintype.card ↥U := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h1
    refine ⟨constants_and_singletons_has_trace_no_clash_teaching_T_fun a b,
      fun g _ => constants_and_singletons_has_trace_no_clash_teaching_T_fun_card a b g, ?_⟩
    intro g hg h hh hne
    exact constants_and_singletons_has_trace_no_clash_teaching_T_fun_sep a b hab hY g hg h hh hne
  · have : Subsingleton ↥U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact constants_and_singletons_has_trace_no_clash_teaching_subsingleton
