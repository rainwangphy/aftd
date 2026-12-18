import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringCoversAllPairs
import AFTD.Kb.Tcs.ColoringProfileOutput

/-!
# coloring_channel_unique_reconstruction_iff

Topic: information   Node: 6371c8cc9777

Provenance: formalization of a published result. Source: arXiv:2612.27023 Theorem III.3

For any natural number q and any list calI of finite subsets of Fin q, the following two conditions are equivalent: (1) both the limit superior as n → ∞ along Filter.atTop of (1 / (n : ℝ)) * Real.logb 2 ((Finset.image (fun (x : Fin n → Fin q) => coloring_profile_output calI (List.ofFn x)) Finset.univ).card : ℝ) equals Real.logb 2 (q : ℝ), and for every natural number n ≥ 1, (1 / (n : ℝ)) * Real.logb 2 ((Finset.image (fun (x : Fin n → Fin q) => coloring_profile_output calI (List.ofFn x)) Finset.univ).card : ℝ) = Real.logb 2 (q : ℝ); (2) calI covers all pairs of distinct symbols of Fin q (coloring_covers_all_pairs calI).
-/

lemma coloring_unique_list_map_eq_apply {α β : Type*} {f g : α → β} {l : List α}
    (h : l.map f = l.map g) {x : α} (hx : x ∈ l) : f x = g x := by
  induction' l with y ys ih
  · contradiction
  · simp only [List.map_cons] at h
    cases hx
    · exact (List.cons.inj h).1
    · exact ih (List.cons.inj h).2 (by assumption)

lemma coloring_unique_filter_cons_tail {α : Type*} [DecidableEq α] (a : α) (xs ys : List α) (calI : List (Finset α))
    (h : calI.map (fun I => (a :: xs).filter (· ∈ I)) = calI.map (fun I => (a :: ys).filter (· ∈ I))) :
    calI.map (fun I => xs.filter (· ∈ I)) = calI.map (fun I => ys.filter (· ∈ I)) := by
  induction' calI with I Is ih
  · rfl
  · simp only [List.map_cons] at h ⊢
    have h1 := (List.cons.inj h).1
    have h2 := (List.cons.inj h).2
    rw [ih h2]
    congr 1
    by_cases ha : a ∈ I
    · simp [ha] at h1
      exact h1
    · simp [ha] at h1
      exact h1

lemma coloring_unique_profile_output_injective_list {α : Type*} [DecidableEq α]
    (calI : List (Finset α)) (hcov : coloring_covers_all_pairs calI) :
    ∀ (w1 w2 : List α), w1.length = w2.length →
      coloring_profile_output calI w1 = coloring_profile_output calI w2 → w1 = w2 := by
  intro w1
  induction' w1 with a xs ih
  · intro w2 hlen _
    cases w2
    · rfl
    · contradiction
  · intro w2 hlen hprof
    cases' w2 with b ys
    · contradiction
    simp only [List.length_cons, add_left_inj] at hlen
    unfold coloring_profile_output at hprof
    have hab : a = b := by
      by_contra hne
      obtain ⟨I, hI, ha, hb⟩ := hcov a b hne
      have h_eq := coloring_unique_list_map_eq_apply hprof hI
      simp [ha, hb] at h_eq
      exact hne h_eq.1
    subst hab
    have h_tail_prof : coloring_profile_output calI xs = coloring_profile_output calI ys := by
      unfold coloring_profile_output
      exact coloring_unique_filter_cons_tail a xs ys calI hprof
    have h_tail : xs = ys := ih ys hlen h_tail_prof
    rw [h_tail]

lemma coloring_unique_output_injective {α : Type*} [DecidableEq α]
    (calI : List (Finset α)) (hcov : coloring_covers_all_pairs calI) (n : ℕ) :
    Function.Injective (fun (x : Fin n → α) => coloring_profile_output calI (List.ofFn x)) := by
  intro x y hxy
  have hlen : (List.ofFn x).length = (List.ofFn y).length := by simp [List.length_ofFn]
  have heq : List.ofFn x = List.ofFn y :=
    coloring_unique_profile_output_injective_list calI hcov (List.ofFn x) (List.ofFn y) hlen hxy
  exact List.ofFn_injective heq

lemma coloring_unique_rate_eq_of_card_eq_pow (q n : ℕ) (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * Real.logb 2 ((q ^ n : ℕ) : ℝ) = Real.logb 2 (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0, Real.logb]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold Real.logb
    rw [Nat.cast_pow, Real.log_pow]
    calc
      (1 / (n : ℝ)) * (n * Real.log (q : ℝ) / Real.log 2)
        = ((1 / (n : ℝ)) * (n : ℝ)) * (Real.log (q : ℝ) / Real.log 2) := by ring
      _ = 1 * (Real.log (q : ℝ) / Real.log 2) := by rw [one_div_mul_cancel hn_ne]
      _ = Real.log (q : ℝ) / Real.log 2 := one_mul _

lemma coloring_unique_two_elem_profile_eq {α : Type*} [DecidableEq α] (a b : α) (calI : List (Finset α))
    (hnot : ∀ I ∈ calI, ¬ (a ∈ I ∧ b ∈ I)) :
    coloring_profile_output calI [a, b] = coloring_profile_output calI [b, a] := by
  unfold coloring_profile_output
  induction' calI with I Is ih
  · rfl
  · simp only [List.map_cons]
    have hI := hnot I (by simp)
    have hIs : ∀ J ∈ Is, ¬ (a ∈ J ∧ b ∈ J) := fun J hJ => hnot J (by simp [hJ])
    have h_eq : [a, b].filter (· ∈ I) = [b, a].filter (· ∈ I) := by
      by_cases ha : a ∈ I
      · have hb : b ∉ I := fun hb => hI ⟨ha, hb⟩
        simp [ha, hb]
      · by_cases hb : b ∈ I
        · simp [ha, hb]
        · simp [ha, hb]
    rw [h_eq, ih hIs]

lemma coloring_unique_card_image_lt_of_not_inj {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α]
    (f : α → β) (x y : α) (hxy : x ≠ y) (hfeq : f x = f y) :
    (Finset.image f Finset.univ).card < Fintype.card α := by
  have h_erase : Finset.image f Finset.univ = Finset.image f (Finset.univ.erase y) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      by_cases hwy : w = y
      · subst hwy
        exact ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩, hfeq⟩
      · exact ⟨w, Finset.mem_erase.mpr ⟨hwy, Finset.mem_univ w⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, rfl⟩
  rw [h_erase]
  have hle := Finset.card_image_le (f := f) (s := Finset.univ.erase y)
  rw [Finset.card_erase_of_mem (Finset.mem_univ y)] at hle
  rw [Finset.card_univ] at hle
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

lemma coloring_unique_log_lt_contradiction (q c : ℕ) (hq : 1 ≤ q) (hc1 : 1 ≤ c) (hc2 : c < q ^ 2) :
    (1 / (2 : ℝ)) * Real.logb 2 (c : ℝ) < Real.logb 2 (q : ℝ) := by
  have hc_pos : 0 < (c : ℝ) := Nat.cast_pos.mpr hc1
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq2_pos : 0 < ((q ^ 2 : ℕ) : ℝ) := by positivity
  have h_lt : (c : ℝ) < ((q ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hc2
  have h_log_lt : Real.log (c : ℝ) < Real.log ((q ^ 2 : ℕ) : ℝ) := Real.log_lt_log hc_pos h_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_logb_lt : Real.logb 2 (c : ℝ) < Real.logb 2 ((q ^ 2 : ℕ) : ℝ) := by
    unfold Real.logb
    exact div_lt_div_of_pos_right h_log_lt hlog2_pos
  have h_pow_eq : Real.logb 2 ((q ^ 2 : ℕ) : ℝ) = 2 * Real.logb 2 (q : ℝ) := by
    unfold Real.logb
    rw [Nat.cast_pow, Real.log_pow (q : ℝ) 2]
    ring
  rw [h_pow_eq] at h_logb_lt
  linarith

/-- The zero-error capacity and information rates equal log₂(q) for all n ≥ 1 iff every pair of distinct symbols is covered. -/
theorem coloring_channel_unique_reconstruction_iff (q : ℕ)
    (calI : List (Finset (Fin q))) :
    (Filter.limsup (fun n : ℕ =>
        (1 / (n : ℝ)) * Real.logb 2 ((Finset.image (fun (x : Fin n → Fin q) =>
          coloring_profile_output calI (List.ofFn x)) Finset.univ).card : ℝ)) Filter.atTop = Real.logb 2 (q : ℝ) ∧
      ∀ (n : ℕ), 1 ≤ n →
        (1 / (n : ℝ)) * Real.logb 2 ((Finset.image (fun (x : Fin n → Fin q) =>
          coloring_profile_output calI (List.ofFn x)) Finset.univ).card : ℝ) = Real.logb 2 (q : ℝ)) ↔
    coloring_covers_all_pairs calI := by
  constructor
  · intro ⟨_, hrate⟩
    unfold coloring_covers_all_pairs
    intro a b hab
    by_contra hnot
    have hq : 1 ≤ q := by
      obtain ⟨va, ha⟩ := a
      omega
    have hnot' : ∀ I ∈ calI, ¬ (a ∈ I ∧ b ∈ I) := by
      intro I hI h_both
      exact hnot ⟨I, hI, h_both⟩
    let x : Fin 2 → Fin q := ![a, b]
    let y : Fin 2 → Fin q := ![b, a]
    have hxy : x ≠ y := by
      intro h_eq
      have h0 : x 0 = y 0 := congrFun h_eq 0
      exact hab h0
    have h_prof_eq : coloring_profile_output calI (List.ofFn x) = coloring_profile_output calI (List.ofFn y) := by
      change coloring_profile_output calI [a, b] = coloring_profile_output calI [b, a]
      exact coloring_unique_two_elem_profile_eq a b calI hnot'
    let F := fun (w : Fin 2 → Fin q) => coloring_profile_output calI (List.ofFn w)
    have hcard_lt : (Finset.image F Finset.univ).card < Fintype.card (Fin 2 → Fin q) :=
      coloring_unique_card_image_lt_of_not_inj F x y hxy h_prof_eq
    have hcard_univ : Fintype.card (Fin 2 → Fin q) = q ^ 2 := by simp
    rw [hcard_univ] at hcard_lt
    have hrate2 := hrate 2 (by omega)
    have h_pos : 1 ≤ (Finset.image F Finset.univ).card := by
      have : F x ∈ Finset.image F Finset.univ := Finset.mem_image_of_mem F (Finset.mem_univ x)
      exact Finset.Nonempty.card_pos ⟨F x, this⟩
    have hlt := coloring_unique_log_lt_contradiction q (Finset.image F Finset.univ).card hq h_pos hcard_lt
    exact (ne_of_lt hlt) hrate2
  · intro hcov
    have hinj : ∀ n, Function.Injective (fun (x : Fin n → Fin q) => coloring_profile_output calI (List.ofFn x)) :=
      coloring_unique_output_injective calI hcov
    have hrate : ∀ (n : ℕ), 1 ≤ n →
        (1 / (n : ℝ)) * Real.logb 2 ((Finset.image (fun (x : Fin n → Fin q) =>
          coloring_profile_output calI (List.ofFn x)) Finset.univ).card : ℝ) = Real.logb 2 (q : ℝ) := by
      intro n hn
      rw [Finset.card_image_of_injective _ (hinj n)]
      rw [Finset.card_univ]
      have : Fintype.card (Fin n → Fin q) = q ^ n := by simp
      rw [this]
      exact coloring_unique_rate_eq_of_card_eq_pow q n hn
    refine ⟨?_, hrate⟩
    have heq : ∀ᶠ (n : ℕ) in Filter.atTop,
        (1 / (n : ℝ)) * Real.logb 2 ((Finset.image (fun (x : Fin n → Fin q) =>
          coloring_profile_output calI (List.ofFn x)) Finset.univ).card : ℝ) = Real.logb 2 (q : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact hrate n hn
    rw [Filter.limsup_congr heq]
    exact Filter.limsup_const (Real.logb 2 (q : ℝ))
