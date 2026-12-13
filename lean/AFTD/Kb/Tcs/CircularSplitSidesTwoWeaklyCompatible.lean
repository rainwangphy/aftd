import AFTD.Prelude
import AFTD.Kb.Tcs.CircularSplitSides
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# circular_split_sides_two_weakly_compatible

Topic: combinatorics   Node: 05ff89437961

Provenance: formalization of a published result. Source: arXiv:2612.01710, Section 1

For every natural number n, the circular split system on n labels is 2-weakly compatible.
-/

lemma circular_split_sides_two_weakly_compatible_convex {n : ℕ} {B : Finset (Fin n)}
    (hB : B ∈ circular_split_sides n) (hBne : B ≠ ∅) {x y z : Fin n}
    (hx : x ∈ B) (hz : z ∈ B) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ B := by
  unfold circular_split_sides at hB
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  rcases hB with rfl | ⟨p, hp, rfl⟩
  · exact (hBne rfl).elim
  · simp only [Finset.mem_Icc] at hx hz ⊢
    exact ⟨hx.1.trans hxy, hyz.trans hz.2⟩

lemma circular_split_sides_two_weakly_compatible_not_empty {n : ℕ} {p : Fin n} {A : Finset (Fin n)} {a : Fin n}
    (hA : A.card = 4) (ha : a ∈ A) {B : Finset (Fin n)}
    (h_tr : ∀ b ∈ A, ((b ∈ B ↔ p ∈ B) ↔ b = a)) : B ≠ ∅ := by
  rintro rfl
  obtain ⟨b, hbA, hba⟩ : ∃ b ∈ A, b ≠ a := by
    by_contra! h
    have : A ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (h x hx)
    have : A.card ≤ 1 := (Finset.card_le_card this).trans (by simp)
    omega
  have h1 := h_tr a ha
  have h2 := h_tr b hbA
  simp only [Finset.notMem_empty] at h1 h2
  tauto

lemma circular_split_sides_two_weakly_compatible_split_cases {α : Type*} [DecidableEq α]
    {A : Finset α} {a : α} (ha : a ∈ A) {p : α} {B : Finset α}
    (h_tr : ∀ b ∈ A, ((b ∈ B ↔ p ∈ B) ↔ b = a)) :
    (p ∈ B ∧ a ∈ B ∧ ∀ b ∈ A, b ≠ a → b ∉ B) ∨
    (p ∉ B ∧ a ∉ B ∧ ∀ b ∈ A, b ≠ a → b ∈ B) := by
  by_cases hp : p ∈ B
  · left
    refine ⟨hp, ?_, ?_⟩
    · specialize h_tr a ha; tauto
    · intro b hbA hba; specialize h_tr b hbA; tauto
  · right
    refine ⟨hp, ?_, ?_⟩
    · specialize h_tr a ha; tauto
    · intro b hbA hba; specialize h_tr b hbA; tauto

lemma circular_split_sides_two_weakly_compatible_not_case2_of_between {n : ℕ}
    {A : Finset (Fin n)} {a x y : Fin n}
    (hx : x ∈ A) (hy : y ∈ A) (hxa : x < a) (hay : a < y)
    {B : Finset (Fin n)} (hB : B ∈ circular_split_sides n) (hBne : B ≠ ∅)
    (h_case2 : a ∉ B ∧ (∀ b ∈ A, b ≠ a → b ∈ B)) : False := by
  have hxB : x ∈ B := h_case2.2 x hx hxa.ne
  have hyB : y ∈ B := h_case2.2 y hy hay.ne'
  have haB : a ∈ B := circular_split_sides_two_weakly_compatible_convex hB hBne hxB hyB hxa.le hay.le
  exact h_case2.1 haB

lemma circular_split_sides_two_weakly_compatible_lt_of_case1_right {n : ℕ}
    {A : Finset (Fin n)} {a z p : Fin n}
    (hz : z ∈ A) (haz : a < z)
    {B : Finset (Fin n)} (hB : B ∈ circular_split_sides n) (hBne : B ≠ ∅)
    (h_case1 : p ∈ B ∧ a ∈ B ∧ (∀ b ∈ A, b ≠ a → b ∉ B)) : p < z := by
  by_contra! hzp
  have hzB : z ∈ B := circular_split_sides_two_weakly_compatible_convex hB hBne h_case1.2.1 h_case1.1 haz.le hzp
  exact h_case1.2.2 z hz haz.ne' hzB

lemma circular_split_sides_two_weakly_compatible_lt_of_case1_left {n : ℕ}
    {A : Finset (Fin n)} {a z p : Fin n}
    (hz : z ∈ A) (hza : z < a)
    {B : Finset (Fin n)} (hB : B ∈ circular_split_sides n) (hBne : B ≠ ∅)
    (h_case1 : p ∈ B ∧ a ∈ B ∧ (∀ b ∈ A, b ≠ a → b ∉ B)) : z < p := by
  by_contra! hpz
  have hzB : z ∈ B := circular_split_sides_two_weakly_compatible_convex hB hBne h_case1.1 h_case1.2.1 hpz hza.le
  exact h_case1.2.2 z hz hza.ne hzB

lemma circular_split_sides_two_weakly_compatible_exists_four_ordered {α : Type*} [LinearOrder α]
    {s : Finset α} (hs : s.card = 4) :
    ∃ a0 a1 a2 a3 : α, a0 ∈ s ∧ a1 ∈ s ∧ a2 ∈ s ∧ a3 ∈ s ∧
      a0 < a1 ∧ a1 < a2 ∧ a2 < a3 := by
  let l := s.sort
  have hl_len : l.length = 4 := by rw [Finset.length_sort, hs]
  have hsort : l.SortedLT := s.sortedLT_sort
  have h0 : 0 < l.length := by omega
  have h1 : 1 < l.length := by omega
  have h2 : 2 < l.length := by omega
  have h3 : 3 < l.length := by omega
  refine ⟨l[0], l[1], l[2], l[3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0)
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h2)
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h3)
  · exact (hsort.getElem_lt_getElem_iff (hi := h0) (hj := h1)).mpr (by decide)
  · exact (hsort.getElem_lt_getElem_iff (hi := h1) (hj := h2)).mpr (by decide)
  · exact (hsort.getElem_lt_getElem_iff (hi := h2) (hj := h3)).mpr (by decide)

/-- Circular split systems are 2-weakly compatible. -/
theorem circular_split_sides_two_weakly_compatible (n : ℕ) : split_sides_two_weakly_compatible (circular_split_sides n) := by
  intro ⟨p, q, A, _hpq, _hpA, _hqA, hA, h_all⟩
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, h01, h12, h23⟩ :=
    circular_split_sides_two_weakly_compatible_exists_four_ordered hA
  obtain ⟨B0, hB0_in, _hB0_pq, hB0_tr⟩ := h_all a0 ha0
  obtain ⟨B1, hB1_in, _hB1_pq, hB1_tr⟩ := h_all a1 ha1
  obtain ⟨B2, hB2_in, _hB2_pq, hB2_tr⟩ := h_all a2 ha2
  have hB0_ne := circular_split_sides_two_weakly_compatible_not_empty hA ha0 hB0_tr
  have hB1_ne := circular_split_sides_two_weakly_compatible_not_empty hA ha1 hB1_tr
  have hB2_ne := circular_split_sides_two_weakly_compatible_not_empty hA ha2 hB2_tr
  have h1_cases := circular_split_sides_two_weakly_compatible_split_cases ha1 hB1_tr
  have h2_cases := circular_split_sides_two_weakly_compatible_split_cases ha2 hB2_tr
  have h0_cases := circular_split_sides_two_weakly_compatible_split_cases ha0 hB0_tr
  have h1_c1 : p ∈ B1 ∧ a1 ∈ B1 ∧ ∀ b ∈ A, b ≠ a1 → b ∉ B1 := by
    rcases h1_cases with h | h
    · exact h
    · exfalso
      exact circular_split_sides_two_weakly_compatible_not_case2_of_between ha0 ha2 h01 h12 hB1_in hB1_ne h.2
  have h2_c1 : p ∈ B2 ∧ a2 ∈ B2 ∧ ∀ b ∈ A, b ≠ a2 → b ∉ B2 := by
    rcases h2_cases with h | h
    · exact h
    · exfalso
      exact circular_split_sides_two_weakly_compatible_not_case2_of_between ha1 ha3 h12 h23 hB2_in hB2_ne h.2
  have hp2 : p < a2 :=
    circular_split_sides_two_weakly_compatible_lt_of_case1_right ha2 h12 hB1_in hB1_ne h1_c1
  have h1p : a1 < p :=
    circular_split_sides_two_weakly_compatible_lt_of_case1_left ha1 h12 hB2_in hB2_ne h2_c1
  rcases h0_cases with h0 | h0
  · have ha1B : a1 ∈ B0 :=
      circular_split_sides_two_weakly_compatible_convex hB0_in hB0_ne h0.2.1 h0.1 h01.le h1p.le
    exact h0.2.2 a1 ha1 h01.ne' ha1B
  · have ha1B : a1 ∈ B0 := h0.2.2 a1 ha1 h01.ne'
    have ha2B : a2 ∈ B0 := h0.2.2 a2 ha2 (h01.trans h12).ne'
    have hpB : p ∈ B0 :=
      circular_split_sides_two_weakly_compatible_convex hB0_in hB0_ne ha1B ha2B h1p.le hp2.le
    exact h0.1 hpB
