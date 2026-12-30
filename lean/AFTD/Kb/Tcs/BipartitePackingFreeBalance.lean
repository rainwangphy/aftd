import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteInstallBalancedLink
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# bipartite_packing_free_balance

Topic: graphs   Node: 08c0ffb52400

Provenance: helper lemma. OP-3897, IN-3425. Counting and alternating horizontal paths on partial tilings in the session 5 walk note. Original auxiliary reduction for arXiv:2612.27174 section 6.

A packing is a collection of cell-disjoint alternating rectangles in a Boolean matrix. The free cells are the uncovered ones. Free cells are balanced when every row and every column has equally many free true and free false entries. If every row and column of the whole matrix has half its entries true, then the free cells of every packing are balanced.
-/

open scoped Classical
open LinkSquare.Paving LinkSquare.Paving.Slide

lemma bipartite_packing_free_balance_bool_alt_row2 (x1 x2 x3 x4 : Bool)
    (h1 : ¬ x1 = x3) (h2 : ¬ x2 = x4) (h3 : ¬ x1 = x2) :
    ¬ x3 = x4 := by
  revert x1 x2 x3 x4; decide

lemma bipartite_packing_free_balance_bool_alt_sum (x1 x2 : Bool) (h : ¬ x1 = x2) :
    (if x1 = true then 1 else 0) + (if x2 = true then 1 else 0) =
    (if x1 = false then 1 else 0) + (if x2 = false then 1 else 0) := by
  revert x1 x2; decide

lemma bipartite_packing_free_balance_row_tile_sum_eq {m n : ℕ} (A : Fin m → Fin n → Bool) (B : Pane m n)
    (hAlt : DistantSwitch.Alt A B.1 B.2.1 B.2.2.1 B.2.2.2) (i : Fin m) :
    ∑ t, (if Appears B i t ∧ A i t = true then 1 else 0) =
    ∑ t, (if Appears B i t ∧ A i t = false then 1 else 0) := by
  dsimp [DistantSwitch.Alt] at hAlt
  rcases hAlt with ⟨h1, h2, h3⟩
  by_cases hi : i = B.1 ∨ i = B.2.1
  · have hneq : B.2.2.1 ≠ B.2.2.2 := by
      intro heq
      rw [heq] at h3
      contradiction
    have hsum (g : Bool) : ∑ t, (if Appears B i t ∧ A i t = g then 1 else 0) =
        (if A i B.2.2.1 = g then 1 else 0) + (if A i B.2.2.2 = g then 1 else 0) := by
      have h_univ : (Finset.univ : Finset (Fin n)) =
          {B.2.2.1, B.2.2.2} ∪ (Finset.univ \ {B.2.2.1, B.2.2.2}) := by
        ext x; simp
      rw [h_univ, Finset.sum_union (Finset.disjoint_sdiff)]
      have h_rest : ∑ t ∈ Finset.univ \ {B.2.2.1, B.2.2.2}, (if Appears B i t ∧ A i t = g then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at ht
        have : ¬ Appears B i t := by
          intro hApp
          dsimp [Appears] at hApp
          rcases hApp.2 with h | h <;> [exact ht.1 h; exact ht.2 h]
        simp [this]
      rw [h_rest, add_zero, Finset.sum_pair hneq]
      have hApp1 : Appears B i B.2.2.1 := ⟨hi, Or.inl rfl⟩
      have hApp2 : Appears B i B.2.2.2 := ⟨hi, Or.inr rfl⟩
      simp [hApp1, hApp2]
    rw [hsum true, hsum false]
    rcases hi with rfl | rfl
    · exact bipartite_packing_free_balance_bool_alt_sum (A B.1 B.2.2.1) (A B.1 B.2.2.2) h3
    · have hrow2 := bipartite_packing_free_balance_bool_alt_row2 (A B.1 B.2.2.1) (A B.1 B.2.2.2) (A B.2.1 B.2.2.1) (A B.2.1 B.2.2.2) h1 h2 h3
      exact bipartite_packing_free_balance_bool_alt_sum (A B.2.1 B.2.2.1) (A B.2.1 B.2.2.2) hrow2
  · have hsum (g : Bool) : ∑ t, (if Appears B i t ∧ A i t = g then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have : ¬ Appears B i t := by
        intro hApp
        dsimp [Appears] at hApp
        exact hi hApp.1
      simp [this]
    rw [hsum true, hsum false]

lemma bipartite_packing_free_balance_col_tile_sum_eq {m n : ℕ} (A : Fin m → Fin n → Bool) (B : Pane m n)
    (hAlt : DistantSwitch.Alt A B.1 B.2.1 B.2.2.1 B.2.2.2) (t : Fin n) :
    ∑ i, (if Appears B i t ∧ A i t = true then 1 else 0) =
    ∑ i, (if Appears B i t ∧ A i t = false then 1 else 0) := by
  dsimp [DistantSwitch.Alt] at hAlt
  rcases hAlt with ⟨h1, h2, h3⟩
  by_cases ht : t = B.2.2.1 ∨ t = B.2.2.2
  · have hneq : B.1 ≠ B.2.1 := by
      intro heq
      rw [heq] at h1
      contradiction
    have hsum (g : Bool) : ∑ i, (if Appears B i t ∧ A i t = g then 1 else 0) =
        (if A B.1 t = g then 1 else 0) + (if A B.2.1 t = g then 1 else 0) := by
      have h_univ : (Finset.univ : Finset (Fin m)) =
          {B.1, B.2.1} ∪ (Finset.univ \ {B.1, B.2.1}) := by
        ext x; simp
      rw [h_univ, Finset.sum_union (Finset.disjoint_sdiff)]
      have h_rest : ∑ i ∈ Finset.univ \ {B.1, B.2.1}, (if Appears B i t ∧ A i t = g then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hi
        have : ¬ Appears B i t := by
          intro hApp
          dsimp [Appears] at hApp
          rcases hApp.1 with h | h <;> [exact hi.1 h; exact hi.2 h]
        simp [this]
      rw [h_rest, add_zero, Finset.sum_pair hneq]
      have hApp1 : Appears B B.1 t := ⟨Or.inl rfl, ht⟩
      have hApp2 : Appears B B.2.1 t := ⟨Or.inr rfl, ht⟩
      simp [hApp1, hApp2]
    rw [hsum true, hsum false]
    rcases ht with rfl | rfl
    · exact bipartite_packing_free_balance_bool_alt_sum (A B.1 B.2.2.1) (A B.2.1 B.2.2.1) h1
    · exact bipartite_packing_free_balance_bool_alt_sum (A B.1 B.2.2.2) (A B.2.1 B.2.2.2) h2
  · have hsum (g : Bool) : ∑ i, (if Appears B i t ∧ A i t = g then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have : ¬ Appears B i t := by
        intro hApp
        dsimp [Appears] at hApp
        exact ht hApp.2
      simp [this]
    rw [hsum true, hsum false]

lemma bipartite_packing_free_balance_cell_split {m n : ℕ} (A : Fin m → Fin n → Bool) (L : Layout m n)
    (ok : Lawful A L) (g : Bool) (i : Fin m) (t : Fin n) :
    (if A i t = g then 1 else 0) =
      dotCount A L g i t + ∑ B ∈ L, (if Appears B i t ∧ A i t = g then 1 else 0) := by
  dsimp [dotCount]
  by_cases hf : FreeSite L i t
  · have hsum : ∑ B ∈ L, (if Appears B i t ∧ A i t = g then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro B hB
      have := hf B hB
      simp [this]
    rw [hsum, add_zero]
    simp [hf]
  · have h_not_free : ¬(A i t = g ∧ FreeSite L i t) := fun h => hf h.2
    rw [if_neg h_not_free, zero_add]
    dsimp [FreeSite] at hf
    push Not at hf
    rcases hf with ⟨B, hB, hApp⟩
    have hsum : ∑ C ∈ L, (if Appears C i t ∧ A i t = g then 1 else 0) =
        (if Appears B i t ∧ A i t = g then 1 else 0) := by
      apply Finset.sum_eq_single B
      · intro C hCL hCne
        have hnot : ¬ Appears C i t := by
          intro hAppC
          have hCB : C = B := ok.2 C hCL B hB i t hAppC hApp
          exact hCne hCB
        simp [hnot]
      · intro hnotB
        contradiction
    rw [hsum]
    simp [hApp]

lemma bipartite_packing_free_balance_half_eq_card {ι : Type} [Fintype ι] (f : ι → Bool)
    (h : DistantSwitch.half Finset.univ f) :
    {i ∈ (Finset.univ : Finset ι) | f i = true}.card = {i ∈ (Finset.univ : Finset ι) | f i = false}.card := by
  dsimp [DistantSwitch.half] at h
  have h_sum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => f i = true)
  have h_not : (Finset.filter (fun a => ¬f a = true) (Finset.univ : Finset ι)) =
               Finset.filter (fun a => f a = false) Finset.univ := by
    ext a; simp
  rw [h_not] at h_sum
  change 2 * (Finset.filter (fun i => f i = true) Finset.univ).card = (Finset.univ : Finset ι).card at h
  omega

lemma bipartite_packing_free_balance_row_balance {m n : ℕ} {A : Fin m → Fin n → Bool} {L : Layout m n}
    (reg : DistantSwitch.Regular A) (ok : Lawful A L) (i : Fin m) :
    ∑ t, dotCount A L true i t = ∑ t, dotCount A L false i t := by
  have h_split (g : Bool) :
      (∑ t, if A i t = g then 1 else 0) =
      (∑ t, dotCount A L g i t) + ∑ B ∈ L, ∑ t, (if Appears B i t ∧ A i t = g then 1 else 0) := by
    have h1 : (∑ t, if A i t = g then 1 else 0) =
        ∑ t, (dotCount A L g i t + ∑ B ∈ L, (if Appears B i t ∧ A i t = g then 1 else 0)) := by
      congr 1; ext t; exact bipartite_packing_free_balance_cell_split A L ok g i t
    rw [h1, Finset.sum_add_distrib, Finset.sum_comm]
  have h_tiles : (∑ B ∈ L, ∑ t, (if Appears B i t ∧ A i t = true then 1 else 0)) =
      ∑ B ∈ L, ∑ t, (if Appears B i t ∧ A i t = false then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro B hB
    exact bipartite_packing_free_balance_row_tile_sum_eq A B (ok.1 B hB) i
  have h_total : (∑ t, if A i t = true then 1 else 0) = (∑ t, if A i t = false then 1 else 0) := by
    rw [← Finset.card_filter (fun t => A i t = true) Finset.univ,
        ← Finset.card_filter (fun t => A i t = false) Finset.univ]
    exact bipartite_packing_free_balance_half_eq_card (A i) (reg.1 i)
  have h_t := h_split true
  have h_f := h_split false
  omega

lemma bipartite_packing_free_balance_col_balance {m n : ℕ} {A : Fin m → Fin n → Bool} {L : Layout m n}
    (reg : DistantSwitch.Regular A) (ok : Lawful A L) (t : Fin n) :
    ∑ i, dotCount A L true i t = ∑ i, dotCount A L false i t := by
  have h_split (g : Bool) :
      (∑ i, if A i t = g then 1 else 0) =
      (∑ i, dotCount A L g i t) + ∑ B ∈ L, ∑ i, (if Appears B i t ∧ A i t = g then 1 else 0) := by
    have h1 : (∑ i, if A i t = g then 1 else 0) =
        ∑ i, (dotCount A L g i t + ∑ B ∈ L, (if Appears B i t ∧ A i t = g then 1 else 0)) := by
      congr 1; ext i; exact bipartite_packing_free_balance_cell_split A L ok g i t
    rw [h1, Finset.sum_add_distrib, Finset.sum_comm]
  have h_tiles : (∑ B ∈ L, ∑ i, (if Appears B i t ∧ A i t = true then 1 else 0)) =
      ∑ B ∈ L, ∑ i, (if Appears B i t ∧ A i t = false then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro B hB
    exact bipartite_packing_free_balance_col_tile_sum_eq A B (ok.1 B hB) t
  have h_total : (∑ i, if A i t = true then 1 else 0) = (∑ i, if A i t = false then 1 else 0) := by
    rw [← Finset.card_filter (fun i => A i t = true) Finset.univ,
        ← Finset.card_filter (fun i => A i t = false) Finset.univ]
    exact bipartite_packing_free_balance_half_eq_card (fun i => A i t) (reg.2 t)
  have h_t := h_split true
  have h_f := h_split false
  omega

theorem bipartite_packing_free_balance {m n : ℕ} {A : Fin m → Fin n → Bool}
    {L : LinkSquare.Paving.Layout m n} (reg : DistantSwitch.Regular A)
    (ok : LinkSquare.Paving.Lawful A L) : LinkSquare.Paving.Slide.EvenFree A L := ⟨bipartite_packing_free_balance_row_balance reg ok,
   bipartite_packing_free_balance_col_balance reg ok⟩
