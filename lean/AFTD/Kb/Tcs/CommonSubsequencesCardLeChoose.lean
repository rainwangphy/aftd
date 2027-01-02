import AFTD.Prelude
import AFTD.Kb.Tcs.CommonSubsequences
import AFTD.Kb.Tcs.MemCommonSubsequences
import AFTD.Kb.Tcs.CommonSubsequencesZero

/-!
# common_subsequences_card_le_choose

Topic: information   Node: 04c2f802a5bd

Provenance: formalization of a published result. Source: arXiv:2612.50645 Lemma 1

Let L, a, b be nonnegative integers. Let u, v be finite sequences over an arbitrary alphabet with decidable equality such that |u| = L + a and |v| = L + b. If every common subsequence of u and v has length at most L (that is, LCS(u, v) ≤ L), then the cardinality of the finite set common_subsequences L u v is at most Nat.choose (a + b) a.
-/

lemma common_subsequences_card_le_choose_left {α : Type*} [DecidableEq α]
    (L : ℕ) (u v : List α) (hu : u.length = L) :
    (common_subsequences L u v).card ≤ 1 := by
  have : common_subsequences L u v ⊆ {u} := by
    intro w hw
    rw [mem_common_subsequences] at hw
    have hw_eq : w = u := (List.Sublist.length_eq hw.1).mp (hw.2.2.trans hu.symm)
    simp [hw_eq]
  exact (Finset.card_le_card this).trans (by simp)

lemma common_subsequences_card_le_choose_right {α : Type*} [DecidableEq α]
    (L : ℕ) (u v : List α) (hv : v.length = L) :
    (common_subsequences L u v).card ≤ 1 := by
  have : common_subsequences L u v ⊆ {v} := by
    intro w hw
    rw [mem_common_subsequences] at hw
    have hw_eq : w = v := (List.Sublist.length_eq hw.2.1).mp (hw.2.2.trans hv.symm)
    simp [hw_eq]
  exact (Finset.card_le_card this).trans (by simp)

lemma common_subsequences_card_le_choose_tail {α : Type*} [DecidableEq α]
    (L₀ : ℕ) (x : α) (u' v' : List α)
    (hlcs : ∀ w : List α, w.Sublist (x :: u') → w.Sublist (x :: v') → w.length ≤ L₀ + 1) :
    (common_subsequences (L₀ + 1) (x :: u') (x :: v')).card ≤
      (common_subsequences L₀ u' v').card := by
  have h_sub : common_subsequences (L₀ + 1) (x :: u') (x :: v') ⊆
      (common_subsequences L₀ u' v').image (x :: ·) := by
    intro w hw
    rw [mem_common_subsequences] at hw
    rcases hw with ⟨hwu, hwv, hwlen⟩
    cases w with
    | nil => contradiction
    | cons z w₀ =>
      have hz : z = x := by
        by_contra hne
        have hyu : (z :: w₀).Sublist u' := by
          cases hwu with
          | cons _ h => exact h
          | cons_cons => contradiction
        have hyv : (z :: w₀).Sublist v' := by
          cases hwv with
          | cons _ h => exact h
          | cons_cons => contradiction
        have h_contra := hlcs (x :: z :: w₀) (hyu.cons_cons x) (hyv.cons_cons x)
        simp only [List.length_cons] at h_contra hwlen
        omega
      cases hz
      have hw₀u : w₀.Sublist u' := by
        cases hwu with
        | cons _ h => exact (List.sublist_cons_self x w₀).trans h
        | cons_cons => assumption
      have hw₀v : w₀.Sublist v' := by
        cases hwv with
        | cons _ h => exact (List.sublist_cons_self x w₀).trans h
        | cons_cons => assumption
      have hw₀len : w₀.length = L₀ := by
        simp only [List.length_cons] at hwlen
        omega
      have hw₀_mem : w₀ ∈ common_subsequences L₀ u' v' := by
        rw [mem_common_subsequences]
        exact ⟨hw₀u, hw₀v, hw₀len⟩
      exact Finset.mem_image_of_mem (x :: ·) hw₀_mem
  refine (Finset.card_le_card h_sub).trans ?_
  rw [Finset.card_image_of_injective _ (List.cons_injective)]

lemma common_subsequences_card_le_choose_subset_union {α : Type*} [DecidableEq α]
    (L : ℕ) (x y : α) (u' v' : List α) (hne : x ≠ y) (hL : 0 < L) :
    common_subsequences L (x :: u') (y :: v') ⊆
      common_subsequences L u' (y :: v') ∪ common_subsequences L (x :: u') v' := by
  intro w hw
  rw [mem_common_subsequences] at hw
  rcases hw with ⟨hwu, hwv, hwlen⟩
  cases w with
  | nil =>
    simp only [List.length_nil] at hwlen
    omega
  | cons z w₀ =>
    by_cases hz : z = x
    · cases hz
      have hzv : (x :: w₀).Sublist v' := by
        cases hwv with
        | cons _ h => exact h
        | cons_cons => contradiction
      rw [Finset.mem_union, mem_common_subsequences, mem_common_subsequences]
      right
      exact ⟨hwu, hzv, hwlen⟩
    · have hzu : (z :: w₀).Sublist u' := by
        cases hwu with
        | cons _ h => exact h
        | cons_cons => contradiction
      rw [Finset.mem_union, mem_common_subsequences, mem_common_subsequences]
      left
      exact ⟨hzu, hwv, hwlen⟩

lemma common_subsequences_card_le_choose_aux {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (L a b : ℕ) (u v : List α),
      u.length + v.length ≤ n →
      u.length = L + a →
      v.length = L + b →
      (∀ w : List α, w.Sublist u → w.Sublist v → w.length ≤ L) →
      (common_subsequences L u v).card ≤ Nat.choose (a + b) a := by
  induction' n using Nat.strong_induction_on with n ih
  intro L a b u v hlen hu hv hlcs
  by_cases hL : L = 0
  · subst hL
    rw [common_subsequences_zero]
    simp only [Finset.card_singleton]
    have : 0 < Nat.choose (a + b) a := Nat.choose_pos (by omega)
    omega
  by_cases ha : a = 0
  · subst ha
    rw [add_zero] at hu
    have hcard := common_subsequences_card_le_choose_left L u v hu
    have hch : Nat.choose (0 + b) 0 = 1 := by simp
    omega
  by_cases hb : b = 0
  · subst hb
    rw [add_zero] at hv
    have hcard := common_subsequences_card_le_choose_right L u v hv
    have hch : Nat.choose (a + 0) a = 1 := by simp
    omega
  obtain ⟨x, u', rfl⟩ : ∃ x u', u = x :: u' := by
    cases u
    · simp only [List.length_nil] at hu; omega
    · exact ⟨_, _, rfl⟩
  obtain ⟨y, v', rfl⟩ : ∃ y v', v = y :: v' := by
    cases v
    · simp only [List.length_nil] at hv; omega
    · exact ⟨_, _, rfl⟩
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨L₀, rfl⟩ : ∃ L₀, L = L₀ + 1 := Nat.exists_eq_succ_of_ne_zero hL
    have h1 := common_subsequences_card_le_choose_tail L₀ x u' v' hlcs
    have hlcs' : ∀ w : List α, w.Sublist u' → w.Sublist v' → w.length ≤ L₀ := by
      intro w hwu' hwv'
      have := hlcs (x :: w) (hwu'.cons_cons x) (hwv'.cons_cons x)
      simp only [List.length_cons] at this
      omega
    have hu' : u'.length = L₀ + a := by
      simp only [List.length_cons] at hu
      omega
    have hv' : v'.length = L₀ + b := by
      simp only [List.length_cons] at hv
      omega
    have hlt : u'.length + v'.length < n := by
      have : (x :: u').length + (x :: v').length ≤ n := hlen
      simp only [List.length_cons] at this ⊢
      omega
    have hih := ih (u'.length + v'.length) hlt L₀ a b u' v' (le_refl _) hu' hv' hlcs'
    exact h1.trans hih
  · obtain ⟨a₀, rfl⟩ : ∃ a₀, a = a₀ + 1 := Nat.exists_eq_succ_of_ne_zero ha
    obtain ⟨b₀, rfl⟩ : ∃ b₀, b = b₀ + 1 := Nat.exists_eq_succ_of_ne_zero hb
    have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    have hsub := common_subsequences_card_le_choose_subset_union L x y u' v' hxy hLpos
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlcs_left : ∀ w : List α, w.Sublist u' → w.Sublist (y :: v') → w.length ≤ L := by
      intro w hwu' hwv
      exact hlcs w (hwu'.cons x) hwv
    have hlcs_right : ∀ w : List α, w.Sublist (x :: u') → w.Sublist v' → w.length ≤ L := by
      intro w hwu hwv'
      exact hlcs w hwu (hwv'.cons y)
    have hu' : u'.length = L + a₀ := by
      simp only [List.length_cons] at hu
      omega
    have hv' : v'.length = L + b₀ := by
      simp only [List.length_cons] at hv
      omega
    have hlt_left : u'.length + (y :: v').length < n := by
      have : (x :: u').length + (y :: v').length ≤ n := hlen
      simp only [List.length_cons] at this ⊢
      omega
    have hlt_right : (x :: u').length + v'.length < n := by
      have : (x :: u').length + (y :: v').length ≤ n := hlen
      simp only [List.length_cons] at this ⊢
      omega
    have hih_left := ih (u'.length + (y :: v').length) hlt_left L a₀ (b₀ + 1) u' (y :: v')
      (le_refl _) hu' hv hlcs_left
    have hih_right := ih ((x :: u').length + v'.length) hlt_right L (a₀ + 1) b₀ (x :: u') v'
      (le_refl _) hu hv' hlcs_right
    have hpascal : Nat.choose (a₀ + (b₀ + 1)) a₀ + Nat.choose ((a₀ + 1) + b₀) (a₀ + 1) =
        Nat.choose ((a₀ + 1) + (b₀ + 1)) (a₀ + 1) := by
      have h1 : a₀ + (b₀ + 1) = a₀ + b₀ + 1 := by omega
      have h2 : (a₀ + 1) + b₀ = a₀ + b₀ + 1 := by omega
      have h3 : (a₀ + 1) + (b₀ + 1) = a₀ + b₀ + 1 + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ' (a₀ + b₀ + 1) a₀).symm
    omega

/-- Upper bound on the number of common subsequences of length L when LCS ≤ L. -/
theorem common_subsequences_card_le_choose {α : Type*} [DecidableEq α] (L a b : ℕ) (u v : List α) (hu : u.length = L + a) (hv : v.length = L + b) (hlcs : ∀ w : List α, w.Sublist u → w.Sublist v → w.length ≤ L) : (common_subsequences L u v).card ≤ Nat.choose (a + b) a := common_subsequences_card_le_choose_aux (u.length + v.length) L a b u v (le_refl _) hu hv hlcs
