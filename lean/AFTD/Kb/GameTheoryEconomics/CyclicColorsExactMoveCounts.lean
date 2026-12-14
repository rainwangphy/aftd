import AFTD.Prelude

/-!
# cyclic_colors_exact_move_counts

Topic: combinatorial_games   Node: 82cd36d35d89

Provenance: formalization of a published result. Source: arXiv:2612.09902 Lemma 3.6

Let x : ℕ → ℕ be a sequence satisfying x 0 = 0, x 1 = 1, and x (n + 2) = 2 * x (n + 1) + 2 * x n for all n : ℕ. Let A_N12_02, A_01N_02, A_0N2_02, A_0NN_02, A_NN2_02, A_N21_01, A_02N_01, A_0NN_01, A_NN1_01, A_NNN_01, A_NNN_02, A_NNN_00 : ℕ → ℕ be twelve sequences of natural numbers satisfying the base conditions A_N12_02 1 = 2, A_01N_02 1 = 2, A_0N2_02 1 = 2, A_0NN_02 1 = 2, A_NN2_02 1 = 2, A_N21_01 1 = 1, A_02N_01 1 = 1, A_0NN_01 1 = 1, A_NN1_01 1 = 1, A_NNN_01 1 = 1, A_NNN_02 1 = 2, and A_NNN_00 1 = 3, and satisfying for all n : ℕ the recurrences A_NNN_01 (n + 2) = A_0NN_02 (n + 1) + A_NN2_02 (n + 1) + 1, A_NNN_02 (n + 2) = A_0NN_01 (n + 1) + A_NN1_01 (n + 1) + 5, A_NN1_01 (n + 2) = A_01N_02 (n + 1) + A_NN2_02 (n + 1) + 1, A_NN2_02 (n + 2) = A_0N2_02 (n + 1) + A_02N_01 (n + 1) + A_NN2_02 (n + 1) + 2, A_0NN_01 (n + 2) = A_0NN_02 (n + 1) + A_N12_02 (n + 1) + 1, A_0NN_02 (n + 2) = A_0NN_02 (n + 1) + A_N21_01 (n + 1) + A_0N2_02 (n + 1) + 2, A_0N2_02 (n + 2) = 2 * A_0N2_02 (n + 1) + (x (n + 2) - 1) + 2, A_02N_01 (n + 2) = A_0N2_02 (n + 1) + (x (n + 2) + x (n + 1) - 1) + 1, A_01N_02 (n + 2) = A_01N_02 (n + 1) + A_N21_01 (n + 1) + (x (n + 2) + x (n + 1) - 1) + 2, A_N21_01 (n + 2) = (x (n + 2) + x (n + 1) - 1) + A_0N2_02 (n + 1) + 1, A_N12_02 (n + 2) = (x (n + 2) + x (n + 1) - 1) + A_02N_01 (n + 1) + A_N12_02 (n + 1) + 2, and A_NNN_00 (n + 2) = A_0NN_02 (n + 1) + A_NN1_01 (n + 1) + 3. Then for every n ≥ 1, A_N12_02 n = x (n + 1) + x n - 1, A_01N_02 n = x (n + 1) + x n - 1, A_0N2_02 n = x (n + 1) + x n - 1, A_0NN_02 n = x (n + 1) + x n - 1, A_NN2_02 n = x (n + 1) + x n - 1, A_N21_01 n = x (n + 1) - 1, A_02N_01 n = x (n + 1) - 1, A_0NN_01 n = x (n + 1) - 1, A_NN1_01 n = x (n + 1) - 1, and A_NNN_01 n = x (n + 1) - 1; furthermore A_NNN_00 1 = 3 and A_NNN_02 1 = 2; and for every n ≥ 2, A_NNN_00 n = 2 * x n + x (n - 1) + 1 and A_NNN_02 n = 2 * x n + 3.
-/

/-- Exact algorithmic move counts for Cyclic-Colors Tower of Hanoi (arXiv:2612.09902 Lemma 3.6). -/
theorem cyclic_colors_exact_move_counts
    (x : ℕ → ℕ)
    (hx0 : x 0 = 0) (hx1 : x 1 = 1)
    (hxrec : ∀ n, x (n + 2) = 2 * x (n + 1) + 2 * x n)
    (A_N12_02 A_01N_02 A_0N2_02 A_0NN_02 A_NN2_02 : ℕ → ℕ)
    (A_N21_01 A_02N_01 A_0NN_01 A_NN1_01 A_NNN_01 : ℕ → ℕ)
    (A_NNN_02 A_NNN_00 : ℕ → ℕ)
    (h_base_d : A_N12_02 1 = 2 ∧ A_01N_02 1 = 2 ∧ A_0N2_02 1 = 2 ∧ A_0NN_02 1 = 2 ∧ A_NN2_02 1 = 2)
    (h_base_b : A_N21_01 1 = 1 ∧ A_02N_01 1 = 1 ∧ A_0NN_01 1 = 1 ∧ A_NN1_01 1 = 1 ∧ A_NNN_01 1 = 1)
    (h_base_02 : A_NNN_02 1 = 2)
    (h_base_00 : A_NNN_00 1 = 3)
    (h_rec_NNN_01 : ∀ n, A_NNN_01 (n + 2) = A_0NN_02 (n + 1) + A_NN2_02 (n + 1) + 1)
    (h_rec_NNN_02 : ∀ n, A_NNN_02 (n + 2) = A_0NN_01 (n + 1) + A_NN1_01 (n + 1) + 5)
    (h_rec_NN1_01 : ∀ n, A_NN1_01 (n + 2) = A_01N_02 (n + 1) + A_NN2_02 (n + 1) + 1)
    (h_rec_NN2_02 : ∀ n, A_NN2_02 (n + 2) = A_0N2_02 (n + 1) + A_02N_01 (n + 1) + A_NN2_02 (n + 1) + 2)
    (h_rec_0NN_01 : ∀ n, A_0NN_01 (n + 2) = A_0NN_02 (n + 1) + A_N12_02 (n + 1) + 1)
    (h_rec_0NN_02 : ∀ n, A_0NN_02 (n + 2) = A_0NN_02 (n + 1) + A_N21_01 (n + 1) + A_0N2_02 (n + 1) + 2)
    (h_rec_0N2_02 : ∀ n, A_0N2_02 (n + 2) = 2 * A_0N2_02 (n + 1) + (x (n + 2) - 1) + 2)
    (h_rec_02N_01 : ∀ n, A_02N_01 (n + 2) = A_0N2_02 (n + 1) + (x (n + 2) + x (n + 1) - 1) + 1)
    (h_rec_01N_02 : ∀ n, A_01N_02 (n + 2) = A_01N_02 (n + 1) + A_N21_01 (n + 1) + (x (n + 2) + x (n + 1) - 1) + 2)
    (h_rec_N21_01 : ∀ n, A_N21_01 (n + 2) = (x (n + 2) + x (n + 1) - 1) + A_0N2_02 (n + 1) + 1)
    (h_rec_N12_02 : ∀ n, A_N12_02 (n + 2) = (x (n + 2) + x (n + 1) - 1) + A_02N_01 (n + 1) + A_N12_02 (n + 1) + 2)
    (h_rec_NNN_00 : ∀ n, A_NNN_00 (n + 2) = A_0NN_02 (n + 1) + A_NN1_01 (n + 1) + 3) :
    (∀ n, 1 ≤ n →
      A_N12_02 n = x (n + 1) + x n - 1 ∧
      A_01N_02 n = x (n + 1) + x n - 1 ∧
      A_0N2_02 n = x (n + 1) + x n - 1 ∧
      A_0NN_02 n = x (n + 1) + x n - 1 ∧
      A_NN2_02 n = x (n + 1) + x n - 1 ∧
      A_N21_01 n = x (n + 1) - 1 ∧
      A_02N_01 n = x (n + 1) - 1 ∧
      A_0NN_01 n = x (n + 1) - 1 ∧
      A_NN1_01 n = x (n + 1) - 1 ∧
      A_NNN_01 n = x (n + 1) - 1) ∧
    A_NNN_00 1 = 3 ∧
    A_NNN_02 1 = 2 ∧
    (∀ n, 2 ≤ n → A_NNN_00 n = 2 * x n + x (n - 1) + 1) ∧
    (∀ n, 2 ≤ n → A_NNN_02 n = 2 * x n + 3) := by
  have hx_pos : ∀ n, 1 ≤ n → 1 ≤ x n := by
    intro n
    induction' n using Nat.strong_induction_on with n ih
    intro hn
    rcases n with _ | _ | n
    · omega
    · rw [hx1]
    · rw [hxrec n]
      have : 1 ≤ x (n + 1) := ih (n + 1) (by omega) (by omega)
      omega
  have hx2 : x 2 = 2 := by
    have h := hxrec 0
    change x 2 = 2 * x 1 + 2 * x 0 at h
    rw [hx1, hx0] at h
    omega
  have h_main : ∀ n, 1 ≤ n →
      A_N12_02 n = x (n + 1) + x n - 1 ∧
      A_01N_02 n = x (n + 1) + x n - 1 ∧
      A_0N2_02 n = x (n + 1) + x n - 1 ∧
      A_0NN_02 n = x (n + 1) + x n - 1 ∧
      A_NN2_02 n = x (n + 1) + x n - 1 ∧
      A_N21_01 n = x (n + 1) - 1 ∧
      A_02N_01 n = x (n + 1) - 1 ∧
      A_0NN_01 n = x (n + 1) - 1 ∧
      A_NN1_01 n = x (n + 1) - 1 ∧
      A_NNN_01 n = x (n + 1) - 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction' m with m ih
    · rcases h_base_d with ⟨hd1, hd2, hd3, hd4, hd5⟩
      rcases h_base_b with ⟨hb1, hb2, hb3, hb4, hb5⟩
      have hd_val : x 2 + x 1 - 1 = 2 := by rw [hx2, hx1]
      have hb_val : x 2 - 1 = 1 := by rw [hx2]
      refine ⟨by rw [hd1, hd_val], by rw [hd2, hd_val], by rw [hd3, hd_val],
              by rw [hd4, hd_val], by rw [hd5, hd_val], by rw [hb1, hb_val],
              by rw [hb2, hb_val], by rw [hb3, hb_val], by rw [hb4, hb_val],
              by rw [hb5, hb_val]⟩
    · change A_N12_02 (m + 1) = x (m + 2) + x (m + 1) - 1 ∧
             A_01N_02 (m + 1) = x (m + 2) + x (m + 1) - 1 ∧
             A_0N2_02 (m + 1) = x (m + 2) + x (m + 1) - 1 ∧
             A_0NN_02 (m + 1) = x (m + 2) + x (m + 1) - 1 ∧
             A_NN2_02 (m + 1) = x (m + 2) + x (m + 1) - 1 ∧
             A_N21_01 (m + 1) = x (m + 2) - 1 ∧
             A_02N_01 (m + 1) = x (m + 2) - 1 ∧
             A_0NN_01 (m + 1) = x (m + 2) - 1 ∧
             A_NN1_01 (m + 1) = x (m + 2) - 1 ∧
             A_NNN_01 (m + 1) = x (m + 2) - 1 at ih
      rcases ih with ⟨ih_d1, ih_d2, ih_d3, ih_d4, ih_d5,
                      ih_b1, ih_b2, ih_b3, ih_b4, ih_b5⟩
      have hx_m1 : 1 ≤ x (m + 1) := hx_pos (m + 1) (by omega)
      have hx_m2 : 1 ≤ x (m + 2) := hx_pos (m + 2) (by omega)
      have hx := hxrec (m + 1)
      change x (m + 3) = 2 * x (m + 2) + 2 * x (m + 1) at hx
      have r_N12_02 := h_rec_N12_02 m
      have r_01N_02 := h_rec_01N_02 m
      have r_0N2_02 := h_rec_0N2_02 m
      have r_0NN_02 := h_rec_0NN_02 m
      have r_NN2_02 := h_rec_NN2_02 m
      have r_N21_01 := h_rec_N21_01 m
      have r_02N_01 := h_rec_02N_01 m
      have r_0NN_01 := h_rec_0NN_01 m
      have r_NN1_01 := h_rec_NN1_01 m
      have r_NNN_01 := h_rec_NNN_01 m
      change A_N12_02 (m + 2) = x (m + 3) + x (m + 2) - 1 ∧
             A_01N_02 (m + 2) = x (m + 3) + x (m + 2) - 1 ∧
             A_0N2_02 (m + 2) = x (m + 3) + x (m + 2) - 1 ∧
             A_0NN_02 (m + 2) = x (m + 3) + x (m + 2) - 1 ∧
             A_NN2_02 (m + 2) = x (m + 3) + x (m + 2) - 1 ∧
             A_N21_01 (m + 2) = x (m + 3) - 1 ∧
             A_02N_01 (m + 2) = x (m + 3) - 1 ∧
             A_0NN_01 (m + 2) = x (m + 3) - 1 ∧
             A_NN1_01 (m + 2) = x (m + 3) - 1 ∧
             A_NNN_01 (m + 2) = x (m + 3) - 1
      refine ⟨by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨h_main, h_base_00, h_base_02, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm1 : 1 ≤ m + 1 := by omega
    have h_vals := h_main (m + 1) hm1
    have h1 := h_vals.2.2.2.1
    have h2 := h_vals.2.2.2.2.2.2.2.2.1
    change A_0NN_02 (m + 1) = x (m + 2) + x (m + 1) - 1 at h1
    change A_NN1_01 (m + 1) = x (m + 2) - 1 at h2
    have hr := h_rec_NNN_00 m
    have hx_pos2 : 1 ≤ x (m + 2) := hx_pos (m + 2) (by omega)
    have : m + 2 - 1 = m + 1 := by omega
    rw [this]
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm1 : 1 ≤ m + 1 := by omega
    have h_vals := h_main (m + 1) hm1
    have h2 := h_vals.2.2.2.2.2.2.2.2.1
    have h3 := h_vals.2.2.2.2.2.2.2.1
    change A_NN1_01 (m + 1) = x (m + 2) - 1 at h2
    change A_0NN_01 (m + 1) = x (m + 2) - 1 at h3
    have hr := h_rec_NNN_02 m
    have hx_pos2 : 1 ≤ x (m + 2) := hx_pos (m + 2) (by omega)
    omega
