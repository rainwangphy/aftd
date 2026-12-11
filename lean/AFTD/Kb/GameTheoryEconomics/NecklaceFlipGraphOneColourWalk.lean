import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipGraphWalk
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipGraphWalkRefl
import AFTD.Kb.GameTheoryEconomics.NecklaceFairBisection
import AFTD.Kb.GameTheoryEconomics.TwoColorNecklaceCutCount
import AFTD.Kb.GameTheoryEconomics.TwoColorNecklaceComplement
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipAdjacent

/-!
# necklace_flip_graph_one_colour_walk

Topic: fair_division   Node: 83c24fffca3d

Provenance: formalization of a published result. Source: arXiv:2612.09956 (Fair splitting of necklaces with valued beads), Corollary 4.2 (its proof gives a flipping sequence of bisections with at most two cuts for a necklace with one colour); the Lean states the consequence that the flip graph G_2(N) contains a walk from a fair bisection to its complement, which is the case k = 1 of Conjecture 4.13.

Let m be a natural number and c : Fin (2 * m) → Fin 1 a necklace of 2m beads that all have the same colour. Then there is a bisection B : Fin (2 * m) → Bool with necklace_flip_graph_walk c 2 B (two_color_necklace_complement B): B is a fair bisection with at most 2 cuts and its beadwise complement is reached from B by flips, through fair bisections with at most 2 cuts.
-/

theorem in1836_cut_le_two {n : ℕ} (a b : ℕ) :
    two_color_necklace_cut_count (fun i : Fin n => decide (a ≤ i.val ∧ i.val < b)) ≤ 2 := by
  cases n with
  | zero => simp [two_color_necklace_cut_count]
  | succ k =>
    simp only [two_color_necklace_cut_count]
    calc _ ≤ (({a, b} : Finset ℕ)).card := by
          apply Finset.card_le_card_of_injOn (fun i : Fin k => i.val + 1)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
              Fin.val_succ, ne_eq, decide_eq_decide] at hi
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
            by_contra hcon
            apply hi
            constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
          · intro x _ y _ h
            exact Fin.ext (by simpa using h)
      _ ≤ 2 := Finset.card_le_two

theorem in1836_window_card (m t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun i : Fin (2 * m) => t ≤ i.val ∧ i.val < t + m)).card = m := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if t ≤ i ∧ i < t + m then 1 else 0),
    ← Finset.card_filter]
  have : (Finset.range (2 * m)).filter (fun i => t ≤ i ∧ i < t + m) = Finset.Ico t (t + m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this]
  simp

theorem in1836_window_fair (m t : ℕ) (ht : t ≤ m) (c : Fin (2 * m) → Fin 1) :
    necklace_fair_bisection c (fun i : Fin (2 * m) => decide (t ≤ i.val ∧ i.val < t + m)) := by
  intro j
  have h1 : (Finset.univ.filter (fun i : Fin (2 * m) => c i = j ∧
      decide (t ≤ i.val ∧ i.val < t + m) = true)) =
      Finset.univ.filter (fun i : Fin (2 * m) => t ≤ i.val ∧ i.val < t + m) := by
    ext i
    simp [Subsingleton.elim (c i) j]
  have h2 : (Finset.univ.filter (fun i : Fin (2 * m) => c i = j)) = Finset.univ := by
    ext i
    simp [Subsingleton.elim (c i) j]
  rw [h1, h2, in1836_window_card m t ht]
  simp

theorem in1836_window_step (m t : ℕ) (ht : t < m) (c : Fin (2 * m) → Fin 1) :
    necklace_flip_adjacent c (fun i : Fin (2 * m) => decide (t ≤ i.val ∧ i.val < t + m))
      (fun i : Fin (2 * m) => decide (t + 1 ≤ i.val ∧ i.val < t + 1 + m)) := by
  refine ⟨⟨t, by omega⟩, ⟨t + m, by omega⟩, ?_, Subsingleton.elim _ _, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · simp
    omega
  · simp
  · simp
    omega
  · intro l hl1 hl2
    have h1 : l.val ≠ t := fun h => hl1 (Fin.ext h)
    have h2 : l.val ≠ t + m := fun h => hl2 (Fin.ext h)
    simp only [decide_eq_decide]
    omega

theorem necklace_flip_graph_one_colour_walk (m : ℕ) (c : Fin (2 * m) → Fin 1) :
    ∃ B : Fin (2 * m) → Bool, necklace_flip_graph_walk c 2 B (two_color_necklace_complement B) := by
  refine ⟨fun i : Fin (2 * m) => decide (0 ≤ i.val ∧ i.val < 0 + m), ?_⟩
  have key : ∀ t, t ≤ m → necklace_flip_graph_walk c 2
      (fun i : Fin (2 * m) => decide (0 ≤ i.val ∧ i.val < 0 + m))
      (fun i : Fin (2 * m) => decide (t ≤ i.val ∧ i.val < t + m)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨⟨in1836_window_fair m 0 (Nat.zero_le _) c, in1836_cut_le_two 0 (0 + m)⟩, Relation.ReflTransGen.refl⟩
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      exact ⟨h.1, h.2.tail ⟨in1836_window_step m t (by omega) c, in1836_window_fair m (t + 1) ht c,
        in1836_cut_le_two (t + 1) (t + 1 + m)⟩⟩
  have hc : two_color_necklace_complement (fun i : Fin (2 * m) => decide (0 ≤ i.val ∧ i.val < 0 + m)) =
      (fun i : Fin (2 * m) => decide (m ≤ i.val ∧ i.val < m + m)) := by
    funext i
    have := i.isLt
    simp only [two_color_necklace_complement]
    by_cases h : i.val < m
    · simp [h]
    · simp [h]; omega
  rw [hc]
  exact key m (le_refl _)
