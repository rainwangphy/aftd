import AFTD.Prelude

/-!
# kneser_overlap_step_swap

Topic: combinatorics   Node: 5799ed30fcfa

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

For each object of a finite set S, precisely u of the m positions starting at t have a specified property. If for every such position i the objects having the property at i alone among i,t inject into those having it at t alone, then m times the count at t is at least |S|u.
-/

open Finset in
theorem kneser_overlap_step_swap {Ω : Type*} (S : Finset Ω) (up : Ω → ℕ → Prop)
    [∀ w j, Decidable (up w j)] (t m u : ℕ)
    (counts : ∀ w ∈ S, ((range m).filter fun j => up w (t+j)).card = u)
    (swap : ∀ j < m, ∃ f : Ω → Ω,
      Set.InjOn f ↑(S.filter fun w => up w (t+j) ∧ ¬up w t) ∧
      ∀ w ∈ S, up w (t+j) → ¬up w t → f w ∈ S ∧ up (f w) t ∧ ¬up (f w) (t+j)) :
    S.card * u ≤ m * (S.filter fun w => up w t).card := by
  have part (i l : ℕ) :
      (S.filter fun w => up w i ∧ up w l).card +
      (S.filter fun w => up w i ∧ ¬ up w l).card =
      (S.filter fun w => up w i).card := by
    simpa only [filter_filter] using
      (card_filter_add_card_filter_not (s := S.filter fun w => up w i) (fun w => up w l))
  have pos (j : ℕ) (hj : j ∈ range m) :
      (S.filter fun w => up w (t+j)).card ≤ (S.filter fun w => up w t).card := by
    obtain ⟨f, inj, hf⟩ := swap j (mem_range.mp hj)
    have eq : (S.filter fun w => up w (t+j) ∧ up w t) =
        (S.filter fun w => up w t ∧ up w (t+j)) := by
      ext w
      simp only [mem_filter, and_comm, and_assoc]
    rw [← part (t+j) t, ← part t (t+j), eq]
    refine Nat.add_le_add_left (card_le_card_of_injOn f ?_ inj) _
    intro w hw
    obtain ⟨hw, hjw, htw⟩ := mem_filter.mp hw
    exact mem_filter.mpr (hf w hw hjw htw)
  calc
    S.card * u = ∑ w ∈ S, ∑ j ∈ range m, if up w (t+j) then (1 : ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id]
      rw [sum_const_nat counts]
    _ = ∑ j ∈ range m, (S.filter fun w => up w (t+j)).card := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ _j ∈ range m, (S.filter fun w => up w t).card := sum_le_sum pos
    _ = m * (S.filter fun w => up w t).card := by
      rw [sum_const, card_range, smul_eq_mul]
