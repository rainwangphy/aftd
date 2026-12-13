import AFTD.Prelude

/-!
# transition_recourse_exists

Topic: approximation   Node: 4fcdf00916a0

Provenance: helper lemma. arXiv:2612.11343 Theorem C.1

For any two label sequences C, C' : Fin (T + 1) → L over T update steps, if C 0 = C' 0 and C (Fin.last T) ≠ C' (Fin.last T), then there exists some step t : Fin T at which at least one of C or C' changes its value: C t ≠ C (t + 1) or C' t ≠ C' (t + 1).
-/

/-- Transition between equal and unequal labels forces at least one label change. -/
lemma transition_recourse_exists {L : Type*} {T : ℕ} (C : Fin (T + 1) → L) (C' : Fin (T + 1) → L)
    (h_eq : C 0 = C' 0) (h_ne : C (Fin.last T) ≠ C' (Fin.last T)) :
    ∃ t : Fin T, C t.castSucc ≠ C t.succ ∨ C' t.castSucc ≠ C' t.succ := by
  by_contra! h
  have h_const (f : Fin (T + 1) → L) (hf : ∀ t : Fin T, f t.castSucc = f t.succ) (i : Fin (T + 1)) :
      f i = f 0 := by
    refine Fin.inductionOn i rfl ?_
    intro t ht
    rw [← hf t, ht]
  have eq1 := h_const C (fun t => (h t).1) (Fin.last T)
  have eq2 := h_const C' (fun t => (h t).2) (Fin.last T)
  exact h_ne (eq1.trans (h_eq.trans eq2.symm))
