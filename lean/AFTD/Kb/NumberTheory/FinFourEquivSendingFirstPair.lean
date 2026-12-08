import AFTD.Prelude

/-!
# fin_four_equiv_sending_first_pair

Topic: elementary_number_theory   Node: 9472df2cf2ce

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

A permutation of four labels can send the first two labels to any prescribed distinct pair.
-/

theorem fin_four_equiv_sending_first_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 4), e 0=i ∧ e 1=j := by
  classical
  let s := Equiv.swap (0 : Fin 4) i
  have hs : s 0 = i := by simp [s]
  have hne : (0 : Fin 4) ≠ s.symm j := by
    intro h
    have he := congrArg s h
    simp only [Equiv.apply_symm_apply,hs] at he
    exact hij he
  refine ⟨(Equiv.swap (1 : Fin 4) (s.symm j)).trans s,?_,?_⟩
  · change s (Equiv.swap (1 : Fin 4) (s.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne,hs]
  · simp
