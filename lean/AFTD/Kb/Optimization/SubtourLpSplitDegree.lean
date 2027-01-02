import AFTD.Prelude
import AFTD.Kb.Optimization.TransitionSystem
import AFTD.Kb.Optimization.SplitX

/-!
# subtour_lp_split_degree

Topic: integer_programming   Node: ff9f6b4e787f

Provenance: helper lemma. arXiv:2612.42422 Lemma 4, Step 1

For any transition system T : TransitionSystem x on a point x : Sym2 V → ℝ, each corner c : V × Fin 2 has total degree 2 under the split edge vector split_x T.old_copies, meaning the sum over all c' : V × Fin 2 of split_x T.old_copies s(c, c') equals 2.
-/

theorem subtour_lp_split_degree_old_copies_zero {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V → ℝ) (T : TransitionSystem x) (c c' : V × Fin 2) (h : c.1 = c'.1) :
    T.old_copies s(c, c') = 0 := by
  have hc : c = (c.1, c.2) := Prod.mk.eta.symm
  have hc' : c' = (c.1, c'.2) := by
    rw [← Prod.mk.eta (p := c'), h]
  rw [hc, hc']
  exact T.no_self_vertex c.1 c.2 c'.2

theorem subtour_lp_split_degree_split_x_eq {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V → ℝ) (T : TransitionSystem x) (c c' : V × Fin 2) :
    split_x T.old_copies s(c, c') =
      (if c'.1 = c.1 ∧ c'.2 ≠ c.2 then 1 else 0) + (T.old_copies s(c, c') : ℝ) / 2 := by
  simp only [split_x, Sym2.mk_isDiag_iff, Sym2.map_mk]
  by_cases h1 : c.1 = c'.1
  · have hz : (T.old_copies s(c, c') : ℝ) / 2 = 0 := by
      rw [subtour_lp_split_degree_old_copies_zero x T c c' h1, Nat.cast_zero, zero_div]
    rw [hz, add_zero]
    by_cases h2 : c.2 = c'.2
    · have hc : c = c' := Prod.ext h1 h2
      simp [hc]
    · have hc : ¬ c = c' := by
        intro h
        apply h2
        exact congrArg Prod.snd h
      have h2' : c'.2 ≠ c.2 := Ne.symm h2
      simp [hc, h1.symm, h2']
  · have hc : ¬ c = c' := by
      intro h
      apply h1
      exact congrArg Prod.fst h
    have hnot : ¬ (c'.1 = c.1 ∧ c'.2 ≠ c.2) := by
      intro h
      exact h1 h.1.symm
    simp [hc, h1, hnot]

theorem subtour_lp_split_degree_sum_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (c : V × Fin 2) :
    (∑ c' : V × Fin 2, (if c'.1 = c.1 ∧ c'.2 ≠ c.2 then (1 : ℝ) else 0)) = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ u : V, (∑ j : Fin 2, (if u = c.1 ∧ j ≠ c.2 then (1 : ℝ) else 0)) =
      if u = c.1 then 1 else 0 := by
    intro u
    by_cases hu : u = c.1
    · simp only [hu, if_true, true_and]
      rw [Fin.sum_univ_two]
      generalize hc2 : c.2 = c2
      fin_cases c2 <;> norm_num
    · simp only [hu, if_false, false_and]
      simp
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ c.1 (fun _ => (1 : ℝ))]
  simp

theorem subtour_lp_split_degree_sum_old_copies {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V → ℝ) (T : TransitionSystem x) (c : V × Fin 2) :
    (∑ c' : V × Fin 2, (T.old_copies s(c, c') : ℝ) / 2) = 1 := by
  rw [← Finset.sum_div]
  rw [Fintype.sum_prod_type]
  have hc : c = (c.1, c.2) := Prod.mk.eta.symm
  conv_lhs =>
    arg 1; arg 2; ext u; arg 2; ext j
    rw [hc]
  norm_cast
  rw [T.corner_degree c.1 c.2]
  norm_num

/-- Each corner in V × Fin 2 has total degree 2 under the split vector x̂. -/
theorem subtour_lp_split_degree {V : Type*} [Fintype V] [DecidableEq V]
    (x : Sym2 V → ℝ) (T : TransitionSystem x) (c : V × Fin 2) :
    (∑ c' : V × Fin 2, split_x T.old_copies s(c, c')) = 2 := by
  have h_split : ∀ c', split_x T.old_copies s(c, c') =
      (if c'.1 = c.1 ∧ c'.2 ≠ c.2 then 1 else 0) + (T.old_copies s(c, c') : ℝ) / 2 :=
    subtour_lp_split_degree_split_x_eq x T c
  simp_rw [h_split]
  rw [Finset.sum_add_distrib]
  rw [subtour_lp_split_degree_sum_indicator c]
  rw [subtour_lp_split_degree_sum_old_copies x T c]
  norm_num
