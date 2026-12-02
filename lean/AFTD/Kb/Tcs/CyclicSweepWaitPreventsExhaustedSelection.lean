import AFTD.Prelude

/-!
# cyclic_sweep_wait_prevents_exhausted_selection

Topic: graphs   Node: eb3a933a32c0

Provenance: helper lemma. Odd-offset collision-profile step for Conjecture 4.5 in arXiv:2611.06275.

A label starting at progress one and advancing by at most one in each of m rounds cannot be selected after its m-step budget is exhausted if it skips at least one of those rounds.
-/

theorem cyclic_sweep_wait_prevents_exhausted_selection (m : ℕ) (hm : 1 ≤ m)
    (r : ℕ→ℕ) (advance : ℕ→Bool) (start : r 0=1)
    (step : ∀ j, j < m → r (j+1)=r j+(if advance j then 1 else 0))
    (wait : ∃ j, j < m ∧ advance j=false) :
    ∀ j, j < m → advance j=true → r j < m := by
  have upper (q : ℕ) (hq : q ≤ m) : r q ≤ 1+q := by
    induction q with
    | zero => simpa [start]
    | succ q ih =>
      rw [step q (by omega)]
      have prev := ih (by omega)
      split <;> omega
  have deficit (q : ℕ) (hq : q ≤ m) (miss : ∃ j, j < q ∧ advance j=false) : r q ≤ q := by
    induction q with
    | zero => obtain ⟨j,hj,_⟩ := miss; omega
    | succ q ih =>
      obtain ⟨j,hj,skip⟩ := miss
      rw [step q (by omega)]
      by_cases same : j=q
      · subst j
        simp only [skip, Bool.false_eq_true, if_false, add_zero]
        have prev := upper q (by omega)
        omega
      · have prev := ih (by omega) ⟨j,by omega,skip⟩
        split <;> omega
  intro j hj used
  have up := upper j (by omega)
  by_contra! no
  have last : j+1=m := by omega
  obtain ⟨q,hq,skip⟩ := wait
  by_cases eq : q=j
  · subst q; simp [used] at skip
  · have low := deficit j (by omega) ⟨q,by omega,skip⟩
    omega
