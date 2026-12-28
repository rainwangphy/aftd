import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourNoSurrogate

/-!
# ef1_four_no_pair_surrogate

Topic: fair_division   Node: 26ec88ba0d5a

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. The five-item cyclic obstruction of ef1_four_no_surrogate already prevents replacing just two rankings by copies of one while preserving feasible partitions. This is an immediate corollary.

There is a profile v of three arbitrary real-valued observers on subsets of five items such that, for every two real-valued set functions u and w on the five items, there exists a partition A into four indexed bundles, possibly empty, that permits a seating for the observers u, u, w in that order and permits no seating for v. Each item belongs to exactly one indexed bundle. A seating injects the three observers into the slots and each observer values its own bundle at least as highly as every rival, including the spare, either directly or after erasing one item from the union of the two bundles from both. The deletion can depend on the observer and rival.
-/

theorem ef1_four_no_pair_surrogate_three_seats_exist (r : ℕ → ℝ) :
    ∃ (t : Fin 8) (i j k : EfSurrogate.Slot), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      EfSurrogate.rest r t i ∧ EfSurrogate.rest r t j ∧ EfSurrogate.rest r t k := by
  by_contra h
  exact EfSurrogate.contradiction_for ⟨r, fun t i j k hij hik hjk h1 h2 h3 =>
    h ⟨t, i, j, k, hij, hik, hjk, h1, h2, h3⟩⟩

theorem ef1_four_no_pair_surrogate_rest_exists (r : ℕ → ℝ) (t : Fin 8) :
    ∃ s : EfSurrogate.Slot, EfSurrogate.rest r t s := by
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image (fun j : EfSurrogate.Slot => r (EfSurrogate.boards t j)) Finset.univ_nonempty
  use s
  intro j hj
  have := hs j (Finset.mem_univ j)
  exact lt_irrefl _ (lt_of_lt_of_le hj.1 this)

theorem ef1_four_no_pair_surrogate_select_pair {t : Fin 8} {r : ℕ → ℝ} {i j k c : EfSurrogate.Slot}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : EfSurrogate.rest r t i) (hj : EfSurrogate.rest r t j) (hk : EfSurrogate.rest r t k) :
    ∃ a b : EfSurrogate.Slot, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ EfSurrogate.rest r t a ∧ EfSurrogate.rest r t b := by
  by_cases hic : i = c
  · subst hic
    exact ⟨j, k, hjk, hij.symm, hik.symm, hj, hk⟩
  · by_cases hjc : j = c
    · subst hjc
      exact ⟨i, k, hik, hic, hjk.symm, hi, hk⟩
    · exact ⟨i, j, hij, hic, hjc, hi, hj⟩

open EfSurrogate in
theorem ef1_four_no_pair_surrogate :
    ∃ v : Profile, ∀ u w : Bag → ℝ, ∃ A : Slot → Bag, (∀ g, ∃! s, g ∈ A s) ∧
      seats (fun i => if i = 2 then w else u) A ∧ ¬ seats v A := by
  refine ⟨rows, fun u w => ?_⟩
  obtain ⟨t, i, j, k, hij, hik, hjk, hi, hj, hk⟩ := ef1_four_no_pair_surrogate_three_seats_exist (u ∘ bag)
  obtain ⟨c, hc⟩ := ef1_four_no_pair_surrogate_rest_exists (w ∘ bag) t
  obtain ⟨a, b, hab, hac, hbc, ha, hb⟩ := ef1_four_no_pair_surrogate_select_pair hij hik hjk hi hj hk (c := c)
  refine ⟨board t, cover t, ?_, no_seats t⟩
  let f : Agent → Slot := ![a, b, c]
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> grind
  refine ⟨f, inj, fun i j => ?_⟩
  fin_cases i
  · dsimp [f]
    exact success u _ _ (bound _ _) (bound _ _) (ha j)
  · dsimp [f]
    exact success u _ _ (bound _ _) (bound _ _) (hb j)
  · dsimp [f]
    exact success w _ _ (bound _ _) (bound _ _) (hc j)
