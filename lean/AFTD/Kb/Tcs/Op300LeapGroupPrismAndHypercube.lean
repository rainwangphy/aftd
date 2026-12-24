import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphPrism
import AFTD.Kb.Tcs.SimpleGraphHypercube
import AFTD.Kb.Tcs.SimpleGraphLeapGroup
import AFTD.Kb.Tcs.SimpleGraphHypercubeCoordinateFlip
import AFTD.Kb.Tcs.SimpleGraphPrismOddLeapGroupEqTop
import AFTD.Kb.Tcs.SimpleGraphIsHop
import AFTD.Kb.Tcs.SimpleGraphLeapGroupWalkSwapOfInvolutiveHop
import AFTD.Kb.Tcs.SimpleGraphLeapGroupTwoColorsOfInvolutiveHop
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op_300_leap_group_prism_and_hypercube

Topic: graphs   Node: 31402b071bfb

Provenance: formalization of a published result. Source: arXiv:2610.18463 Question 5.4 poses the question. Prior public solution, Leap groups of prisms and hypercubes, 2026-11-27, https://the-omega-institute.github.io/trureturing-mdbook/Problems/schachner-udell-2026-question-5-4.html . This statement gives equality for odd prisms and the orders for both bipartite families. The Lean proof here was written from the IN-2648 argument using a single involutive hop preserving adjacency.

Open Problem OP-300: For each odd integer n ≥ 3, the leap group of the prism graph P₁ □ C_n is the full symmetric group on its 2n vertices; for each even integer n ≥ 3, the leap group of P₁ □ C_n has order 2 * (n!)²; and for each integer n ≥ 1, the leap group of the hypercube graph Q_n has order 2 * ((2^(n-1))!)².
-/

namespace LeapCube2648

variable {n : ℕ}

theorem adj (x y : Fin n → Bool) :
    (simple_graph_hypercube n).Adj x y ↔ ∃! i : Fin n, x i ≠ y i := by
  rw [simple_graph_hypercube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · obtain ⟨i,hi,hu⟩ := h
      exact ⟨i,hi.symm,fun j hj => hu j hj.symm⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    obtain ⟨i,hi,_⟩ := h
    exact fun H => hi (congrFun H i)

theorem conn (n : ℕ) : (simple_graph_hypercube n).Preconnected := by
  have step : ∀ s : Finset (Fin n), ∀ x y : Fin n → Bool, (∀ i ∉ s, x i = y i) →
      (simple_graph_hypercube n).Reachable x y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y h
      have he : x = y := funext fun i => h i (by simp)
      subst y
      exact SimpleGraph.Reachable.refl x
    | @insert i s hi ih =>
      intro x y h
      by_cases hxy : x i = y i
      · apply ih
        intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hxy
        · exact h j (by simp [he,hj])
      let z := Function.update x i (y i)
      have hstep : (simple_graph_hypercube n).Adj x z := by
        apply (adj x z).mpr
        refine ⟨i, by simpa [z] using hxy, ?_⟩
        intro j hj
        by_contra hji
        exact hj (Function.update_of_ne hji _ _).symm
      apply hstep.reachable.trans
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        simp [z]
      · exact (Function.update_of_ne he _ _).trans (h j (by simp [he,hj]))
  exact fun x y => step Finset.univ x y (by simp)

theorem color (n : ℕ) : Nonempty ((simple_graph_hypercube n).Coloring Bool) := by
  let wt := fun (x : Fin n → Bool) => ∑ i, (x i).toNat
  refine ⟨SimpleGraph.Coloring.mk (fun x => decide (wt x % 2 = 0)) ?_⟩
  intro x y h
  obtain ⟨i,hi,hu⟩ := (adj x y).mp h
  have sum : ∑ j ∈ Finset.univ.erase i, (x j).toNat =
      ∑ j ∈ Finset.univ.erase i, (y j).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    have he : x j = y j := by
      by_contra hne
      exact (Finset.mem_erase.mp hj).1 (hu j hne)
    rw [he]
  have sx : wt x = (∑ j ∈ Finset.univ.erase i, (x j).toNat) + (x i).toNat :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have sy : wt y = (∑ j ∈ Finset.univ.erase i, (y j).toNat) + (y i).toNat :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [sx, sy, sum]
  intro eq
  have hh := Bool.eq_iff_iff.mp eq
  simp only [decide_eq_true_eq] at hh
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi hh <;> omega

theorem flip (i : Fin n) :
    ∃ t : Equiv.Perm (Fin n → Bool), simple_graph_is_hop (simple_graph_hypercube n) t ∧
      Function.Involutive t ∧
      ∀ x y, (simple_graph_hypercube n).Adj x y → (simple_graph_hypercube n).Adj (t x) (t y) := by
  let t := simple_graph_hypercube_coordinate_flip n i
  have app : ∀ x j, t x j = if j = i then !(x j) else x j := by
    intro x j
    change Function.update x i (!(x i)) j = _
    by_cases h : j = i <;> simp [h, Function.update]
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x
    apply (adj _ _).mpr
    refine ⟨i, by simp [app], ?_⟩
    intro j hj
    by_contra he
    simp [app, he] at hj
  · intro x
    funext j
    by_cases h : j = i <;> simp [app,h]
  · intro x y h
    rw [adj] at h ⊢
    have eq : ∀ j, t x j ≠ t y j ↔ x j ≠ y j := by
      intro j
      by_cases h : j = i <;> simp [app, h]
    simpa only [eq] using h

end LeapCube2648

/-- Open Problem OP-300: leap groups of prism graphs and hypercube graphs. -/
theorem op_300_leap_group_prism_and_hypercube :
    (∀ n : ℕ, 3 ≤ n → Odd n → simple_graph_leap_group (simple_graph_prism n) = ⊤) ∧
    (∀ n : ℕ, 3 ≤ n → Even n → Nat.card (simple_graph_leap_group (simple_graph_prism n)) = 2 * (n.factorial) ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.card (simple_graph_leap_group (simple_graph_hypercube n)) = 2 * ((2 ^ (n - 1)).factorial) ^ 2) := by
  refine ⟨simple_graph_prism_odd_leap_group_eq_top, ?_, ?_⟩
  · intro n hn he
    let : NeZero n := ⟨by omega⟩
    obtain ⟨hc,t,ht,hi,ha⟩ := LeapPrism2648.structure_prism n
    obtain ⟨c⟩ := LeapPrism2648.even_color n he
    exact (simple_graph_leap_group_two_colors_of_involutive_hop _ hc t ht hi ha c n
      (by simp)).2
  · intro n hn
    obtain ⟨c⟩ := LeapCube2648.color n
    obtain ⟨t,ht,hi,ha⟩ := LeapCube2648.flip (n := n) ⟨0,hn⟩
    have size : Fintype.card (Fin n → Bool) = 2 * 2 ^ (n-1) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm, ← pow_succ,
        Nat.sub_add_cancel hn]
    exact (simple_graph_leap_group_two_colors_of_involutive_hop _
      (LeapCube2648.conn n) t ht hi ha c _ size).2
