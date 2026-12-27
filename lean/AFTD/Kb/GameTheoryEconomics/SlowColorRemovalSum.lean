import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.SlowColorIndependentLayer

/-!
# slow_color_removal_sum

Topic: combinatorial_games   Node: a04088c541a9

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

The drop in ordinary cost on deleting a set X from an induced subset of W is at most the sum over X of one plus the number of neighbors in W.
-/

open Finset in
theorem slow_color_removal_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (X : Finset V) :
    ∀ (T : Finset V), T ⊆ W →
    ∀ (n l : ℕ) (ht : T.card ≤ n) (hu : (T \ X).card ≤ l),
    sumColorCost.aux G n T ht ≤ sumColorCost.aux G l (T \ X) hu +
      ∑ x ∈ X, (1+(W.filter (G.Adj x)).card) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    intro T _ n l ht hu
    simp only [sum_empty,add_zero]
    exact slow_color_aux_mono G _ _ _ _ (by simp) ht hu
  | @insert a X ax ih =>
    intro T sub n l ht hu
    let D := W.filter (G.Adj a)
    have dj : Disjoint ({a} : Finset V) D := by simp [D]
    have lim : ∀ x ∈ ({a} : Finset V), (D.filter fun y => G.Adj y x).card ≤ D.card :=
      fun _ _ => card_le_card (filter_subset _ _)
    have cover : ∀ x ∈ ({a} : Finset V), ∀ y ∈ T, G.Adj y x → y ∈ D := by
      intro x hx y hy ad
      rw [mem_singleton.mp hx] at ad
      exact mem_filter.mpr ⟨sub hy,ad.symm⟩
    have b := slow_color_independent_layer G {a} D D.card 1 (by decide)
      (by simp [SimpleGraph.IsIndepSet]) dj lim n T ht cover (T \ {a}).card le_rfl
    have one : (T ∩ {a}).card ≤ 1 := by
      simpa using card_le_card (inter_subset_right (s₁ := T) (s₂ := {a}))
    have c : sumColorCost.aux G n T ht ≤
        sumColorCost.aux G (T \ {a}).card (T \ {a}) le_rfl + (1+D.card) := by
      have bound := Nat.mul_le_mul_left (1+D.card) one
      simp only [one_mul,Nat.sub_self,zero_mul,add_zero] at b
      omega
    have eq : (T \ {a}) \ X = T \ insert a X := by
      ext x; simp; tauto
    have hu' : ((T \ {a}) \ X).card ≤ l := by rwa [eq]
    have f := ih (T \ {a}) (sdiff_subset.trans sub) _ l le_rfl hu'
    simp only [eq] at f
    rw [sum_insert ax]
    change _ ≤ _ + ((1+D.card) + _)
    omega
