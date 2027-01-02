import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteHiddenIntervalDimension
import AFTD.Kb.Tcs.BipartiteHiddenDimension
import AFTD.Kb.Tcs.BipartitePosetLe
import AFTD.Kb.Tcs.IntervalDimension
import AFTD.Kb.Tcs.PosetDimension
import AFTD.Kb.Tcs.IsIntervalOrder
import AFTD.Kb.Tcs.IsIntervalRealizer
import AFTD.Kb.Tcs.IsPosetRealizer
import AFTD.Kb.Tcs.BipartiteSubgraphPosetDimensionPowLowerBound

/-!
# bipartite_hidden_interval_dimension_le_hidden_dimension

Topic: combinatorics   Node: 3cc7c7435815

Provenance: formalization of a published result. Source: scout/2612-49318-poset-dimension-characterizes-bounded-expansion.md:420

For any finite bipartite graph G with parts A and B, the hidden interval dimension of G with respect to (A, B) is at most its hidden poset dimension.
-/

lemma bipartite_hidden_interval_dimension_le_hidden_dimension_lin_interval {α : Type*} (L : LinearOrder α) :
    @is_interval_order α L.toPartialOrder := by
  intro x y z w hxy hzw
  have hxy' : @LT.lt α L.toLT x y := hxy
  have hzw' : @LT.lt α L.toLT z w := hzw
  rcases @lt_or_ge α L x w with hxw | hwx
  · exact Or.inl hxw
  · right
    have : @LE.le α L.toLE w x := hwx
    have : @LE.le α L.toLE x y := @le_of_lt α L.toPreorder x y hxy'
    have hwy : @LE.le α L.toLE w y := @le_trans α L.toPreorder w x y hwx this
    exact @lt_of_lt_of_le α L.toPreorder z w y hzw' hwy

lemma bipartite_hidden_interval_dimension_le_hidden_dimension_le_of_realizer {α : Type*} (r : α → α → Prop)
    {d : ℕ} (R : Fin d → LinearOrder α) (hR : is_poset_realizer r R) :
    interval_dimension r ≤ d := by
  have hint : is_interval_realizer r (fun i => (R i).toPartialOrder) := by
    refine ⟨fun i => bipartite_hidden_interval_dimension_le_hidden_dimension_lin_interval (R i), fun x y => hR x y⟩
  have hmem : d ∈ {n : ℕ | ∃ R' : Fin n → PartialOrder α, is_interval_realizer r R'} :=
    ⟨fun i => (R i).toPartialOrder, hint⟩
  exact Nat.sInf_le hmem

theorem bipartite_hidden_interval_dimension_le_hidden_dimension_interval_le_poset {α : Type*} [Fintype α] (r : α → α → Prop) :
    interval_dimension r ≤ poset_dimension r := by
  classical
  by_cases hS : ∃ d : ℕ, ∃ R : Fin d → LinearOrder α, is_poset_realizer r R
  · obtain ⟨d, R, hR⟩ := hS
    have hmem : poset_dimension r ∈ {d | ∃ R : Fin d → LinearOrder α, is_poset_realizer r R} :=
      Nat.sInf_mem ⟨d, R, hR⟩
    obtain ⟨R', hR'⟩ := hmem
    exact bipartite_hidden_interval_dimension_le_hidden_dimension_le_of_realizer r R' hR'
  · have hposet : poset_dimension r = 0 := by
      change sInf {d | ∃ R : Fin d → LinearOrder α, is_poset_realizer r R} = 0
      have : {d | ∃ R : Fin d → LinearOrder α, is_poset_realizer r R} = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨R, hR⟩
        exact hS ⟨d, R, hR⟩
      rw [this, Nat.sInf_empty]
    rw [hposet]
    by_cases hT : ∃ d : ℕ, ∃ R : Fin d → PartialOrder α, is_interval_realizer r R
    · obtain ⟨d, R, hR⟩ := hT
      by_cases hd : d = 0
      · subst hd
        have h0 : is_poset_realizer r (fun (i : Fin 0) => i.elim0) := by
          intro x y
          rw [hR.2]
          simp
        exact False.elim (hS ⟨0, fun i => i.elim0, h0⟩)
      · have h_pos : 0 < d := Nat.pos_of_ne_zero hd
        let i0 : Fin d := ⟨0, h_pos⟩
        have hpo : IsPartialOrder α r := {
          refl := fun x => by rw [hR.2]; intro i; exact (R i).le_refl x
          trans := fun x y z hxy hyz => by
            rw [hR.2] at hxy hyz ⊢
            intro i
            exact (R i).le_trans _ _ _ (hxy i) (hyz i)
          antisymm := fun x y hxy hyx => by
            rw [hR.2] at hxy hyx
            exact (R i0).le_antisymm _ _ (hxy i0) (hyx i0)
        }
        obtain ⟨R_poset, hR_poset⟩ := bspd_hexists_realizer_of_poset_dimension
          (Fintype.card α) rfl hpo
        exact False.elim (hS ⟨_, R_poset, hR_poset⟩)
    · have hint : interval_dimension r = 0 := by
        change sInf {d | ∃ R : Fin d → PartialOrder α, is_interval_realizer r R} = 0
        have : {d | ∃ R : Fin d → PartialOrder α, is_interval_realizer r R} = ∅ := by
          ext d
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ⟨R, hR⟩
          exact hT ⟨d, R, hR⟩
        rw [this, Nat.sInf_empty]
      rw [hint]

/-- The hidden interval dimension of a bipartite graph is at most its hidden poset dimension. -/
theorem bipartite_hidden_interval_dimension_le_hidden_dimension
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V) :
    bipartite_hidden_interval_dimension G A B ≤ bipartite_hidden_dimension G A B := by
  classical
  unfold bipartite_hidden_interval_dimension bipartite_hidden_dimension
  apply Finset.sup_mono_fun
  intro H _
  exact bipartite_hidden_interval_dimension_le_hidden_dimension_interval_le_poset (bipartite_poset_le H.1 A B)
