import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_forest_transform_data

Topic: combinatorics   Node: 84732fd94a4f

Provenance: helper lemma. For OP-3598, arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7, on repeated substitution with fixed background forests.

The transform of an induced forest U at positive z has full degree |U|, values 1 and (1+z)^|U| at 0 and 1, is positive on [0,1] and is strictly increasing there when U is nonempty.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

theorem bonsai_forest_transform_data {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (U : Finset (Fin n)) {z : ℝ} (hz : 0 < z) :
    let P := bonsai_forest_transform A U z
    P.natDegree = U.card ∧ P.eval 0 = 1 ∧ P.eval 1 = (1+z)^U.card ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < P.eval x) ∧
    (U.Nonempty → StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1)) := by
  classical
  let g (S : Finset (Fin n)) := (U.filter fun x => ∃ y ∈ S, A x y).card
  have eq : g U = U.card := congrArg Finset.card
    (Finset.filter_true_of_mem fun x hx => ⟨x,hx,hA.1 x⟩)
  have e : g ∅ = 0 := by simp [g]
  have a (S : Finset (Fin n)) (hs : S ∈ U.powerset) : S.card ≤ g S := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hs hx,x,hx,hA.1 _⟩
  have u : U ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  have m : ∅ ∈ U.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  change let P := ∑ S ∈ U.powerset, C (z^S.card) * X^(g S)
         P.natDegree = _ ∧ P.eval 0 = 1 ∧ P.eval 1 = _ ∧
           (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < P.eval x) ∧
           (U.Nonempty → StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_sum_le_of_forall_le
      intro S _
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (Finset.card_filter_le _ _))
    rw [finsetSum_coeff]
    apply ne_of_gt
    refine Finset.sum_pos' ?_ ⟨U,u,?_⟩
    · intro S _
      rw [coeff_C_mul_X_pow]
      split <;> positivity
    rw [coeff_C_mul_X_pow,eq,if_pos rfl]; positivity
  · rw [eval_finsetSum,Finset.sum_eq_single_of_mem ∅ m]
    · simp [e]
    intro S hs ne
    have h : 0 < g S := lt_of_lt_of_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)) (a S hs)
    simp [h.ne']
  · rw [eval_finsetSum]
    simpa using (Finset.prod_one_add (f := fun _ : Fin n => z) U).symm
  · intro x hx
    have hx0 := hx.1
    rw [eval_finsetSum]
    refine Finset.sum_pos' ?_ ⟨∅,m,by simp [e]⟩
    intro S _
    rw [eval_mul,eval_C,eval_pow,eval_X]; positivity
  intro ne x hx y hy lt
  simp only [eval_finsetSum]
  refine Finset.sum_lt_sum ?_ ⟨U,u,?_⟩
  · intro S _
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 lt.le _) (by positivity)
  simp only [eval_mul,eval_C,eval_pow,eval_X,eq]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt hx.1 (Finset.card_pos.mpr ne).ne') (by positivity)
