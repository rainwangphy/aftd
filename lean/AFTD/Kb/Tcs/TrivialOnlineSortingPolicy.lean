import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedOnlineSortingPolicy

/-!
# trivial_online_sorting_policy

Topic: online_algorithms   Node: 40e5eaa864ca

Provenance: original. Related work: folklore

Given natural numbers n and m with n ≤ m, trivial_online_sorting_policy n m hnm constructs a RandomizedOnlineSortingPolicy n m on sample space Unit with probability 1 whose placement function maps arrival t : Fin n unconditionally to cell t : Fin m.
-/

/-- Sanity lemma: the trivial deterministic policy placing item t into cell t is a valid policy whenever n ≤ m. -/
def trivial_online_sorting_policy (n m : ℕ) (hnm : n ≤ m) : RandomizedOnlineSortingPolicy n m where
  Ω := Unit
  instFintype := inferInstance
  prob := fun _ => 1
  prob_nonneg := fun _ => by positivity
  prob_sum := by simp
  placement := fun _ _ t => ⟨t.val, by omega⟩
  injective := by
    intro _ _ a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext hab
  causal := by
    intro _ _ _ _ _
    rfl
