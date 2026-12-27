import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourUnpad
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual

/-!
# ef1_four_common_three_binary

Topic: fair_division   Node: 9722c1f1df49

Provenance: original. Related work: OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . That paper settles three arbitrary agents. This four-agent case allows three arbitrary valuations with a shared refinement and a fourth taking at most two values. The Boolean result https://arxiv.org/abs/2608.29497 restricts every agent to two levels.

Let m be an arbitrary natural number, with arbitrary real set valuations v for agents 0, 1, 2, 3 on subsets of m items. Assume a common real set function w such that w(X) ≤ w(Y) implies v_i(X) ≤ v_i(Y) for every pair of subsets and each i other than 3. Assume two real numbers low and high with v_3(X) equal to low or high on every subset, with no ordering or distinctness assumption on the two numbers. There is an assignment of every item to exactly one agent, possibly leaving some agents empty, such that for every i and j, i values its own bundle at least as highly as j’s, either directly or after deleting a single item of their union from both bundles. The deletion may depend on the pair.
-/

open EfBridge

theorem ef1_four_common_three_binary (m : ℕ) (v : Fin 4 → Finset (Fin m) → ℝ)
    (w : Finset (Fin m) → ℝ)
    (common : ∀ i : Fin 4, i ≠ 3 → ∀ X Y, w X ≤ w Y → v i X ≤ v i Y)
    (low high : ℝ) (two : ∀ X, v 3 X = low ∨ v 3 X = high) :
    ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
      ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  classical
  let h := fun X => v 3 X = max low high
  have reflect (i : Slot) (X Y : Bag m)
      (e : (if i = 3 then binary h else w) X ≤ (if i = 3 then binary h else w) Y) :
      v i X ≤ v i Y := by
    by_cases k : i = 3
    · subst i
      by_contra! t
      have hx : h X := by
        unfold h
        rcases two X with l|l <;> rcases two Y with r|r <;> rw [l] <;>
          rw [l,r] at t <;> first | exact (lt_irrefl _ t).elim | exact (max_eq_left t.le).symm | exact (max_eq_right t.le).symm
      have hy : ¬ h Y := by
        intro k
        exact t.ne (k.trans hx.symm)
      norm_num [binary,hx,hy] at e
    exact common i k X Y (by simpa only [if_neg k] using e)
  obtain ⟨a,ok⟩ := ef1_four_unpad m (ef1_four_strict_common (m+21) (by omega)) w h
  refine ⟨a,fun i j => ?_⟩
  rcases ok i j with e | ⟨g,hg,e⟩
  · exact Or.inl (reflect _ _ _ e)
  exact Or.inr ⟨g,hg,reflect _ _ _ e⟩
