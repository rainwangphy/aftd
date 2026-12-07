import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# parallel_greedy_assignment_in_allowed_sets

Topic: approximation   Node: 969f4ee0c2e8

Provenance: helper lemma. Prefix comparison for OP-2336, arXiv:2611.30731 Sections 2 and 3.

There is a sequential assignment that places each job on a machine of minimum current load among its nonempty set of allowed machines.
-/

open Finset
open scoped BigOperators Pointwise

theorem parallel_greedy_assignment_in_allowed_sets (m n : ℕ) (p : Fin n → ℝ)
    (A : Fin n → Finset (Fin m)) (hne : ∀ j, (A j).Nonempty) :
    ∃ M : Fin n → Fin m, (∀ j, M j ∈ A j) ∧ ∀ k, ∀ i ∈ A k,
      (∑ j : Fin n, if j < k ∧ M j = M k then p j else 0) ≤
        ∑ j : Fin n, if j < k ∧ M j = i then p j else 0 := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨M, hM, hgreedy⟩ := ih (fun j => p j.castSucc) (fun j => A j.castSucc)
        (fun j => hne j.castSucc)
    let load := fun i : Fin m => ∑ j : Fin n, if M j = i then p j.castSucc else 0
    obtain ⟨b, hb, hbest⟩ := exists_min_image (A (Fin.last n)) load (hne _)
    let N : Fin (n+1) → Fin m := fun j => Fin.lastCases b M j
    refine ⟨N, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [N] using hb
      · simpa [N] using hM k
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · intro i hi
        simpa [N,load,Fin.sum_univ_castSucc,Fin.castSucc_lt_last] using hbest i hi
      · intro i hi
        simpa [N,Fin.sum_univ_castSucc,not_lt.mpr (Fin.le_last j.castSucc)] using hgreedy j i hi
