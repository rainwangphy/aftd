import AFTD.Prelude
import AFTD.Kb.Tcs.ListSwap

/-!
# dyck_psi_swap_disjoint

Topic: combinatorics   Node: 2d166d6b3c3f

Provenance: helper lemma. scout/2612-13484-mixing-time-of-a-random-transpositions-chain-on-dyck-paths.md:956

For any Dyck word w and any indices i < j such that neither i nor j is 1 or 2, swapping the steps at positions i and j leaves the value of the test function psi unchanged.
-/

/-- Swapping coordinates disjoint from indices 1 and 2 preserves the test function ψ. -/
theorem dyck_psi_swap_disjoint (w : DyckWord) (i j : ℕ) (hij : i < j)
    (hi1 : i ≠ 1) (hi2 : i ≠ 2) (hj1 : j ≠ 1) (hj2 : j ≠ 2) :
    let swap (l : List DyckStep) (i j : ℕ) : List DyckStep :=
      match l[i]?, l[j]? with
      | some a, some b => (l.set i b).set j a
      | _, _ => l
    let psi (l : List DyckStep) : ℝ :=
      if l[1]? = some DyckStep.U ∧ l[2]? = some DyckStep.D then 1
      else if l[1]? = some DyckStep.D ∧ l[2]? = some DyckStep.U then -1
      else 0
    psi (swap w.toList i j) = psi w.toList := by
  intro swap psi
  dsimp [swap]
  split
  · next a b heq1 heq2 =>
    have h1 : (((w.toList.set i b).set j a)[1]?) = w.toList[1]? := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have h2 : (((w.toList.set i b).set j a)[2]?) = w.toList[2]? := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    dsimp [psi]
    rw [h1, h2]
  · rfl
