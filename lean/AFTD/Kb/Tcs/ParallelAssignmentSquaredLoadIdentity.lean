import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# parallel_assignment_squared_load_identity

Topic: approximation   Node: 79a6f1bd16e6

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

The off-diagonal part of the squared load consists of twice the products of jobs with their earlier same-machine work.
-/

open Finset
open scoped BigOperators Pointwise

theorem parallel_assignment_squared_load_identity {n m : ℕ} (S : Finset (Fin n))
    (p : Fin n → ℝ) (M : Fin n → Fin m) :
    (∑ i : Fin m, (∑ j ∈ S, if M j = i then p j else 0)^2) =
      (∑ j ∈ S, (p j)^2) +
      2*(∑ j ∈ S, p j * (∑ k ∈ S with k < j ∧ M k = M j, p k)) := by
  classical
  induction S using induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hnot : a ∉ S := fun h => lt_irrefl _ (ha a h)
    let L := fun i : Fin m => ∑ j ∈ S, if M j = i then p j else 0
    have hnew (i : Fin m) : (∑ j ∈ insert a S, if M j = i then p j else 0)^2 =
        (L i)^2 + (if M a = i then 2*p a*L i+(p a)^2 else 0) := by
      rw [sum_insert hnot]
      dsimp only [L]
      split_ifs <;> ring
    have hprior (j : Fin n) (hj : j ∈ S) :
        (insert a S).filter (fun k => k < j ∧ M k = M j) = S.filter (fun k => k < j ∧ M k = M j) := by
      simp [Finset.filter_insert, not_lt.mpr (ha j hj).le]
    have haS : (∑ k ∈ insert a S with k < a ∧ M k = M a, p k) = L (M a) := by
      simp only [filter_insert,lt_irrefl,false_and,if_false,sum_filter,L]
      exact sum_congr rfl fun k hk => by simp [ha k hk]
    simp_rw [hnew]
    rw [sum_add_distrib]
    simp only [sum_ite_eq, mem_univ, if_true]
    change (∑ i : Fin m, (∑ j ∈ S, if M j = i then p j else 0)^2) + _ = _
    rw [ih,sum_insert hnot,sum_insert hnot,haS]
    rw [sum_congr rfl (fun j hj => congrArg (fun t : Finset (Fin n) => p j * ∑ k ∈ t, p k) (hprior j hj))]
    ring
