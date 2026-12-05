import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalWeightSupportFormula
import AFTD.Kb.Tcs.SupportCoverMinimalIffSingleErasures
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# not_three_list_matching_weight_bound

Topic: combinatorics   Node: 41b214bf0438

Provenance: helper lemma. Finite obstruction to a matching-number strengthening of arXiv:2612.00371v1, Conjecture 8.2.

The following matching-number strengthening fails even on three distinct 12-element lists that pairwise intersect: it is false that their minimal-transversal weight is always at least 1-exp(-1). The intersection graph is a triangle and has matching number one. The exhibited family has weight exactly 29/48 and transversal number one, so this does not refute the original deficit-two bound.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace MatchingCounterexample
open Finset

def masks : List Nat := [1,2,4,3,5,6,7]
def counts : List Nat := [6,6,6,1,1,1,4]
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1
def support (i : Fin 7) : Finset (Fin 3) :=
  univ.filter (fun j => member masks[i.val]! j.val)
def count (i : Fin 7) : Nat := counts[i.val]!
def Covers (T : Finset (Fin 7)) : Prop :=
  ∀ j : Fin 3, ∃ i ∈ T, j ∈ support i
instance (T : Finset (Fin 7)) : Decidable (Covers T) := by
  unfold Covers
  infer_instance
def Minimal (T : Finset (Fin 7)) : Prop :=
  Covers T ∧ ∀ i ∈ T, ¬ Covers (T.erase i)
instance (T : Finset (Fin 7)) : Decidable (Minimal T) := by
  unfold Minimal
  infer_instance
def solutions : Finset (Finset (Fin 7)) := univ.filter Minimal

def row (j : Fin 3) : Finset (Fin 7 × Fin 6) :=
  univ.filter (fun c => c.2.val < count c.1 ∧ j ∈ support c.1)
def family := (univ : Finset (Fin 3)).image row
noncomputable def term (T : Finset (Fin 7)) := ∏ i ∈ T, (count i : ℝ) / 12

theorem weight_eq :
    uniform_minimal_transversal_weight 12 family = ∑ T ∈ solutions, term T := by
  classical
  unfold family row
  rw [uniform_transversal_weight_support_formula 3 7 6 support count (by decide)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp only [solutions, Finset.mem_filter, Finset.mem_univ, true_and]
  simpa only [ts1521_index_cover, Finset.mem_univ, true_implies, Minimal, Covers] using
    support_cover_minimal_iff_single_erasures (univ : Finset (Fin 3)) support T

theorem exact_solutions : solutions =
    ({({0,1,2} : Finset (Fin 7)), {2,3}, {1,4}, {3,4}, {0,5}, {3,5}, {4,5}, {6}} : Finset (Finset (Fin 7))) := by decide

theorem exact_weight : uniform_minimal_transversal_weight 12 family = (29 : ℝ) / 48 := by
  rw [weight_eq, exact_solutions]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp (disch := decide) [term, count, counts, Finset.prod_insert,
    Finset.prod_singleton, Finset.card_insert_of_notMem] <;> norm_num

theorem row_size : ∀ j : Fin 3, (row j).card = 12 := by decide

theorem row_distinct : Function.Injective row := by decide

theorem shared_color : ∀ i j : Fin 3, (row i ∩ row j).Nonempty := by decide

theorem bound_fails : uniform_minimal_transversal_weight 12 family < 1 - Real.exp (-1) := by
  rw [exact_weight]
  have h := Real.exp_neg_one_lt_d9
  norm_num at h ⊢
  linarith

end MatchingCounterexample
namespace MatchingCounterexample
noncomputable def matchingClaim : Prop :=
  ∀ R : Fin 3 → Finset (Fin 7 × Fin 6),
    (∀ i, (R i).card = 12) → Function.Injective R →
    (∀ i j, (R i ∩ R j).Nonempty) →
    1 - Real.exp (-1) ≤ uniform_minimal_transversal_weight 12 (Finset.univ.image R)

end MatchingCounterexample

theorem not_three_list_matching_weight_bound : ¬ MatchingCounterexample.matchingClaim := by
  intro h
  have bad := h MatchingCounterexample.row MatchingCounterexample.row_size MatchingCounterexample.row_distinct MatchingCounterexample.shared_color
  exact (not_le_of_gt MatchingCounterexample.bound_fails) bad
