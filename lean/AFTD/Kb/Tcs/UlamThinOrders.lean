import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrderSliceExpansion
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_thin_orders

Topic: combinatorics   Node: b80eb3706575

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

For all t≥3 and all positive integers k, the uniform small-set comparison UTest.Thin t t k M holds for some positive integer M. Two families extending distinct orders on the same t labels and sharing t letters in order across every pair from different families satisfy k times the size of the second at most the omissions of the first, provided M times those omissions is less than the size of a full slice.
-/

set_option maxHeartbeats 1800000
open Finset UBound UTest
open scoped Classical
set_option maxHeartbeats 1200000

theorem ulam_thin_orders (t k : ℕ) (ht : 3 ≤ t) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ UTest.Thin t t k M := by
  obtain ⟨M,mp,test⟩ := ulam_order_slice_expansion t k ht hk
  refine ⟨M,mp,?_⟩
  intro n tn C tc a b bad A B aa bb pair small
  have dif : ¬ Same b a C := by
    intro e
    have hi : UBound.dist a b C ≤ 0 := by
      simpa using UBound.dist_le (U:=∅) (show Same a b (C \ ∅) by simpa using e.symm)
    omega
  let P := cylinder a (univ \ C)
  have sub : A ⊆ P := fun f h => mem_cylinder.mpr (by simpa using aa _ h)
  have old : (P \ (A ∪ B)).card ≤ n.descFactorial (n-t) - A.card := by
    have le : P \ (A ∪ B) ⊆ P \ A := sdiff_subset_sdiff (Subset.refl _) subset_union_left
    refine (card_le_card le).trans ?_
    rw [card_sdiff_of_subset sub]
    unfold P
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,tc]
  have sm : M*(P \ (A ∪ B)).card < n.factorial := by
    refine lt_of_lt_of_le ((Nat.mul_le_mul_left _ old).trans_lt small) ?_
    have total := Nat.factorial_mul_descFactorial (Nat.sub_le n t)
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans total.le
  have long (f g : Word n) (s : Same f g C) : n-(n-t) ≤ ulam_lcs n f g := by
    rw [Nat.sub_sub_self tn,← tc]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,s⟩)
  have ha : Anti (A ∪ B) (n-t) := by
    intro x hx y hy
    rcases mem_union.mp hx with xa|xb <;> rcases mem_union.mp hy with ya|yb
    · exact long x y ((aa x xa).trans (aa y ya).symm)
    · rw [Nat.sub_sub_self tn]
      exact pair x xa y yb
    · have l := dist_of_lcs (d:=n-t) (a:=y) (b:=x)
        (by rw [Nat.sub_sub_self tn]; exact pair y ya x xb)
      rw [dist_symm,dist_univ] at l
      omega
    · exact long x y ((bb x xb).trans (bb y yb).symm)
  exact (test C tc _ B b a ha subset_union_right dif bb sm).trans old
