import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairShiftedInventory

/-!
# rank_pair_subset_transfer

Topic: social_choice   Node: 480613c25321

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. For the binary X-ray problem see https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442 Theorem 1.7 (fractional realization). Generalization of rank_pair_cycle_transfer to simultaneous transfers.

Take two rank permutations A,B on n elements and any subset U of the ranks. Adding one where A belongs to U and subtracting one where B belongs to U gives another sum of two permutations.
-/

open Finset

theorem rank_pair_subset_transfer (n : ℕ) (A B : Equiv.Perm (Fin n))
    (U : Finset (Fin n)) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if B i ∈ U then 1 else 0) =
      (A i).val + (B i).val + (if A i ∈ U then 1 else 0) := by
  let p (r : Fin n) := if r ∈ U then r.val+1 else r.val
  let q (r : Fin n) := if r ∈ U then r.val else r.val+1
  let T (i) : Fin 2 → ℕ := ![p (A i),q (B i)]
  have pool (f : ℕ → ℤ) : (∑ i, ∑ v, f (T i v)) =
      (∑ r : Fin n, f r.val) + ∑ r : Fin n, f (r.val+1) := by
    simp only [Fin.sum_univ_two,sum_add_distrib]
    change (∑ i, f (p (A i))) + (∑ i, f (q (B i))) = _
    rw [Equiv.sum_comp A (fun r => f (p r)),Equiv.sum_comp B (fun r => f (q r)),
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun r _ => ?_)
    by_cases e : r ∈ U <;> simp [p,q,e,add_comm]
  obtain ⟨C,D,s⟩ := rank_pair_shifted_inventory n T pool
  refine ⟨C,D,fun i => ?_⟩
  have := s i
  change (C i).val + (D i).val + 1 = p (A i) + q (B i) at this
  unfold p q at this
  split_ifs at * <;> omega
