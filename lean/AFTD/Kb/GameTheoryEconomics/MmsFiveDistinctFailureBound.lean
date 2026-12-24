import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsDistinctFailureBound

/-!
# mms_five_distinct_failure_bound

Topic: fair_division   Node: 0b3b8e20bea6

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Next step after mms_four_distinct_failure_bound in the proposed order n^(k-2) bound for distinct failures on k rows. Compare arXiv:2612.31277 §4 on the general half-MMS question. See state/campaigns/subadditive_half_mms/session4.md.

Consider five agents each having n pairwise disjoint classes on m goods with one monotone self-dual winning rule per class. Consider tuples of one label per agent with five pairwise distinct winning predicates on the whole ground set, but for which it is impossible to give the five agents pairwise disjoint winning sets for those labels. There is an absolute natural constant c such that for every such instance, the size of any set of these failed tuples is at most c times n cubed.
-/

theorem mms_five_distinct_failure_bound :
    ∃ c : ℕ, ∀ (n m : ℕ)
      (C : Fin 5 → Fin n → Finset (Fin m))
      (W : Fin 5 → Fin n → Finset (Fin m) → Prop),
      (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) →
      (∀ i j, mms_self_dual (C i j) (W i j)) →
      ∀ E : Finset (Fin 5 → Fin n),
      (∀ p ∈ E, (Pairwise fun i j => W i (p i) ≠ W j (p j)) ∧
        ¬∃ X : Fin 5 → Finset (Fin m), (∀ i, W i (p i) (X i)) ∧
          Pairwise fun i j => Disjoint (X i) (X j)) →
      E.card ≤ c*n^3 := by
  exact ⟨MmsPruning.factor 5, fun n m => mms_distinct_failure_bound (α:=Fin m) 5 (by decide) n⟩
