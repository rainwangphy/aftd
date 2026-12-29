import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetHasKDisjointZeroSum

/-!
# multiset_has_k_disjoint_zero_sum_zero

Topic: elementary_number_theory   Node: 69dabfb4117d

Provenance: helper lemma. folklore

For any positive integer k, the empty multiset over an additive commutative monoid G contains no k pairwise disjoint non-empty zero-sum submultisets.
-/

/-- The empty multiset has no k disjoint non-empty zero-sum submultisets for k > 0. -/
theorem multiset_has_k_disjoint_zero_sum_zero {G : Type*} [AddCommMonoid G] (k : ℕ) (hk : 0 < k) :
    ¬ multiset_has_k_disjoint_zero_sum k (0 : Multiset G) := by
  intro ⟨T, hne, _, hle⟩
  have hzero : Finset.univ.sum T = 0 := nonpos_iff_eq_zero.mp hle
  let i : Fin k := ⟨0, hk⟩
  have hi : T i ≤ Finset.univ.sum T := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)
  rw [hzero] at hi
  have hTi : T i = 0 := nonpos_iff_eq_zero.mp hi
  exact hne i hTi
