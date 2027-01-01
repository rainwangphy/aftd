import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrChainNestedCommitteesIff
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_size_map_iff

Topic: social_choice   Node: 0d09d5bd1d9d

Provenance: helper lemma. OP-22, IN-3737. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the single-size theorem in arXiv:1407.8269 Theorem 10, the fixed-size reconfiguration problem in arXiv:2504.15157 and the open ranking question in arXiv:2612.35194. Experiments 98103 and 98105, tool ejr_size_frontier. See state/campaigns/ejr_committee_monotone_chain_exists/maps.md.

For a profile A of approval ballots on m candidates, a size map assigns to each committee W a natural target t(W) at most m, monotonically under inclusion. A fixed EJR committee has exactly t(W) members and satisfies EJR at that size. Allow any natural number of voters. There is a permutation of the candidates whose prefix of every size from zero through m satisfies EJR if and only if every size map has a fixed EJR committee.
-/

namespace EJRSizeMap

variable {n m : ℕ}

def Reach (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (k : ℕ) : Prop :=
  ∃ C : ℕ → Finset (Fin m), C k ⊆ W ∧
    (∀ j, j < k → C j ⊆ C (j + 1)) ∧
    ∀ j, j ≤ k → is_ejr_committee A j (C j)

lemma extend {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)} {k : ℕ}
    (h : is_ejr_committee A k W) (hr : ∀ j, j < k → Reach A W j) :
    Reach A W k := by
  cases k with
  | zero =>
    refine ⟨fun _ => W, Finset.Subset.refl _, fun _ _ => Finset.Subset.refl _, ?_⟩
    intro j hj
    have e : j = 0 := by omega
    subst j
    exact h
  | succ k =>
    obtain ⟨C, hsub, hs, he⟩ := hr k (Nat.lt_succ_self k)
    refine ⟨fun i => if i ≤ k then C i else W, ?_, ?_, ?_⟩
    · simp
    · intro j hj
      dsimp only
      by_cases hjk : j < k
      · rw [if_pos hjk.le, if_pos (show j + 1 ≤ k by omega)]
        exact hs j hjk
      · have e : j = k := by omega
        subst j
        rw [if_pos (le_refl k), if_neg (show ¬ k + 1 ≤ k by omega)]
        exact hsub
    · intro j hj
      dsimp only
      by_cases hjk : j ≤ k
      · rw [if_pos hjk]
        exact he j hjk
      · rw [if_neg hjk]
        have e : j = k.succ := by omega
        subst j
        exact h

end EJRSizeMap

theorem ejr_size_map_iff {n m : ℕ} (A : Fin n → Finset (Fin m)) :
    (∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c : ℕ) < k)) ↔
    ∀ t : Finset (Fin m) → ℕ, Monotone t → (∀ W, t W ≤ m) →
      ∃ W, is_ejr_committee A (t W) W := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ t ht hb
    let P : ℕ → Finset (Fin m) := fun k => Finset.univ.filter fun c => (σ c : ℕ) < k
    have hp : Monotone P := by
      intro i j hij c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hc).2 hij⟩
    have hit : ∃ k, t (P k) ≤ k := ⟨m, hb _⟩
    let k := Nat.find hit
    have hk : k ≤ m := Nat.find_min' hit (hb (P m))
    have up : t (P k) ≤ k := Nat.find_spec hit
    have below : t (P (t (P k))) ≤ t (P k) := ht (hp up)
    have down : k ≤ t (P k) := Nat.find_min' hit below
    refine ⟨P k, ?_⟩
    rw [le_antisymm up down]
    exact hσ k hk
  · intro h
    apply (ejr_chain_nested_committees_iff A).2
    by_contra hno
    have fail (W : Finset (Fin m)) : ¬ EJRSizeMap.Reach A W m := by
      rintro ⟨C, _, hs, he⟩
      exact hno ⟨C, Finset.card_eq_zero.mp (he 0 (Nat.zero_le m)).1, hs, he⟩
    have ex (W : Finset (Fin m)) : ∃ k, ¬ EJRSizeMap.Reach A W k := ⟨m, fail W⟩
    let t : Finset (Fin m) → ℕ := fun W => Nat.find (ex W)
    have bad (W) : ¬ EJRSizeMap.Reach A W (t W) := Nat.find_spec (ex W)
    have ht : Monotone t := by
      intro U V huv
      have hU : ¬ EJRSizeMap.Reach A U (t V) := by
        rintro ⟨C, hsub, hs, he⟩
        exact bad V ⟨C, hsub.trans huv, hs, he⟩
      exact Nat.find_min' (ex U) hU
    have hb (W) : t W ≤ m := Nat.find_min' (ex W) (fail W)
    obtain ⟨W, hW⟩ := h t ht hb
    apply bad W
    apply EJRSizeMap.extend hW
    intro j hj
    exact Classical.byContradiction (Nat.find_min (ex W) hj)
