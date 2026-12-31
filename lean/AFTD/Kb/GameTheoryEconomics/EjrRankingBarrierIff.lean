import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.IsEjrCommitteeIffCandidateSubsets
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_barrier_iff

Topic: social_choice   Node: 088ff0504aa9

Provenance: original. Related work: IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

Fix m candidates. Every approval profile with any positive finite number of voters has a permutation satisfying EJR at every prefix size from 0 through m if and only if the following condition holds. For every finite nonempty index type J take committees W j and nonempty sets T j of size at most the size of W j, with T j not contained in W j. Suppose each candidate permutation has some W j as a prefix set. Then there are natural weights w j such that for every F contained in J for which each j in F has fewer than |T j| members of W j in the union of the T sets indexed by F, the sum of w j times |W j| on F is strictly less than the sum of w j times |T j| over all of J.
-/

namespace EJRBarrier
open Finset
variable {J : Type} [Fintype J] {n m : ℕ}

def loss (V W T : Ballot m) : ℚ :=
  (if T ⊆ V ∧ (V ∩ W).card < T.card then (W.card:ℚ) else 0) - T.card

lemma loss_eq (A : Fin n → Ballot m) (W T : Ballot m) :
    0 ≤ (∑ i, loss (A i) W T) ↔
    T.card*n ≤ (univ.filter fun i => T ⊆ A i ∧ (A i ∩ W).card < T.card).card * W.card := by
  classical
  unfold loss
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul,sub_nonneg,mul_comm (n:ℚ)]
  exact_mod_cast Iff.rfl

def compatible (W T : J → Ballot m) (F : Finset J) : Prop :=
  ∀ j ∈ F, ((F.biUnion T) ∩ W j).card < (T j).card

lemma pack (W T : J → Ballot m) (w : J → ℕ) :
    (∀ V : Ballot m, (∑ j, (w j : ℚ) * loss V (W j) (T j)) < 0) ↔
    ∀ F : Finset J, compatible W T F →
      (∑ j ∈ F, w j * (W j).card) < ∑ j, w j * (T j).card := by
  classical
  let F (V : Ballot m) := univ.filter fun j => T j ⊆ V ∧ (V ∩ W j).card < (T j).card
  have eq (V : Ballot m) : (∑ j, (w j : ℚ) * loss V (W j) (T j)) < 0 ↔
      (∑ j ∈ F V, w j * (W j).card) < ∑ j, w j * (T j).card := by
    simp only [loss,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sub_neg,← sum_filter]
    unfold F
    norm_cast
  constructor
  · intro h L hl
    have sub : L ⊆ F (L.biUnion T) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,fun _ ht => mem_biUnion.mpr ⟨j,hj,ht⟩,hl j hj⟩
    exact (sum_le_sum_of_subset sub).trans_lt ((eq _).mp (h _))
  intro h V
  apply (eq V).mpr
  apply h
  have sub : (F V).biUnion T ⊆ V := by
    intro c hc
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp hj).2.1 u
  intro j hj
  exact (card_le_card (inter_subset_inter sub Subset.rfl)).trans_lt (mem_filter.mp hj).2.2

def blocks (W T : J → Ballot m) : Prop :=
  (∀ j, (T j).Nonempty ∧ (T j).card ≤ (W j).card ∧ ¬ T j ⊆ W j) ∧
  ∀ σ : Equiv.Perm (Fin m), ∃ j, W j = univ.filter fun c => (σ c).val < (W j).card

lemma prefix_card (σ : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) :
    (univ.filter fun c => (σ c).val < k).card = k := by
  calc
    _ = (univ.filter fun c : Fin m => c.val < k).card :=
      card_equiv σ fun c => by simp
    _ = _ := by rw [Fin.card_filter_val_lt,min_eq_right hk]

lemma miss (A : Fin n → Ballot m) (hn : 0 < n)
    (bad : ¬ ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k)) :
    ∃ W T : Equiv.Perm (Fin m) → Ballot m, blocks W T ∧
      ∀ j, 0 ≤ ∑ i, loss (A i) (W j) (T j) := by
  classical
  push Not at bad
  choose k hk no using bad
  let W (σ : Equiv.Perm (Fin m)) := univ.filter fun c => (σ c).val < k σ
  have size (σ) : (W σ).card = k σ := prefix_card σ _ (hk σ)
  have claim (σ) : ∃ T : Ballot m, T.Nonempty ∧ 0 ≤ ∑ i, loss (A i) (W σ) T := by
    by_contra! h
    apply no σ
    rw [is_ejr_committee_iff_candidate_subsets]
    refine ⟨size σ,fun T ht => ?_⟩
    have z := mt (loss_eq A (W σ) T).mpr (h T ht).not_ge
    rw [size] at z
    exact lt_of_not_ge z
  choose T nonneg failed using claim
  refine ⟨W,T,⟨fun j => ⟨nonneg j,?_,?_⟩,fun σ => ⟨σ,by rw [size]⟩⟩,failed⟩
  · have z := (loss_eq A (W j) (T j)).mp (failed j)
    have ub : (univ.filter fun i => T j ⊆ A i ∧ (A i ∩ W j).card < (T j).card).card ≤ n := by simpa using card_filter_le (univ : Finset (Fin n)) (fun i => T j ⊆ A i ∧ (A i ∩ W j).card < (T j).card)
    apply le_of_mul_le_mul_right _ hn
    exact z.trans ((Nat.mul_le_mul_right _ ub).trans (mul_comm n _).le)
  · intro sub
    have z := (loss_eq A (W j) (T j)).mp (failed j)
    have empty : (univ.filter fun i => T j ⊆ A i ∧ (A i ∩ W j).card < (T j).card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨inc,lt⟩ := (mem_filter.mp hi).2
      exact lt.not_ge (card_le_card (subset_inter inc sub))
    rw [empty,card_empty,zero_mul] at z
    exact (Nat.mul_pos (card_pos.mpr (nonneg j)) hn).not_ge z

end EJRBarrier

open Finset EJRBarrier

theorem ejr_ranking_barrier_iff (m : ℕ) :
    (∀ (n : ℕ) (A : Fin n → Ballot m), 0 < n →
      ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
        is_ejr_committee A k (univ.filter fun c => (σ c).val < k)) ↔
    (∀ (J : Type) [Fintype J] [Nonempty J] (W T : J → Ballot m), blocks W T →
      ∃ w : J → ℕ, ∀ F : Finset J, compatible W T F →
        (∑ j ∈ F, w j * (W j).card) < ∑ j, w j * (T j).card) := by
  classical
  constructor
  · intro ok J _ _ W T cut
    have h : ¬ ∃ n : ℕ, 0 < n ∧ ∃ A : Fin n → Ballot m,
        ∀ j, 0 ≤ ∑ i, loss (A i) (W j) (T j) := by
      rintro ⟨n,hn,A,bad⟩
      obtain ⟨σ,hs⟩ := ok n A hn
      obtain ⟨j,hj⟩ := cut.2 σ
      have le : (W j).card ≤ m := by simpa using card_le_univ (W j)
      have valid : is_ejr_committee A (W j).card (W j) := by
        exact (congrArg (is_ejr_committee A (W j).card) hj).mpr (hs _ le)
      exact ((is_ejr_committee_iff_candidate_subsets _ _ _).mp valid).2 (T j)
        (cut.1 j).1 |>.not_ge ((loss_eq _ _ _).mp (bad j))
    obtain ⟨w,hw⟩ := (ejr_barrier_alternative (fun V j => loss V (W j) (T j))).mp h
    exact ⟨w,(pack W T w).mp hw⟩
  intro balance n A hn
  by_contra fail
  obtain ⟨W,T,cut,failed⟩ := miss A hn fail
  obtain ⟨w,hw⟩ := balance _ W T cut
  exact (ejr_barrier_alternative (fun V j => loss V (W j) (T j))).mpr
    ⟨w,(pack W T w).mpr hw⟩ ⟨n,hn,A,failed⟩
