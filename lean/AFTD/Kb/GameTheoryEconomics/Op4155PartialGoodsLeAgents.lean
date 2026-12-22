import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.SingletonRivalLemma

/-!
# op_4155_partial_goods_le_agents

Topic: fair_division   Node: 2bb539a5bd7e

Provenance: helper lemma. arXiv:2612.28336, Epistemic Pairwise Maximin Share: Four Agents and Beyond

When the number of indivisible goods m is at most the number of agents n (with n ≥ 3), for every profile of nonnegative additive valuations u and any two distinct agents p and q, there exists an allocation σ where agents p and q satisfy actual pairwise maximin share fairness and all other agents satisfy epistemic pairwise maximin share fairness.
-/

lemma op_4155_partial_goods_le_agents_val_mono {m : ℕ} (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g) :
    Monotone (additive_valuation u) := by
  intro s t hst
  dsimp [additive_valuation]
  exact Finset.sum_le_sum_of_subset_of_nonneg hst fun g _ _ => hu g

lemma op_4155_partial_goods_le_agents_sigma_inj {n m : ℕ} (hmn : m ≤ n) :
    Function.Injective (fun g : Fin m => (⟨g.1, lt_of_lt_of_le g.2 hmn⟩ : Fin n)) := by
  intro a b h
  have h1 : (⟨a.1, lt_of_lt_of_le a.2 hmn⟩ : Fin n).1 = (⟨b.1, lt_of_lt_of_le b.2 hmn⟩ : Fin n).1 :=
    congrArg (fun (x : Fin n) => x.1) h
  exact Fin.ext h1

lemma op_4155_partial_goods_le_agents_bundle_card_le_one {m n : ℕ} (σ : Fin m → Fin n)
    (hσ : Function.Injective σ) (i : Fin n) :
    (bundle_of σ i).card ≤ 1 := by
  dsimp [bundle_of]
  have : (Finset.univ.filter fun x => σ x = i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hσ (ha.trans hb.symm)
  exact this

lemma op_4155_partial_goods_le_agents_sdiff_card_le {n m : ℕ} (hmn : m ≤ n)
    (σ : Fin m → Fin n) (hσ : Function.Injective σ) (i : Fin n) :
    (Finset.univ \ bundle_of σ i).card ≤ n - 1 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  by_cases h : m = n
  · subst h
    have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ
    obtain ⟨g, hg⟩ := hsurj i
    have hg_mem : g ∈ bundle_of σ i := by
      simp [bundle_of, hg]
    have hpos : 0 < (bundle_of σ i).card := Finset.card_pos.mpr ⟨g, hg_mem⟩
    omega
  · omega

noncomputable def op_4155_partial_goods_le_agents_make_C {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) : Fin k → Finset α := fun j =>
  if hj : j.1 < s.card then {(s.equivFin.symm ⟨j.1, hj⟩).1} else ∅

lemma op_4155_partial_goods_le_agents_make_C_disjoint {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (j₁ j₂ : Fin k) (h : j₁ ≠ j₂) :
    Disjoint (op_4155_partial_goods_le_agents_make_C s k j₁)
      (op_4155_partial_goods_le_agents_make_C s k j₂) := by
  dsimp [op_4155_partial_goods_le_agents_make_C]
  split_ifs with h1 h2
  · rw [Finset.disjoint_singleton_left, Finset.mem_singleton]
    intro heq
    have h_sub : (s.equivFin.symm ⟨j₁.1, h1⟩) = (s.equivFin.symm ⟨j₂.1, h2⟩) := Subtype.ext heq
    have h_fin : (⟨j₁.1, h1⟩ : Fin s.card) = ⟨j₂.1, h2⟩ := s.equivFin.symm.injective h_sub
    have h_val : j₁.1 = j₂.1 := congrArg (fun (f : Fin s.card) => f.1) h_fin
    exact h (Fin.ext h_val)
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

lemma op_4155_partial_goods_le_agents_make_C_card_le_one {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (j : Fin k) :
    (op_4155_partial_goods_le_agents_make_C s k j).card ≤ 1 := by
  dsimp [op_4155_partial_goods_le_agents_make_C]
  split_ifs
  · rw [Finset.card_singleton]
  · rw [Finset.card_empty]
    exact Nat.zero_le 1

lemma op_4155_partial_goods_le_agents_make_C_biUnion {α : Type*} [DecidableEq α]
    (s : Finset α) {k : ℕ} (hk : s.card ≤ k) :
    Finset.univ.biUnion (op_4155_partial_goods_le_agents_make_C s k) = s := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, op_4155_partial_goods_le_agents_make_C]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with h
    · rw [Finset.mem_singleton] at hj
      subst hj
      exact (s.equivFin.symm ⟨j.1, h⟩).2
    · cases hj
  · intro hx
    let idx : Fin s.card := s.equivFin ⟨x, hx⟩
    have hidx : idx.1 < k := lt_of_lt_of_le idx.2 hk
    use ⟨idx.1, hidx⟩
    have h_cond : (⟨idx.1, hidx⟩ : Fin k).1 < s.card := idx.2
    simp only [dif_pos h_cond]
    rw [Finset.mem_singleton]
    have h_eq : (s.equivFin.symm ⟨idx.1, h_cond⟩) = ⟨x, hx⟩ := by
      have : (⟨idx.1, h_cond⟩ : Fin s.card) = idx := rfl
      rw [this]
      exact s.equivFin.symm_apply_apply ⟨x, hx⟩
    exact (congrArg Subtype.val h_eq).symm

/-- When goods are at most agents (m ≤ n), there exists an allocation satisfying actual PMMS for p and q and EPMMS for all others. -/
theorem op_4155_partial_goods_le_agents (n m : ℕ) (hn : 3 ≤ n) (hmn : m ≤ n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) (p q : Fin n) (hpq : p ≠ q) :
    ∃ σ : Fin m → Fin n,
      (∀ j : Fin n, j ≠ p →
        pairwise_maximin_share (additive_valuation (u p)) (bundle_of σ p ∪ bundle_of σ j) ≤
          additive_valuation (u p) (bundle_of σ p)) ∧
      (∀ j : Fin n, j ≠ q →
        pairwise_maximin_share (additive_valuation (u q)) (bundle_of σ q ∪ bundle_of σ j) ≤
          additive_valuation (u q) (bundle_of σ q)) ∧
      ∀ i : Fin n, i ≠ p → i ≠ q →
        ∃ C : Fin (n - 1) → Finset (Fin m),
          (∀ j₁ j₂ : Fin (n - 1), j₁ ≠ j₂ → Disjoint (C j₁) (C j₂)) ∧
          Finset.univ.biUnion C = Finset.univ \ bundle_of σ i ∧
          ∀ j : Fin (n - 1),
            pairwise_maximin_share (additive_valuation (u i)) (bundle_of σ i ∪ C j) ≤
              additive_valuation (u i) (bundle_of σ i) := by
  let σ : Fin m → Fin n := fun g => ⟨g.1, lt_of_lt_of_le g.2 hmn⟩
  have hσ : Function.Injective σ := op_4155_partial_goods_le_agents_sigma_inj hmn
  use σ
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact singleton_rival_lemma (additive_valuation (u p))
      (op_4155_partial_goods_le_agents_val_mono (u p) (hu p))
      (bundle_of σ p) (bundle_of σ j)
      (op_4155_partial_goods_le_agents_bundle_card_le_one σ hσ j)
  · intro j hj
    exact singleton_rival_lemma (additive_valuation (u q))
      (op_4155_partial_goods_le_agents_val_mono (u q) (hu q))
      (bundle_of σ q) (bundle_of σ j)
      (op_4155_partial_goods_le_agents_bundle_card_le_one σ hσ j)
  · intro i _ _
    let s := Finset.univ \ bundle_of σ i
    have hs : s.card ≤ n - 1 := op_4155_partial_goods_le_agents_sdiff_card_le hmn σ hσ i
    use op_4155_partial_goods_le_agents_make_C s (n - 1)
    refine ⟨?_, ?_, ?_⟩
    · intro j₁ j₂ hj
      exact op_4155_partial_goods_le_agents_make_C_disjoint s (n - 1) j₁ j₂ hj
    · exact op_4155_partial_goods_le_agents_make_C_biUnion s hs
    · intro j
      exact singleton_rival_lemma (additive_valuation (u i))
        (op_4155_partial_goods_le_agents_val_mono (u i) (hu i))
        (bundle_of σ i) (op_4155_partial_goods_le_agents_make_C s (n - 1) j)
        (op_4155_partial_goods_le_agents_make_C_card_le_one s (n - 1) j)
