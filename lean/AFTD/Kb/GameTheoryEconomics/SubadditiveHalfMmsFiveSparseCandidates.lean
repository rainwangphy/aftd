import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveSparseTwoDeletions
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_five_sparse_candidates

Topic: fair_division   Node: 8d0a4d946a1e

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here from the protected loss collision. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, and arXiv:2506.20317 Theorem 11 on two interested agents per good.

For five agents with normalized monotone subadditive valuations on m finite goods, let each have five candidate bundles disjoint within the agent. Call all candidates active except the last for agents 0 and 1. If each good belongs to at most three active candidates then there is a choice of one active candidate per agent and a complete allocation in which each agent receives at least half the value of their own chosen candidate.
-/

theorem subadditive_half_mms_five_sparse_candidates {m : ℕ}
    (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin 5 × Fin 5 → Finset (Fin m))
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (small : ∀ z, (Finset.univ.filter fun l : Fin 5 × Fin 5 =>
      (l.1.val < 2 → l.2.val < 4) ∧ z ∈ C l).card ≤ 3) :
    ∃ x : Fin 5 → Fin 5, (∀ i, i.val < 2 → (x i).val < 4) ∧
      ∃ σ : Fin m → Fin 5, ∀ i,
        (1 / 2 : ℝ) * v i (C (i,x i)) ≤ v i (bundle_of σ i) := by
  classical
  choose W h val using fun l => MmsAxis.pad C l (v l.1) (hv l.1)
  have ds : ∀ i, Pairwise (fun j k => Disjoint (MmsAxis.plus C (i,j)) (MmsAxis.plus C (i,k))) := by
    intro i j k ne
    apply Finset.disjoint_left.mpr
    intro z e r
    cases z with
    | inl a =>
      simp only [MmsAxis.plus,Finset.mem_insert,Sum.inl_ne_inr,false_or,Finset.mem_image,
        Sum.inl.injEq,exists_eq_right] at e r
      exact Finset.disjoint_left.mp (sep i ne) e r
    | inr a =>
      simp [MmsAxis.plus] at e r
      exact ne (congrArg Prod.snd (e.symm.trans r))
  have sm : ∀ z, (Finset.univ.filter fun l : Fin 5 × Fin 5 =>
      (l.1.val < 2 → l.2.val < 4) ∧ z ∈ MmsAxis.plus C l).card ≤ 3 := by
    intro z
    cases z with
    | inl a => simpa [MmsAxis.plus] using small a
    | inr a =>
      refine le_trans (Finset.card_le_card (t := {a}) ?_) (by simp)
      intro l hl
      simpa [MmsAxis.plus,eq_comm] using (Finset.mem_filter.mp hl).2.2
  obtain ⟨x,hx,X,d,w⟩ := mms_five_sparse_two_deletions (MmsAxis.plus C) W ds
    (fun l _ => h l) sm
  let σ (z : Fin m) := if h : ∃ i, Sum.inl z ∈ X i then h.choose else 0
  refine ⟨x,hx,σ,fun i => ?_⟩
  apply (val _ _ (w i)).trans
  apply (hv i).2.1.2
  intro z hz
  have p := MmsAxis.mem_real.mp hz
  have ex : ∃ k, Sum.inl z ∈ X k := ⟨i,p⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  unfold σ
  rw [dif_pos ex]
  by_contra ne
  exact Finset.disjoint_left.mp (d ne) ex.choose_spec p
