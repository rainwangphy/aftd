import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsLargeSparseOneDeletionEach
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_large_sparse_candidates

Topic: fair_division   Node: 6d56826c83e3

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here for the protected loss reduction. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. For related direct product stability see arXiv:1904.02595.

Let q be at least 6000. For q+1 agents with normalized monotone subadditive valuations on m finite goods, let each have q+1 candidate bundles disjoint within each agent. Omit the last candidate of each agent. If each good belongs to at most three remaining candidates then there is a choice of one remaining candidate per agent and a complete allocation in which each agent receives at least half the value of their own chosen candidate.
-/

theorem subadditive_half_mms_large_sparse_candidates {m : ℕ} (q : ℕ) (hq : 6000 ≤ q)
    (v : Fin (q+1) → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin (q+1) × Fin (q+1) → Finset (Fin m))
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (small : ∀ z, (Finset.univ.filter fun l : Fin (q+1) × Fin (q+1) =>
      l.2.val < q ∧ z ∈ C l).card ≤ 3) :
    ∃ x : Fin (q+1) → Fin (q+1), (∀ i, (x i).val < q) ∧
      ∃ σ : Fin m → Fin (q+1), ∀ i,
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
  have sm : ∀ z, (Finset.univ.filter fun l : Fin (q+1) × Fin (q+1) =>
      l.2.val < q ∧ z ∈ MmsAxis.plus C l).card ≤ 3 := by
    intro z
    cases z with
    | inl a => simpa [MmsAxis.plus] using small a
    | inr a =>
      refine le_trans (Finset.card_le_card (t := {a}) ?_) (by simp)
      intro l hl
      simpa [MmsAxis.plus,eq_comm] using (Finset.mem_filter.mp hl).2.2
  obtain ⟨x,hx,X,d,w⟩ := mms_large_sparse_one_deletion_each q hq (MmsAxis.plus C) W ds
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
