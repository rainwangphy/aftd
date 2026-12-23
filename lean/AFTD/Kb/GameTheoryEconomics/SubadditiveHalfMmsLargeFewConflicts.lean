import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsLargeConflictSelection
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MaximinShare

/-!
# subadditive_half_mms_large_few_conflicts

Topic: fair_division   Node: 3efa8da1930b

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here from protected losses and forbidden pairs. Compare arXiv:2612.31277 §4 on the unrestricted half question and arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. Example of the incidence conditions in experiment 75609.

For n at least 100000 normalized monotone subadditive agents on m goods, each agent has n disjoint candidate bundles individually worth at least their n-way maximin share. A symmetric relation forbids pairs of candidates of different agents, with at most ten forbidden partners per candidate per other agent, and at most n squared divided by 100000 ordered forbidden pairs. At each good, at most three candidates containing it have any nonforbidden partner of another agent containing it. There is a complete allocation giving each agent at least half their n-way maximin share.
-/

theorem subadditive_half_mms_large_few_conflicts {m : ℕ} (n : ℕ) (hn : 100000 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n × Fin n → Finset (Fin m))
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (target : ∀ l : Fin n × Fin n, maximin_share (v l.1) n ≤ v l.1 (C l))
    (R : Fin n → Fin n → Fin n → Finset (Fin n))
    (sym : ∀ i j, i ≠ j → ∀ a b, b ∈ R i j a → a ∈ R j i b)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 10)
    (cost : 100000*(Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
      e.1.1 ≠ e.2.1 ∧ e.2.2 ∈ R e.1.1 e.2.1 e.1.2)).card ≤ n*n)
    (thin : ∀ z, ∃ H : Finset (Fin n × Fin n), H.card ≤ 3 ∧
      ∀ i a j b, i ≠ j → z ∈ C (i,a) → z ∈ C (j,b) → b ∉ R i j a → (i,a) ∈ H) :
    ∃ σ : Fin m → Fin n, ∀ i,
        (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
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
  have sm : ∀ z, ∃ H : Finset (Fin n × Fin n), H.card ≤ 3 ∧
      ∀ i a j b, i ≠ j → z ∈ MmsAxis.plus C (i,a) → z ∈ MmsAxis.plus C (j,b) →
        b ∉ R i j a → (i,a) ∈ H := by
    intro z
    cases z with
    | inl a => simpa [MmsAxis.plus] using thin a
    | inr a =>
      refine ⟨{a},by simp,?_⟩
      intro i u j w _ h _ _
      simpa [MmsAxis.plus,eq_comm] using h
  obtain ⟨x,_,X,d,w⟩ := mms_large_conflict_selection n hn (MmsAxis.plus C) W ds h R sym small cost sm
  let σ (z : Fin m) := if h : ∃ i, Sum.inl z ∈ X i then h.choose else 0
  refine ⟨σ,fun i => ?_⟩
  apply (mul_le_mul_of_nonneg_left (target (i,x i)) (by norm_num : (0:ℝ) ≤ 1/2)).trans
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
