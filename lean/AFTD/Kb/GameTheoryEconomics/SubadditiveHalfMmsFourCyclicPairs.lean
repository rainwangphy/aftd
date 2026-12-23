import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsMatchingFourSelection
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# subadditive_half_mms_four_cyclic_pairs

Topic: fair_division   Node: 78ee1be5ea9c

Provenance: original. Related work: OP-4106, session 4 of subadditive_half_mms. Uses the projected loss method from mms_matching_protected_loss_collision and the sparse offers from mms_sparse_protected_choice. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11. Dense example in experiment 75793.

Let n be at least 2000000 and let m be natural. The n agents have real valuations on subsets of m indivisible goods that vanish on the empty set, are monotone and are subadditive. For each agent there are n pairwise disjoint candidate bundles, called classes, each worth at least their n-way maximin share. Each class is indexed by a label consisting of the agent and class index. There is a matching of pairs of labels, written in both orders, with each pair joining two different agents. For each good, either it occurs in at most three classes or its classes are exactly four labels in increasing order of agent index with the first and third paired and the second and fourth paired in the matching. Then there is a complete allocation giving every agent at least half their n-way maximin share.
-/

theorem subadditive_half_mms_four_cyclic_pairs {m : ℕ} (n : ℕ) (hn : 2000000 ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n × Fin n → Finset (Fin m))
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (target : ∀ l : Fin n × Fin n, maximin_share (v l.1) n ≤ v l.1 (C l))
    (R : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (diff : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (unique : ∀ l k h, (l,k) ∈ R → (l,h) ∈ R → k = h)
    (pattern : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ 3 ∨
      ∃ c : Fin 4 → Fin n × Fin n, StrictMono (fun a => (c a).1) ∧
        (∀ l, z ∈ C l ↔ ∃ a, c a = l) ∧ ∀ a, (c a,c (a+2)) ∈ R) :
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
  have sm : ∀ z, (Finset.univ.filter fun l => z ∈ MmsAxis.plus C l).card ≤ 3 ∨
      ∃ c : Fin 4 → Fin n × Fin n, StrictMono (fun a => (c a).1) ∧
        (∀ l, z ∈ MmsAxis.plus C l ↔ ∃ a, c a = l) ∧ ∀ a, (c a,c (a+2)) ∈ R := by
    rintro (z|l)
    · simpa [MmsAxis.plus] using pattern z
    left
    have u : (Finset.univ.filter fun k => Sum.inr l ∈ MmsAxis.plus C k) ⊆ {l} := by
      intro k hk
      simpa [MmsAxis.plus,eq_comm] using (Finset.mem_filter.mp hk).2
    exact (Finset.card_le_card u).trans (by simp)
  obtain ⟨x,_,X,d,w⟩ := mms_matching_four_selection n hn (MmsAxis.plus C) W ds h R diff sym unique sm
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
