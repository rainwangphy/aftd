import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBoundedDegreeCyclicSelection
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# subadditive_half_mms_cyclic_conflicts

Topic: fair_division   Node: fbe4e1ec807a

Provenance: original. Related work: OP-4106, session 4 of subadditive_half_mms, applying the bounded-degree protected collision. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11. Experiments 75793,75834 motivate the incidence condition and the need for growing degree.

Let n and D be natural with n ≥ 2000000, 20000000 log²(100n) ≤ n, 100000000D ≤ n and 128(D+1) log(n+1) ≤ n, using natural logarithms. There are n agents with monotone subadditive real valuations on bundles of m indivisible goods, zero at the empty bundle. Each agent has n pairwise disjoint classes of goods, each worth at least that agent’s n-way maximin share. Labels are agent and class index pairs. There is a symmetric set R of ordered pairs of labels on different agents, each label having at most D partners. For any good, list all labels whose classes contain it in cyclic order of agent index. Any two labels in this list with at least one intervening label on each of the two arcs must form a pair in R. A complete allocation exists giving every agent at least half their n-way maximin share.
-/

theorem subadditive_half_mms_cyclic_conflicts {m : ℕ} (n D : ℕ) (hn : 2000000 ≤ n)
    (scale : 20000000*(Real.log (100*(n:ℝ)))^2 ≤ n)
    (deg : 100000000*D ≤ n)
    (size : 128*((D:ℝ)+1)*Real.log ((n:ℝ)+1) ≤ n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n × Fin n → Finset (Fin m))
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (target : ∀ l : Fin n × Fin n, maximin_share (v l.1) n ≤ v l.1 (C l))
    (R : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (diff : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (bound : ∀ l, (R.filter fun e => e.1 = l).card ≤ D)
    (pattern : ∀ z l k u v, z ∈ C l → z ∈ C k → z ∈ C u → z ∈ C v →
      l.1 < u.1 → u.1 < k.1 → (v.1 < l.1 ∨ k.1 < v.1) → (l,k) ∈ R) :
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
  have sm : ∀ z l k u v, z ∈ MmsAxis.plus C l → z ∈ MmsAxis.plus C k →
      z ∈ MmsAxis.plus C u → z ∈ MmsAxis.plus C v →
      l.1 < u.1 → u.1 < k.1 → (v.1 < l.1 ∨ k.1 < v.1) → (l,k) ∈ R := by
    rintro (z|a) l k u v hl hk hu hv lt' lt'' d
    · simp only [MmsAxis.plus,Finset.mem_insert,Sum.inl_ne_inr,false_or,Finset.mem_image,
        Sum.inl.injEq,exists_eq_right] at hl hk hu hv
      exact pattern _ _ _ _ _ hl hk hu hv lt' lt'' d
    simp [MmsAxis.plus] at hl hu
    exact (lt'.ne (congrArg Prod.fst (hl.symm.trans hu))).elim
  obtain ⟨x,_,X,d,w⟩ := mms_bounded_degree_cyclic_selection n D hn scale deg size
    (MmsAxis.plus C) W ds h R diff sym bound sm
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
