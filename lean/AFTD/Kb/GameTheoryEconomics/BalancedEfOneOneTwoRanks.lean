import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleBoundaryBlocks
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneOfSingleBadCore

/-!
# balanced_ef_one_one_two_ranks

Topic: fair_division   Node: 153edf94811c

Provenance: helper lemma. IN-3369, OP-3985, Balanced Fair Division arXiv:2612.29275 §7. Allocation consequence of balanced_triple_boundary_blocks on two threshold tests. See blocks.md.

For n positive and 4n items let each observer have arbitrary set scores and its own threshold. Suppose there are disjoint families H and L of triples each with matching number below n. When every triple of a quartet exceeds some fixed observer’s threshold, all four triples must belong to H. Suppose every family of at most n disjoint triples outside L can be assigned injectively to owners meeting their thresholds. Then there is a complete allocation of four items per observer with EF[1,1]. Each ordered comparison allows deletion of at most one item on either side.
-/

theorem balanced_ef_one_one_two_ranks (n : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin (4*n)) → ℝ) (t : Fin n → ℝ)
    (H L : Finset (Fin (4*n)) → Prop)
    (sep : ∀ X : Finset (Fin (4*n)), X.card = 3 → H X → ¬ L X)
    (rank : ∀ P, P = H ∨ P = L → ∀ M : Finset (Finset (Fin (4*n))),
      (∀ e ∈ M, e.card = 3 ∧ P e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n)
    (attack : ∀ i, ∀ Q : Finset (Fin (4*n)), Q.card = 4 →
      (∀ e ⊆ Q, e.card = 3 → t i < v i e) → ∀ e ⊆ Q, e.card = 3 → H e)
    (owners : ∀ M : Finset (Finset (Fin (4*n))), M.card ≤ n →
      (∀ e ∈ M, e.card = 3 ∧ ¬ L e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
      ∃ g : ↥M → Fin n, Function.Injective g ∧ ∀ e : ↥M, t (g e) ≤ v (g e) e.val) :
    ∃ σ : Fin (4*n) → Fin n,
      (∀ i, (bundle_of σ i).card = 4) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (4*n))).card = 4 * n := by simp
  obtain ⟨A, hA_card, hA_union, hA_disj, hA_blocks⟩ :=
    balanced_triple_boundary_blocks n (Finset.univ : Finset (Fin (4*n))) huniv H L
      (fun P hP M hM hdisj => rank P hP M (fun e he => ⟨(hM e he).1, (hM e he).2.2⟩) hdisj)
  have hQcard : ∀ Q ∈ A, Q.card = 4 := fun Q hQ => (hA_blocks Q hQ).1
  have hexL : ∀ Q ∈ A, ∃ e ⊆ Q, e.card = 3 ∧ ¬ L e := by
    intro Q hQ
    have hc := (hA_blocks Q hQ).2
    rcases hc with ⟨⟨eH, heHsub, heHcard, heHH⟩, ⟨eL, heLsub, heLcard, heLL⟩⟩ | ⟨e, hesub, hecard, heNH, heNL⟩
    · exact ⟨eH, heHsub, heHcard, sep eH heHcard heHH⟩
    · exact ⟨e, hesub, hecard, heNL⟩
  have hexH : ∀ Q ∈ A, ∃ e ⊆ Q, e.card = 3 ∧ ¬ H e := by
    intro Q hQ
    have hc := (hA_blocks Q hQ).2
    rcases hc with ⟨⟨eH, heHsub, heHcard, heHH⟩, ⟨eL, heLsub, heLcard, heLL⟩⟩ | ⟨e, hesub, hecard, heNH, heNL⟩
    · refine ⟨eL, heLsub, heLcard, ?_⟩
      intro hH
      exact sep eL heLcard hH heLL
    · exact ⟨e, hesub, hecard, heNH⟩
  let core : Finset (Fin (4*n)) → Finset (Fin (4*n)) :=
    fun Q => if h : Q ∈ A then Classical.choose (hexL Q h) else ∅
  have core_spec : ∀ Q (hQ : Q ∈ A), core Q ⊆ Q ∧ (core Q).card = 3 ∧ ¬ L (core Q) := by
    intro Q hQ
    dsimp [core]
    rw [dif_pos hQ]
    exact Classical.choose_spec (hexL Q hQ)
  have core_nonempty : ∀ Q (hQ : Q ∈ A), (core Q).Nonempty := by
    intro Q hQ
    rw [← Finset.card_pos, (core_spec Q hQ).2.1]
    norm_num
  have core_inj : ∀ Q ∈ A, ∀ Q' ∈ A, core Q = core Q' → Q = Q' := by
    intro Q hQ Q' hQ' heq
    by_contra hne
    have hdisj : Disjoint Q Q' := hA_disj Q hQ Q' hQ' hne
    obtain ⟨x, hx⟩ := core_nonempty Q hQ
    have hxQ : x ∈ Q := (core_spec Q hQ).1 hx
    have hxQ' : x ∈ Q' := (core_spec Q' hQ').1 (heq ▸ hx)
    exact Finset.disjoint_left.mp hdisj hxQ hxQ'
  let M : Finset (Finset (Fin (4*n))) := A.image core
  have hM_card : M.card = n := by
    dsimp [M]
    rw [Finset.card_image_of_injOn]
    · exact hA_card
    · intro Q hQ Q' hQ' heq
      exact core_inj Q hQ Q' hQ' heq
  have hM_prop : ∀ e ∈ M, e.card = 3 ∧ ¬ L e := by
    intro e he
    dsimp [M] at he
    rw [Finset.mem_image] at he
    obtain ⟨Q, hQ, rfl⟩ := he
    exact ⟨(core_spec Q hQ).2.1, (core_spec Q hQ).2.2⟩
  have hM_disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := by
    intro e he f hf hne
    dsimp [M] at he hf
    rw [Finset.mem_image] at he hf
    obtain ⟨Q, hQ, rfl⟩ := he
    obtain ⟨Q', hQ', rfl⟩ := hf
    have hQQ' : Q ≠ Q' := by
      intro h
      subst h
      exact hne rfl
    exact (hA_disj Q hQ Q' hQ' hQQ').mono (core_spec Q hQ).1 (core_spec Q' hQ').1
  obtain ⟨g, ginj, gprop⟩ := owners M (by omega) hM_prop hM_disj
  have hcardM : Fintype.card ↥M = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, hM_card, Fintype.card_fin]
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, hcardM⟩
  let geq : ↥M ≃ Fin n := Equiv.ofBijective g hbij
  have hexists_Q : ∀ i : Fin n, ∃ Q ∈ A, core Q = (geq.symm i).val := by
    intro i
    have hmem : (geq.symm i).val ∈ M := (geq.symm i).2
    dsimp [M] at hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨Q, hQ, hcore⟩ := hmem
    exact ⟨Q, hQ, hcore⟩
  let Qof : Fin n → Finset (Fin (4*n)) := fun i => Classical.choose (hexists_Q i)
  have hQof_mem : ∀ i, Qof i ∈ A := fun i => (Classical.choose_spec (hexists_Q i)).1
  have hQof_core : ∀ i, core (Qof i) = (geq.symm i).val := fun i =>
    (Classical.choose_spec (hexists_Q i)).2
  have hQof_owner : ∀ i, t i ≤ v i (core (Qof i)) := by
    intro i
    have hg := gprop (geq.symm i)
    have hgi : g (geq.symm i) = i := by
      have h1 : geq (geq.symm i) = i := Equiv.apply_symm_apply geq i
      exact h1
    have hval : (geq.symm i).val = core (Qof i) := by
      rw [hQof_core i]
    rw [hgi, hval] at hg
    exact hg
  have hQof_disj : ∀ i j : Fin n, i ≠ j → Disjoint (Qof i) (Qof j) := by
    intro i j hij
    apply hA_disj (Qof i) (hQof_mem i) (Qof j) (hQof_mem j)
    intro heq
    apply hij
    have hcore_eq : core (Qof i) = core (Qof j) := by rw [heq]
    rw [hQof_core i, hQof_core j] at hcore_eq
    have hsub : geq.symm i = geq.symm j := Subtype.ext hcore_eq
    have hce := congrArg geq hsub
    simpa using hce
  have h_cover : ∀ x : Fin (4*n), ∃ i : Fin n, x ∈ Qof i := by
    intro x
    have hx : x ∈ A.biUnion id := by
      rw [hA_union]
      exact Finset.mem_univ x
    rw [Finset.mem_biUnion] at hx
    obtain ⟨Q, hQ, hxQ⟩ := hx
    have hcoreQmem : core Q ∈ M := by
      dsimp [M]
      rw [Finset.mem_image]
      exact ⟨Q, hQ, rfl⟩
    let eM : ↥M := ⟨core Q, hcoreQmem⟩
    let i : Fin n := geq eM
    refine ⟨i, ?_⟩
    have hQof_eq : core (Qof i) = core Q := by
      rw [hQof_core i]
      have hs : geq.symm i = eM := Equiv.symm_apply_apply geq eM
      rw [hs]
    have hQeq : Qof i = Q := core_inj (Qof i) (hQof_mem i) Q hQ hQof_eq
    rw [hQeq]
    exact hxQ
  have h_unique_mem : ∀ x : Fin (4*n), ∃! i : Fin n, x ∈ Qof i := by
    intro x
    obtain ⟨i, hi⟩ := h_cover x
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hne
    exact Finset.disjoint_left.mp (hQof_disj j i hne) hj hi
  let σ : Fin (4*n) → Fin n := fun x => (h_unique_mem x).choose
  have hσ_spec : ∀ x, x ∈ Qof (σ x) := fun x => (h_unique_mem x).choose_spec.1
  have hbundle : ∀ i, bundle_of σ i = Qof i := by
    intro i
    ext x
    simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hmem := hσ_spec x
      rw [hx] at hmem
      exact hmem
    · intro hx
      have huniq := (h_unique_mem x).choose_spec.2
      exact (huniq i hx).symm
  refine ⟨σ, ?_, ?_⟩
  · intro i
    rw [hbundle i]
    exact hQcard (Qof i) (hQof_mem i)
  · intro i j
    obtain ⟨e0, he0sub, he0card, he0notH⟩ := hexH (Qof j) (hQof_mem j)
    have hnotall : ¬ (∀ e ⊆ Qof j, e.card = 3 → t i < v i e) := by
      intro hall
      exact he0notH (attack i (Qof j) (hQcard (Qof j) (hQof_mem j)) hall e0 he0sub he0card)
    push Not at hnotall
    obtain ⟨e, hesub, hecard, hele⟩ := hnotall
    let X : Finset (Fin (4*n)) := Qof i \ core (Qof i)
    have hX_sub : X ⊆ bundle_of σ i := by
      rw [hbundle i]
      exact Finset.sdiff_subset
    have hcore_sub_i : core (Qof i) ⊆ Qof i := (core_spec (Qof i) (hQof_mem i)).1
    have hX_card : X.card ≤ 1 := by
      dsimp [X]
      rw [Finset.card_sdiff_of_subset hcore_sub_i, hQcard (Qof i) (hQof_mem i), (core_spec _ (hQof_mem i)).2.1]
    let Y : Finset (Fin (4*n)) := Qof j \ e
    have hY_sub : Y ⊆ bundle_of σ j := by
      rw [hbundle j]
      exact Finset.sdiff_subset
    have hY_card : Y.card ≤ 1 := by
      dsimp [Y]
      rw [Finset.card_sdiff_of_subset hesub, hQcard (Qof j) (hQof_mem j), hecard]
    refine ⟨X, hX_sub, Y, hY_sub, hX_card, hY_card, ?_⟩
    have hX_diff : Qof i \ X = core (Qof i) := by
      dsimp [X]
      exact Finset.sdiff_sdiff_eq_self hcore_sub_i
    have hY_diff : Qof j \ Y = e := by
      dsimp [Y]
      exact Finset.sdiff_sdiff_eq_self hesub
    rw [hbundle i, hbundle j, hX_diff, hY_diff]
    exact le_trans hele (hQof_owner i)
