import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleBoundaryBlocks
import AFTD.Kb.GameTheoryEconomics.BalancedTripleNoFiveSweep

/-!
# balanced_triple_disjoint_no_five

Topic: fair_division   Node: 5b831afb1950

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. The simultaneous one-spare test at two matching ranks. Experiments 91343, 91355, 91368, 91539 and 91625. See blocks.md and sweep.md.

Let n be positive and H,L be disjoint families of triples on 4n points. Suppose neither has a matching of size n. Suppose each five-element set contains at least one triple outside H. Then some matching M of n triples avoids L and has the following property. For each e in M, at most one point d outside all members of M makes all triples in the four-set formed by adjoining d to e members of H.
-/

theorem balanced_triple_disjoint_no_five (n : ℕ) (hn : 0 < n)
    (H L : Finset (Fin (4*n)) → Prop)
    (sep : ∀ e : Finset (Fin (4*n)), e.card = 3 → H e → ¬ L e)
    (rank : ∀ P, P = H ∨ P = L → ∀ M : Finset (Finset (Fin (4*n))),
      (∀ e ∈ M, e.card = 3 ∧ P e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n)
    (miss : ∀ A : Finset (Fin (4*n)), A.card = 5 → ∃ T ⊆ A, T.card = 3 ∧ ¬ H T) :
    ∃ M : Finset (Finset (Fin (4*n))), M.card = n ∧
      (∀ e ∈ M, e.card = 3 ∧ ¬ L e) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      ∀ e ∈ M, ∀ d u : Fin (4*n), (∀ g ∈ M, d ∉ g) → (∀ g ∈ M, u ∉ g) →
        (∀ T ⊆ insert d e, T.card = 3 → H T) →
        (∀ T ⊆ insert u e, T.card = 3 → H T) → d = u := by
  classical
  have sz : (Finset.univ : Finset (Fin (4*n))).card = 4 * n := by
    rw [Finset.card_univ, Fintype.card_fin]
  have r : ∀ P, P = H ∨ P = L → ∀ M : Finset (Finset (Fin (4*n))),
      (∀ e ∈ M, e.card = 3 ∧ e ⊆ Finset.univ ∧ P e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n := by
    intro P hP M hM hdisj
    apply rank P hP M (fun e he => ⟨(hM e he).1, (hM e he).2.2⟩) hdisj
  obtain ⟨A, hAc, -, hAdisj, hAQ⟩ := balanced_triple_boundary_blocks n Finset.univ sz H L r
  have hchoice : ∀ Q ∈ A, ∃ e : Finset (Fin (4*n)), e ⊆ Q ∧ e.card = 3 ∧ ¬ L e := by
    intro Q hQ
    rcases (hAQ Q hQ).2 with ⟨⟨e, heQ, hec, heH⟩, -⟩ | ⟨e, heQ, hec, heH, heL⟩
    · exact ⟨e, heQ, hec, sep e hec heH⟩
    · exact ⟨e, heQ, hec, heL⟩
  choose! f hfQ hfc hfL using hchoice
  let M₀ := A.image f
  have hM₀_card : M₀.card = n := by
    have hinj : ∀ Q₁ ∈ A, ∀ Q₂ ∈ A, f Q₁ = f Q₂ → Q₁ = Q₂ := by
      intro Q₁ hQ₁ Q₂ hQ₂ hf
      by_contra hne
      have hd : Disjoint Q₁ Q₂ := hAdisj Q₁ hQ₁ Q₂ hQ₂ hne
      have hsub1 : f Q₁ ⊆ Q₁ := hfQ Q₁ hQ₁
      have hsub2 : f Q₂ ⊆ Q₂ := hfQ Q₂ hQ₂
      have hnonempty : (f Q₁).Nonempty := Finset.card_pos.mp (by rw [hfc Q₁ hQ₁]; decide)
      obtain ⟨x, hx⟩ := hnonempty
      have hx1 : x ∈ Q₁ := hsub1 hx
      have hx2 : x ∈ Q₂ := hsub2 (hf ▸ hx)
      exact Finset.disjoint_left.mp hd hx1 hx2
    rw [Finset.card_image_of_injOn hinj, hAc]
  have hM₀_prop : ∀ e ∈ M₀, e.card = 3 ∧ ¬ L e := by
    intro e he
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hfc Q hQ, hfL Q hQ⟩
  have hM₀_disj : ∀ e ∈ M₀, ∀ f ∈ M₀, e ≠ f → Disjoint e f := by
    intro e he e' he' hne
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp he'
    have hQQ' : Q ≠ Q' := fun h => hne (by rw [h])
    exact Disjoint.mono (hfQ Q hQ) (hfQ Q' hQ') (hAdisj Q hQ Q' hQ' hQQ')
  let Matchings := Finset.univ.filter fun M : Finset (Finset (Fin (4*n))) =>
    M.card = n ∧ (∀ e ∈ M, e.card = 3 ∧ ¬ L e) ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)
  have hM₀_in : M₀ ∈ Matchings := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ M₀, hM₀_card, hM₀_prop, hM₀_disj⟩
  obtain ⟨M, hM_in, hM_max⟩ := Finset.exists_max_image Matchings (fun M => (M.filter H).card) ⟨M₀, hM₀_in⟩
  rw [Finset.mem_filter] at hM_in
  obtain ⟨-, hM_card, hM_prop, hM_disj⟩ := hM_in
  let MH := M.filter H
  let M0 := M.filter (fun e => ¬ H e)
  let U := M0.biUnion id
  have hMH_card : MH.card < n := by
    apply rank H (Or.inl rfl) MH
    · intro e he; rw [Finset.mem_filter] at he; exact ⟨(hM_prop e he.1).1, he.2⟩
    · intro e he f hf hne; rw [Finset.mem_filter] at he hf; exact hM_disj e he.1 f hf.1 hne
  have hM_union : M = MH ∪ M0 := by
    ext e; simp only [MH, M0, Finset.mem_union, Finset.mem_filter]; tauto
  have hM_disj_filter : Disjoint MH M0 := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
  have hsum : MH.card + M0.card = n := by
    rw [← Finset.card_union_of_disjoint hM_disj_filter, ← hM_union, hM_card]
  let H' := fun T : Finset (Fin (4*n)) => H T ∧ Disjoint T U
  have miss' : ∀ A : Finset (Fin (4*n)), A.card = 5 → ∃ T ⊆ A, T.card = 3 ∧ ¬ H' T := by
    intro A hA
    obtain ⟨T, hTA, hTc, hnc⟩ := miss A hA
    exact ⟨T, hTA, hTc, fun h => hnc h.1⟩
  obtain ⟨M'H, hM'H_prop, hM'H_disj, hM'H_max, hM'H_sweep⟩ := balanced_triple_no_five_sweep H' miss'
  have hMH_disj_U : ∀ e ∈ MH, Disjoint e U := by
    intro e he
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨g, hg, hx_in_g⟩ := hy
    rw [Finset.mem_filter] at he hg
    have hne : e ≠ g := by rintro rfl; exact hg.2 he.2
    have hd := hM_disj e he.1 g hg.1 hne
    exact Finset.disjoint_left.mp hd hx hx_in_g
  have hMH_le_M'H : MH.card ≤ M'H.card := by
    apply hM'H_max MH
    · intro e he
      rw [Finset.mem_filter] at he
      exact ⟨(hM_prop e he.1).1, he.2, hMH_disj_U e (Finset.mem_filter.mpr he)⟩
    · intro e he f hf hne
      rw [Finset.mem_filter] at he hf
      exact hM_disj e he.1 f hf.1 hne
  have hM'H_le_MH : M'H.card ≤ MH.card := by
    by_contra! hlt
    have hk_le : MH.card + 1 ≤ M'H.card := hlt
    obtain ⟨N', hN'_sub, hN'_card⟩ := Finset.exists_subset_card_eq hk_le
    have hM0'_le : n - (MH.card + 1) ≤ M0.card := by omega
    obtain ⟨M0', hM0'_sub, hM0'_card⟩ := Finset.exists_subset_card_eq hM0'_le
    let K := N' ∪ M0'
    have hN'_disj_U : ∀ e ∈ N', Disjoint e U := fun e he => (hM'H_prop e (hN'_sub he)).2.2
    have hM0'_sub_U : ∀ g ∈ M0', g ⊆ U := fun g hg => Finset.subset_biUnion_of_mem id (hM0'_sub hg)
    have hN'_M0'_disj : ∀ e ∈ N', ∀ g ∈ M0', Disjoint e g := by
      intro e he g hg
      exact Disjoint.mono_right (hM0'_sub_U g hg) (hN'_disj_U e he)
    have hN'_M0'_disj_sets : Disjoint N' M0' := by
      rw [Finset.disjoint_left]
      intro e he hg
      have hg_card : e.card = 3 := (hM_prop e (Finset.mem_filter.mp (hM0'_sub hg)).1).1
      have he_disj_e := hN'_M0'_disj e he e hg
      rw [Finset.disjoint_self_iff_empty] at he_disj_e
      rw [he_disj_e] at hg_card
      contradiction
    have hK_card : K.card = n := by
      rw [Finset.card_union_of_disjoint hN'_M0'_disj_sets, hN'_card, hM0'_card]
      omega
    have hK_prop : ∀ e ∈ K, e.card = 3 ∧ ¬ L e := by
      intro e he
      rcases Finset.mem_union.mp he with heN' | heM0'
      · have h3 := (hM'H_prop e (hN'_sub heN')).1
        have hH := (hM'H_prop e (hN'_sub heN')).2.1
        exact ⟨h3, sep e h3 hH⟩
      · have heM := hM0'_sub heM0'
        rw [Finset.mem_filter] at heM
        exact hM_prop e heM.1
    have hK_disj : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → Disjoint e f := by
      intro e he f hf hne
      rcases Finset.mem_union.mp he with heN' | heM0' <;>
      rcases Finset.mem_union.mp hf with hfN' | hfM0'
      · exact hM'H_disj e (hN'_sub heN') f (hN'_sub hfN') hne
      · exact hN'_M0'_disj e heN' f hfM0'
      · exact (hN'_M0'_disj f hfN' e heM0').symm
      · exact hM_disj e (Finset.mem_filter.mp (hM0'_sub heM0')).1 f (Finset.mem_filter.mp (hM0'_sub hfM0')).1 hne
    have hK_in : K ∈ Matchings := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ K, hK_card, hK_prop, hK_disj⟩
    have hK_H : N' ⊆ K.filter H := by
      intro e he
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_left M0' he, (hM'H_prop e (hN'_sub he)).2.1⟩
    have hN'_le_KH : N'.card ≤ (K.filter H).card := Finset.card_le_card hK_H
    have hmax := hM_max K hK_in
    have : (M.filter H).card = MH.card := rfl
    omega
  have hM'H_eq : M'H.card = MH.card := le_antisymm hM'H_le_MH hMH_le_M'H
  have hM'H_M0_disj : ∀ e ∈ M'H, ∀ g ∈ M0, Disjoint e g := by
    intro e he g hg
    have heU : Disjoint e U := (hM'H_prop e he).2.2
    have hgU : g ⊆ U := Finset.subset_biUnion_of_mem id hg
    exact Disjoint.mono_right hgU heU
  have hM'H_M0_disj_sets : Disjoint M'H M0 := by
    rw [Finset.disjoint_left]
    intro e he hg
    have hg_card : e.card = 3 := (hM_prop e (Finset.mem_filter.mp hg).1).1
    have he_disj_e := hM'H_M0_disj e he e hg
    rw [Finset.disjoint_self_iff_empty] at he_disj_e
    rw [he_disj_e] at hg_card
    contradiction
  let M_final := M'H ∪ M0
  refine ⟨M_final, ?_, ?_, ?_, ?_⟩
  · show M_final.card = n
    rw [Finset.card_union_of_disjoint hM'H_M0_disj_sets, hM'H_eq]
    exact hsum
  · intro e he
    rcases Finset.mem_union.mp he with heM'H | heM0
    · have h3 := (hM'H_prop e heM'H).1
      have hH := (hM'H_prop e heM'H).2.1
      exact ⟨h3, sep e h3 hH⟩
    · exact hM_prop e (Finset.mem_filter.mp heM0).1
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with heM'H | heM0 <;>
    rcases Finset.mem_union.mp hf with hfM'H | hfM0
    · exact hM'H_disj e heM'H f hfM'H hne
    · exact hM'H_M0_disj e heM'H f hfM0
    · exact (hM'H_M0_disj f hfM'H e heM0).symm
    · exact hM_disj e (Finset.mem_filter.mp heM0).1 f (Finset.mem_filter.mp hfM0).1 hne
  · intro e he d u hd hu htd htu
    have he_not_M0 : e ∉ M0 := by
      intro heM0
      have he_card : e.card = 3 := (hM_prop e (Finset.mem_filter.mp heM0).1).1
      have he_not_H : ¬ H e := (Finset.mem_filter.mp heM0).2
      have he_sub : e ⊆ insert d e := Finset.subset_insert d e
      have he_H : H e := htd e he_sub he_card
      exact he_not_H he_H
    have he_M'H : e ∈ M'H := by
      rcases Finset.mem_union.mp he with h1 | h2
      · exact h1
      · exact False.elim (he_not_M0 h2)
    have hd_out : ∀ g ∈ M'H, d ∉ g := fun g hg => hd g (Finset.mem_union_left M0 hg)
    have hu_out : ∀ g ∈ M'H, u ∉ g := fun g hg => hu g (Finset.mem_union_left M0 hg)
    have hd_not_U : d ∉ U := by
      intro hdU
      rw [Finset.mem_biUnion] at hdU
      obtain ⟨g, hg, hdg⟩ := hdU
      exact hd g (Finset.mem_union_right M'H hg) hdg
    have hu_not_U : u ∉ U := by
      intro huU
      rw [Finset.mem_biUnion] at huU
      obtain ⟨g, hg, hug⟩ := huU
      exact hu g (Finset.mem_union_right M'H hg) hug
    have he_disj_U : Disjoint e U := (hM'H_prop e he_M'H).2.2
    have htd' : ∀ T ⊆ insert d e, T.card = 3 → H' T := by
      intro T hTsub hTc
      refine ⟨htd T hTsub hTc, ?_⟩
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      subst hxy
      have hx_ins := hTsub hx
      rcases Finset.mem_insert.mp hx_ins with rfl | hx_e
      · exact hd_not_U hy
      · exact Finset.disjoint_left.mp he_disj_U hx_e hy
    have htu' : ∀ T ⊆ insert u e, T.card = 3 → H' T := by
      intro T hTsub hTc
      refine ⟨htu T hTsub hTc, ?_⟩
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy hxy
      subst hxy
      have hx_ins := hTsub hx
      rcases Finset.mem_insert.mp hx_ins with rfl | hx_e
      · exact hu_not_U hy
      · exact Finset.disjoint_left.mp he_disj_U hx_e hy
    exact hM'H_sweep e he_M'H d u hd_out hu_out htd' htu'
