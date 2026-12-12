import AFTD.Prelude

/-!
# rank_three_six_leaf_cover_has_two_fourfold_rows

Topic: graphs   Node: c889eac2a97d

Provenance: helper lemma.

For six leaves, if each belongs to at most two other centers, no other center meets five leaves, and every four leaves contain three meeting some other center, then two distinct centers each meet four leaves.
-/

private lemma rank_three_six_leaf_cover_has_two_fourfold_rows_aux_key {L : Type} [DecidableEq L] {U R A S P1 P2 : Finset L}
    (hU : A ∪ R = U) (hAc : A.card = 2)
    (hSU : S ⊆ U) (hSc : S.card = 3)
    (hP1c : P1.card = 2) (hP2c : P2.card = 2)
    (hne : P1 ≠ P2)
    (hS1 : S ⊆ A ∪ P1) (hS2 : S ⊆ A ∪ P2) :
    ∃ x ∈ R, S = A ∪ {x} := by
  have hQsubR : S \ A ⊆ R := by
    intro l hl
    rw [Finset.mem_sdiff] at hl
    have hthis : l ∈ A ∪ R := by rw [hU]; exact hSU hl.1
    rw [Finset.mem_union] at hthis
    rcases hthis with h | h
    · exact absurd h hl.2
    · exact h
  have hQsub1 : S \ A ⊆ P1 := by
    intro l hl
    rw [Finset.mem_sdiff] at hl
    have hthis : l ∈ A ∪ P1 := hS1 hl.1
    rw [Finset.mem_union] at hthis
    rcases hthis with h | h
    · exact absurd h hl.2
    · exact h
  have hQsub2 : S \ A ⊆ P2 := by
    intro l hl
    rw [Finset.mem_sdiff] at hl
    have hthis : l ∈ A ∪ P2 := hS2 hl.1
    rw [Finset.mem_union] at hthis
    rcases hthis with h | h
    · exact absurd h hl.2
    · exact h
  have hQle2 : (S \ A).card ≤ 2 := le_trans (Finset.card_le_card hQsub1) hP1c.le
  have hQge1 : 1 ≤ (S \ A).card := by
    rw [Finset.card_sdiff]
    have hle : (A ∩ S).card ≤ 2 := by
      have h2 : (A ∩ S).card ≤ A.card := Finset.card_le_card (Finset.inter_subset_left : A ∩ S ⊆ A)
      omega
    omega
  have hQne2 : (S \ A).card ≠ 2 := by
    intro h2
    have hQP1 : S \ A = P1 := Finset.eq_of_subset_of_card_le hQsub1 (by omega)
    have hQP2 : S \ A = P2 := Finset.eq_of_subset_of_card_le hQsub2 (by omega)
    exact hne (hQP1.symm.trans hQP2)
  have hQcard : (S \ A).card = 1 := by omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hQcard
  have hxmem : x ∈ S \ A := by rw [hx]; simp
  have hxR : x ∈ R := hQsubR hxmem
  refine ⟨x, hxR, ?_⟩
  have hIntA : S ∩ A = A := by
    apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_right)
    have hsum := Finset.card_inter_add_card_sdiff S A
    omega
  rw [← Finset.sdiff_union_inter S A, hx, hIntA]
  exact Finset.union_comm _ _

private lemma rank_three_six_leaf_cover_has_two_fourfold_rows_aux_filter {L : Type} [DecidableEq L] {R A S : Finset L} {x : L}
    (hRA : Disjoint A R) (hxR : x ∈ R) (hS : S = A ∪ {x}) :
    (R.powersetCard 2).filter (fun P => S ⊆ A ∪ P) = (R.powersetCard 2).filter (fun P => x ∈ P) := by
  apply Finset.filter_congr
  intro P hP
  rw [Finset.mem_powersetCard] at hP
  obtain ⟨hPR, hPc⟩ := hP
  have hxA : x ∉ A := fun hx => (Finset.disjoint_left.mp hRA hx) hxR
  rw [hS]
  constructor
  · intro h
    have h' : x ∈ A ∪ P := h (by simp)
    rw [Finset.mem_union] at h'
    rcases h' with h'' | h''
    · exact absurd h'' hxA
    · exact h''
  · intro hx y hy
    rw [Finset.mem_union] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl hy
    · rw [Finset.mem_singleton] at hy
      subst hy
      exact Or.inr hx

private lemma rank_three_six_leaf_cover_has_two_fourfold_rows_aux_avoiding {L : Type} [DecidableEq L] {R : Finset L} {x : L}
    (hR : R.card = 4) (hx : x ∈ R) :
    ((R.erase x).powersetCard 2 ⊆ R.powersetCard 2) ∧
    (∀ P ∈ (R.erase x).powersetCard 2, x ∉ P) ∧
    ((R.erase x).powersetCard 2).card = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.powersetCard_mono (Finset.erase_subset x R)
  · intro P hP
    rw [Finset.mem_powersetCard] at hP
    exact fun hxP => (Finset.mem_erase.mp (hP.1 hxP)).1 rfl
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx, hR]
    decide

private lemma rank_three_six_leaf_cover_has_two_fourfold_rows_aux_avoiding_two {L : Type} [DecidableEq L] {R : Finset L}
    (hR : R.card = 4) {x1 x2 : L} (_hx1 : x1 ∈ R) (_hx2 : x2 ∈ R) :
    ∃ P ∈ R.powersetCard 2, x1 ∉ P ∧ x2 ∉ P := by
  have hpaircard : (({x1, x2} : Finset L)).card ≤ 2 := Finset.card_le_two
  have h2 : 2 ≤ (R \ ({x1, x2} : Finset L)).card := by
    rw [Finset.card_sdiff]
    have hle : (({x1, x2} : Finset L) ∩ R).card ≤ 2 :=
      le_trans (Finset.card_le_card (Finset.inter_subset_left)) hpaircard
    omega
  obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq h2
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    exact ⟨hPsub.trans Finset.sdiff_subset, hPc⟩
  · intro h
    have hmem := hPsub h
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self x1 {x2})
  · intro h
    have hmem := hPsub h
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))

private lemma rank_three_six_leaf_cover_has_two_fourfold_rows_caseA {H L : Type} [DecidableEq H] [DecidableEq L]
    (U : Finset L) (F : L → Finset H) (six : U.card = 6)
    (no4 : ∀ w, (U.filter (fun l => w ∈ F l)).card ≤ 3)
    (cover : ∀ T ⊆ U, T.card = 4 → ∃ w, 3 ≤ (T.filter (fun l => w ∈ F l)).card)
    (hT3le : ((U.biUnion F).filter (fun w => (U.filter (fun l => w ∈ F l)).card = 3)).card ≤ 4) :
    False := by
  classical
  set S : H → Finset L := fun w => U.filter (fun l => w ∈ F l) with hS
  set W : Finset H := U.biUnion F with hW
  set T3 : Finset H := W.filter (fun w => (S w).card = 3) with hT3
  set G : H → Finset (Finset L) := fun w => (U.powersetCard 4).filter (fun T => S w ⊆ T) with hG
  have hSsub : ∀ w, S w ⊆ U := fun w => Finset.filter_subset _ _
  have hcov : U.powersetCard 4 ⊆ T3.biUnion G := by
    intro T hT
    have hTmem : T ∈ U.powersetCard 4 := hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨hTU, hTcard⟩ := hT
    obtain ⟨w, hw3⟩ := cover T hTU hTcard
    have hsubS : T.filter (fun l => w ∈ F l) ⊆ S w := by
      rw [hS]; exact Finset.filter_subset_filter _ hTU
    have hcardS : 3 ≤ (S w).card := le_trans hw3 (Finset.card_le_card hsubS)
    have hno4 : (S w).card ≤ 3 := no4 w
    have hSw3 : (S w).card = 3 := by omega
    have hfilEq : T.filter (fun l => w ∈ F l) = S w := by
      apply Finset.eq_of_subset_of_card_le hsubS
      omega
    have hSwT : S w ⊆ T := by
      rw [← hfilEq]; exact Finset.filter_subset _ _
    have hwW : w ∈ W := by
      rw [hW]
      have hne : (S w).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨l, hl⟩ := hne
      rw [hS] at hl
      rw [Finset.mem_filter] at hl
      exact Finset.mem_biUnion.mpr ⟨l, hl.1, hl.2⟩
    have hwT3 : w ∈ T3 := by
      rw [hT3]; exact Finset.mem_filter.mpr ⟨hwW, hSw3⟩
    rw [Finset.mem_biUnion]
    exact ⟨w, hwT3, by rw [hG]; exact Finset.mem_filter.mpr ⟨hTmem, hSwT⟩⟩
  have hGle : ∀ w ∈ T3, (G w).card ≤ 3 := by
    intro w hw
    rw [hT3] at hw
    simp only [Finset.mem_filter] at hw
    have hSw3 : (S w).card = 3 := hw.2
    have himg : G w ⊆ (U \ S w).image (fun x => insert x (S w)) := by
      intro T hT
      rw [hG] at hT
      simp only [Finset.mem_filter] at hT
      obtain ⟨hTin, hSsubT⟩ := hT
      rw [Finset.mem_powersetCard] at hTin
      obtain ⟨hTU, hTcard⟩ := hTin
      have hd : (T \ S w).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSsubT]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
      have hxmem : x ∈ T \ S w := by rw [hx]; simp
      rw [Finset.mem_sdiff] at hxmem
      rw [Finset.mem_image]
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_sdiff]; exact ⟨hTU hxmem.1, hxmem.2⟩
      · have hun : S w ∪ (T \ S w) = T := Finset.union_sdiff_of_subset hSsubT
        rw [hx] at hun
        rw [← hun, Finset.insert_eq]
        exact Finset.union_comm _ _
    calc (G w).card ≤ ((U \ S w).image (fun x => insert x (S w))).card := Finset.card_le_card himg
      _ ≤ (U \ S w).card := Finset.card_image_le
      _ = 3 := by rw [Finset.card_sdiff_of_subset (hSsub w)]; omega
  have h1 : (U.powersetCard 4).card ≤ (T3.biUnion G).card := Finset.card_le_card hcov
  have h2 : (T3.biUnion G).card ≤ ∑ w ∈ T3, (G w).card := Finset.card_biUnion_le
  have h3 : ∑ w ∈ T3, (G w).card ≤ ∑ w ∈ T3, (3:ℕ) := Finset.sum_le_sum hGle
  have h4 : ∑ w ∈ T3, (3:ℕ) = 3 * T3.card := by
    rw [Finset.sum_const, smul_eq_mul]; ring
  have h15 : (U.powersetCard 4).card = 15 := by
    rw [Finset.card_powersetCard, six]; decide
  omega

private lemma rank_three_six_leaf_cover_has_two_fourfold_rows_caseB {H L : Type} [DecidableEq H] [DecidableEq L]
    (U : Finset L) (F : L → Finset H) (six : U.card = 6)
    (row_bound : ∀ w, (U.filter (fun l => w ∈ F l)).card ≤ 4)
    (cover : ∀ T ⊆ U, T.card = 4 → ∃ w, 3 ≤ (T.filter (fun l => w ∈ F l)).card)
    (w0 : H)
    (hT4 : ((U.biUnion F).filter (fun w => (U.filter (fun l => w ∈ F l)).card = 4)) = {w0})
    (hT3le2 : ((U.biUnion F).filter (fun w => (U.filter (fun l => w ∈ F l)).card = 3)).card ≤ 2) :
    False := by
  classical
  set S : H → Finset L := fun w => U.filter (fun l => w ∈ F l) with hS
  set W : Finset H := U.biUnion F with hW
  set T3 : Finset H := W.filter (fun w => (S w).card = 3) with hT3
  set T4 : Finset H := W.filter (fun w => (S w).card = 4) with hT4def
  have hSsub : ∀ w, S w ⊆ U := fun w => Finset.filter_subset _ _
  have hw0T4 : w0 ∈ T4 := by rw [show T4 = {w0} from hT4]; simp
  have hw0card : (S w0).card = 4 := by
    rw [hT4def] at hw0T4; exact (Finset.mem_filter.mp hw0T4).2
  set R : Finset L := S w0 with hRdef
  set A : Finset L := U \ R with hAdef
  have hRcard : R.card = 4 := hw0card
  have hRsub : R ⊆ U := hSsub w0
  have hAcard : A.card = 2 := by
    rw [hAdef, Finset.card_sdiff_of_subset hRsub]; omega
  have hAdisj : Disjoint A R := by
    rw [Finset.disjoint_left]; intro y hy hyR
    rw [hAdef, Finset.mem_sdiff] at hy; exact hy.2 hyR
  have hARunion : A ∪ R = U := by
    rw [hAdef]; exact Finset.sdiff_union_of_subset hRsub
  have hcov2 : ∀ P ∈ R.powersetCard 2, ∃ w ∈ T3, S w ⊆ A ∪ P := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨hPR, hPc⟩ := hP
    have hTsub : A ∪ P ⊆ U := Finset.union_subset Finset.sdiff_subset (hPR.trans hRsub)
    have hdisjAP : Disjoint A P := hAdisj.mono_right hPR
    have hTcard : (A ∪ P).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisjAP, hAcard, hPc]
    obtain ⟨w, hw3⟩ := cover (A ∪ P) hTsub hTcard
    have hsubS : (A ∪ P).filter (fun l => w ∈ F l) ⊆ S w := by
      rw [hS]; exact Finset.filter_subset_filter _ hTsub
    have hSge : 3 ≤ (S w).card := le_trans hw3 (Finset.card_le_card hsubS)
    have hSpos : 0 < (S w).card := by omega
    have hwW : w ∈ W := by
      rw [hW]
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hSpos
      rw [hS] at hl; rw [Finset.mem_filter] at hl
      exact Finset.mem_biUnion.mpr ⟨l, hl.1, hl.2⟩
    have hwne : w ≠ w0 := by
      intro hweq
      have hsubP : (A ∪ P).filter (fun l => w0 ∈ F l) ⊆ P := by
        intro l hl
        rw [Finset.mem_filter] at hl
        obtain ⟨hlT, hlw⟩ := hl
        have hlR : l ∈ R := by
          rw [hRdef, hS, Finset.mem_filter]
          exact ⟨hTsub hlT, hlw⟩
        rw [Finset.mem_union] at hlT
        rcases hlT with hlA | hlP
        · rw [hAdef, Finset.mem_sdiff] at hlA; exact absurd hlR hlA.2
        · exact hlP
      have hle := Finset.card_le_card hsubP
      rw [hweq] at hw3
      omega
    have hne4 : (S w).card ≠ 4 := by
      intro h4
      have : w ∈ T4 := by rw [hT4def]; exact Finset.mem_filter.mpr ⟨hwW, h4⟩
      rw [show T4 = {w0} from hT4] at this
      rw [Finset.mem_singleton] at this
      exact hwne this
    have hSwle : (S w).card ≤ 4 := row_bound w
    have hScard3 : (S w).card = 3 := by omega
    have hwT3 : w ∈ T3 := by rw [hT3]; exact Finset.mem_filter.mpr ⟨hwW, hScard3⟩
    refine ⟨w, hwT3, ?_⟩
    have hfilEq : (A ∪ P).filter (fun l => w ∈ F l) = S w := by
      apply Finset.eq_of_subset_of_card_le hsubS
      omega
    rw [← hfilEq]
    exact Finset.filter_subset _ _
  set HP : H → Finset (Finset L) := fun w => (R.powersetCard 2).filter (fun P => S w ⊆ A ∪ P) with hHP
  have hcovHP : ∀ P ∈ R.powersetCard 2, ∃ w ∈ T3, P ∈ HP w := by
    intro P hP
    obtain ⟨w, hwT3, hwP⟩ := hcov2 P hP
    exact ⟨w, hwT3, by rw [hHP]; exact Finset.mem_filter.mpr ⟨hP, hwP⟩⟩
  have hkey : ∀ w ∈ T3, (∃ P1 ∈ HP w, ∃ P2 ∈ HP w, P1 ≠ P2) → ∃ x ∈ R, S w = A ∪ {x} := by
    intro w hwT3 hex
    obtain ⟨P1, hP1, P2, hP2, hne⟩ := hex
    have hScard3 : (S w).card = 3 := by
      rw [hT3] at hwT3; exact (Finset.mem_filter.mp hwT3).2
    rw [hHP] at hP1 hP2
    have hP1mem : P1 ∈ R.powersetCard 2 := (Finset.mem_filter.mp hP1).1
    have hP2mem : P2 ∈ R.powersetCard 2 := (Finset.mem_filter.mp hP2).1
    have hS1 : S w ⊆ A ∪ P1 := (Finset.mem_filter.mp hP1).2
    have hS2 : S w ⊆ A ∪ P2 := (Finset.mem_filter.mp hP2).2
    exact rank_three_six_leaf_cover_has_two_fourfold_rows_aux_key hARunion hAcard (hSsub w) hScard3
      (Finset.mem_powersetCard.mp hP1mem).2 (Finset.mem_powersetCard.mp hP2mem).2 hne hS1 hS2
  have hR2card : (R.powersetCard 2).card = 6 := by
    rw [Finset.card_powersetCard, hRcard]; decide
  have hP0 : (R.powersetCard 2).Nonempty := Finset.card_pos.mp (by rw [hR2card]; decide)
  have hT3ne : T3.Nonempty := by
    obtain ⟨P0, hP0mem⟩ := hP0
    obtain ⟨w, hwT3, _⟩ := hcov2 P0 hP0mem
    exact ⟨w, hwT3⟩
  have hcases : T3.card = 1 ∨ T3.card = 2 := by
    have hpos := hT3ne.card_pos
    omega
  rcases hcases with h1 | h2
  · obtain ⟨w1, hT3eq⟩ := Finset.card_eq_one.mp h1
    have hw1 : w1 ∈ T3 := by rw [hT3eq]; simp
    have hHPeq : HP w1 = R.powersetCard 2 := by
      apply Finset.Subset.antisymm
      · intro P hP
        rw [hHP] at hP
        exact (Finset.mem_filter.mp hP).1
      · intro P hP
        obtain ⟨w, hwT3, hwHP⟩ := hcovHP P hP
        rw [hT3eq, Finset.mem_singleton] at hwT3
        rw [hwT3] at hwHP; exact hwHP
    have hcardHP : (HP w1).card = 6 := by rw [hHPeq, hR2card]
    have htwo : ∃ P1 ∈ HP w1, ∃ P2 ∈ HP w1, P1 ≠ P2 :=
      Finset.one_lt_card.mp (by omega)
    obtain ⟨x1, hx1R, hSx1⟩ := hkey w1 hw1 htwo
    have hHPfilt1 : HP w1 = (R.powersetCard 2).filter (fun P => x1 ∈ P) := by
      rw [hHP]; exact rank_three_six_leaf_cover_has_two_fourfold_rows_aux_filter hAdisj hx1R hSx1
    obtain ⟨hAsub, hAavoid, hAcard3⟩ := rank_three_six_leaf_cover_has_two_fourfold_rows_aux_avoiding hRcard hx1R
    have hPex : ((R.erase x1).powersetCard 2).Nonempty :=
      Finset.card_pos.mp (by rw [hAcard3]; decide)
    obtain ⟨P, hPmem⟩ := hPex
    have hPR2 : P ∈ R.powersetCard 2 := hAsub hPmem
    have hPx1 : x1 ∉ P := hAavoid P hPmem
    have hPnotHP : P ∉ HP w1 := by
      rw [hHPfilt1, Finset.mem_filter]; exact fun h => hPx1 h.2
    obtain ⟨w, hwT3, hwHP⟩ := hcovHP P hPR2
    rw [hT3eq, Finset.mem_singleton] at hwT3
    rw [hwT3] at hwHP
    exact hPnotHP hwHP
  · obtain ⟨w1, w2, hwne, hT3eq⟩ := Finset.card_eq_two.mp h2
    have hw1 : w1 ∈ T3 := by rw [hT3eq]; simp
    have hw2 : w2 ∈ T3 := by rw [hT3eq]; simp
    by_cases hc1 : 2 ≤ (HP w1).card
    · obtain ⟨x1, hx1R, hSx1⟩ := hkey w1 hw1 (Finset.one_lt_card.mp (by omega))
      have hHPfilt1 : HP w1 = (R.powersetCard 2).filter (fun P => x1 ∈ P) := by
        rw [hHP]; exact rank_three_six_leaf_cover_has_two_fourfold_rows_aux_filter hAdisj hx1R hSx1
      by_cases hc2 : 2 ≤ (HP w2).card
      · obtain ⟨x2, hx2R, hSx2⟩ := hkey w2 hw2 (Finset.one_lt_card.mp (by omega))
        have hHPfilt2 : HP w2 = (R.powersetCard 2).filter (fun P => x2 ∈ P) := by
          rw [hHP]; exact rank_three_six_leaf_cover_has_two_fourfold_rows_aux_filter hAdisj hx2R hSx2
        obtain ⟨P, hPR2, hPx1, hPx2⟩ := rank_three_six_leaf_cover_has_two_fourfold_rows_aux_avoiding_two hRcard hx1R hx2R
        have hPnot1 : P ∉ HP w1 := by
          rw [hHPfilt1, Finset.mem_filter]; exact fun h => hPx1 h.2
        have hPnot2 : P ∉ HP w2 := by
          rw [hHPfilt2, Finset.mem_filter]; exact fun h => hPx2 h.2
        obtain ⟨w, hwT3, hwHP⟩ := hcovHP P hPR2
        rw [hT3eq, Finset.mem_insert, Finset.mem_singleton] at hwT3
        rcases hwT3 with h | h
        · rw [h] at hwHP; exact hPnot1 hwHP
        · rw [h] at hwHP; exact hPnot2 hwHP
      · have hc2' : (HP w2).card ≤ 1 := by omega
        obtain ⟨hAsub, hAavoid, hAcard3⟩ := rank_three_six_leaf_cover_has_two_fourfold_rows_aux_avoiding hRcard hx1R
        have hex : ∃ P ∈ (R.erase x1).powersetCard 2, P ∉ HP w2 := by
          by_contra hcon
          push_neg at hcon
          have hle : ((R.erase x1).powersetCard 2).card ≤ (HP w2).card := Finset.card_le_card hcon
          omega
        obtain ⟨P, hPmem, hPnot2⟩ := hex
        have hPR2 : P ∈ R.powersetCard 2 := hAsub hPmem
        have hPx1 : x1 ∉ P := hAavoid P hPmem
        have hPnot1 : P ∉ HP w1 := by
          rw [hHPfilt1, Finset.mem_filter]; exact fun h => hPx1 h.2
        obtain ⟨w, hwT3, hwHP⟩ := hcovHP P hPR2
        rw [hT3eq, Finset.mem_insert, Finset.mem_singleton] at hwT3
        rcases hwT3 with h | h
        · rw [h] at hwHP; exact hPnot1 hwHP
        · rw [h] at hwHP; exact hPnot2 hwHP
    · have hc1' : (HP w1).card ≤ 1 := by omega
      have hcovHP' : R.powersetCard 2 ⊆ HP w1 ∪ HP w2 := by
        intro P hP
        obtain ⟨w, hwT3, hwHP⟩ := hcovHP P hP
        rw [hT3eq, Finset.mem_insert, Finset.mem_singleton] at hwT3
        rcases hwT3 with h | h
        · rw [h] at hwHP; exact Finset.mem_union_left _ hwHP
        · rw [h] at hwHP; exact Finset.mem_union_right _ hwHP
      have h6 : (R.powersetCard 2).card ≤ (HP w1 ∪ HP w2).card := Finset.card_le_card hcovHP'
      have hunion : (HP w1 ∪ HP w2).card ≤ (HP w1).card + (HP w2).card := Finset.card_union_le _ _
      have hw2ge5 : 5 ≤ (HP w2).card := by omega
      obtain ⟨x2, hx2R, hSx2⟩ := hkey w2 hw2 (Finset.one_lt_card.mp (by omega))
      have hHPfilt2 : HP w2 = (R.powersetCard 2).filter (fun P => x2 ∈ P) := by
        rw [hHP]; exact rank_three_six_leaf_cover_has_two_fourfold_rows_aux_filter hAdisj hx2R hSx2
      obtain ⟨hAsub, hAavoid, hAcard3⟩ := rank_three_six_leaf_cover_has_two_fourfold_rows_aux_avoiding hRcard hx2R
      have hex : ∃ P ∈ (R.erase x2).powersetCard 2, P ∉ HP w1 := by
        by_contra hcon
        push_neg at hcon
        have hle : ((R.erase x2).powersetCard 2).card ≤ (HP w1).card := Finset.card_le_card hcon
        omega
      obtain ⟨P, hPmem, hPnot1⟩ := hex
      have hPR2 : P ∈ R.powersetCard 2 := hAsub hPmem
      have hPx2 : x2 ∉ P := hAavoid P hPmem
      have hPnot2 : P ∉ HP w2 := by
        rw [hHPfilt2, Finset.mem_filter]; exact fun h => hPx2 h.2
      obtain ⟨w, hwT3, hwHP⟩ := hcovHP P hPR2
      rw [hT3eq, Finset.mem_insert, Finset.mem_singleton] at hwT3
      rcases hwT3 with h | h
      · rw [h] at hwHP; exact hPnot1 hwHP
      · rw [h] at hwHP; exact hPnot2 hwHP

theorem rank_three_six_leaf_cover_has_two_fourfold_rows {H L : Type} [DecidableEq H] [DecidableEq L] (U : Finset L) (F : L → Finset H) (six : U.card = 6) (small : ∀ l ∈ U, (F l).card ≤ 2) (row_bound : ∀ w, (U.filter (fun l => w ∈ F l)).card ≤ 4) (cover : ∀ T ⊆ U, T.card = 4 → ∃ w, 3 ≤ (T.filter (fun l => w ∈ F l)).card) : ∃ w z, w ≠ z ∧ 4 ≤ (U.filter (fun l => w ∈ F l)).card ∧ 4 ≤ (U.filter (fun l => z ∈ F l)).card := by
  classical
  set S : H → Finset L := fun w => U.filter (fun l => w ∈ F l) with hS
  set W : Finset H := U.biUnion F with hW
  set T3 : Finset H := W.filter (fun w => (S w).card = 3) with hT3
  set T4 : Finset H := W.filter (fun w => (S w).card = 4) with hT4def
  have hSsub : ∀ w, S w ⊆ U := fun w => Finset.filter_subset _ _
  have hWsub : ∀ l ∈ U, F l ⊆ W := by
    intro l hl; rw [hW]; exact Finset.subset_biUnion_of_mem F hl
  have hdouble : ∑ w ∈ W, (S w).card = ∑ l ∈ U, (F l).card := by
    calc ∑ w ∈ W, (S w).card
        = ∑ w ∈ W, ∑ l ∈ U, (if w ∈ F l then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl; intro w hw
            rw [Finset.card_filter]
      _ = ∑ l ∈ U, ∑ w ∈ W, (if w ∈ F l then (1:ℕ) else 0) := Finset.sum_comm
      _ = ∑ l ∈ U, (F l).card := by
            apply Finset.sum_congr rfl; intro l hl
            rw [← Finset.card_filter]
            congr 1
            ext w
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨_, hw⟩; exact hw
            · intro hw; exact ⟨hWsub l hl hw, hw⟩
  have hle12 : ∑ l ∈ U, (F l).card ≤ 12 := by
    have h1 : ∑ l ∈ U, (F l).card ≤ ∑ l ∈ U, (2:ℕ) :=
      Finset.sum_le_sum (fun l hl => small l hl)
    have h2 : ∑ l ∈ U, (2:ℕ) = 12 := by
      rw [Finset.sum_const, smul_eq_mul]; omega
    omega
  have hinc : 3 * T3.card + 4 * T4.card ≤ ∑ w ∈ W, (S w).card := by
    have hT3eq : ∀ w ∈ T3, (S w).card = 3 := by
      intro w hw; rw [hT3] at hw; simp only [Finset.mem_filter] at hw; exact hw.2
    have hT4eq : ∀ w ∈ T4, (S w).card = 4 := by
      intro w hw; rw [hT4def] at hw; simp only [Finset.mem_filter] at hw; exact hw.2
    have hdisj : Disjoint T3 T4 := by
      rw [Finset.disjoint_left]; intro w hw3 hw4
      have h1 := hT3eq w hw3; have h2 := hT4eq w hw4; omega
    have hsub : T3 ∪ T4 ⊆ W := by
      intro w hw; rw [Finset.mem_union] at hw
      rcases hw with h | h
      · rw [hT3] at h; exact (Finset.mem_filter.mp h).1
      · rw [hT4def] at h; exact (Finset.mem_filter.mp h).1
    have hT3sum : ∑ w ∈ T3, (S w).card = 3 * T3.card := by
      rw [Finset.sum_congr rfl hT3eq, Finset.sum_const, smul_eq_mul]; ring
    have hT4sum : ∑ w ∈ T4, (S w).card = 4 * T4.card := by
      rw [Finset.sum_congr rfl hT4eq, Finset.sum_const, smul_eq_mul]; ring
    have hunion : ∑ w ∈ T3 ∪ T4, (S w).card = 3 * T3.card + 4 * T4.card := by
      rw [Finset.sum_union hdisj, hT3sum, hT4sum]
    have hle : ∑ w ∈ T3 ∪ T4, (S w).card ≤ ∑ w ∈ W, (S w).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    omega
  have hbound : 3 * T3.card + 4 * T4.card ≤ 12 := by omega
  by_contra hgoal
  have hT4le1 : T4.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hT4def] at ha hb
    have hacard : (S a).card = 4 := (Finset.mem_filter.mp ha).2
    have hbcard : (S b).card = 4 := (Finset.mem_filter.mp hb).2
    by_contra hne
    exact hgoal ⟨a, b, hne, hacard.ge, hbcard.ge⟩
  have hcases : T4.card = 0 ∨ T4.card = 1 := by omega
  rcases hcases with h0 | h1
  · have hT4empty : T4 = ∅ := Finset.card_eq_zero.mp h0
    have hno4 : ∀ w, (S w).card ≤ 3 := by
      intro w
      by_cases hw : w ∈ W
      · have hw4 : (S w).card ≠ 4 := by
          intro h4
          have : w ∈ T4 := by rw [hT4def]; exact Finset.mem_filter.mpr ⟨hw, h4⟩
          rw [hT4empty] at this; exact Finset.notMem_empty w this
        have hle : (S w).card ≤ 4 := row_bound w
        omega
      · have hSempty : S w = ∅ := by
          rw [← Finset.not_nonempty_iff_eq_empty]
          intro hne
          obtain ⟨l, hl⟩ := hne
          rw [hS] at hl; rw [Finset.mem_filter] at hl
          exact hw (by rw [hW]; exact Finset.mem_biUnion.mpr ⟨l, hl.1, hl.2⟩)
        rw [hSempty]; simp
    have hT3le' : T3.card ≤ 4 := by omega
    have hT3le : ((U.biUnion F).filter (fun w => (U.filter (fun l => w ∈ F l)).card = 3)).card ≤ 4 := by
      simpa only [hT3, hW, hS] using hT3le'
    exact rank_three_six_leaf_cover_has_two_fourfold_rows_caseA U F six hno4 cover hT3le
  · obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp h1
    have hT3le2' : T3.card ≤ 2 := by omega
    have hT4w0 : ((U.biUnion F).filter (fun w => (U.filter (fun l => w ∈ F l)).card = 4)) = {w0} := by
      simpa only [hT4def, hW, hS] using hw0
    have hT3le2e : ((U.biUnion F).filter (fun w => (U.filter (fun l => w ∈ F l)).card = 3)).card ≤ 2 := by
      simpa only [hT3, hW, hS] using hT3le2'
    exact rank_three_six_leaf_cover_has_two_fourfold_rows_caseB U F six row_bound cover w0 hT4w0 hT3le2e
