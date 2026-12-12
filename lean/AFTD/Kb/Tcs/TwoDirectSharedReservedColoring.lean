import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_shared_reserved_coloring

Topic: graphs   Node: 88d6a626bd26

Provenance: helper lemma.

Two nonempty groups of centers can be pinned on opposite sides when every row has enough protected leaves; protected leaves may be shared by pins on the same side, and two specified direct edges count against the error budgets unless already fixed within one pin group.
-/

open scoped Classical in
theorem two_direct_shared_reserved_coloring_penalty_le_ext
    {H : Type} [DecidableEq H] (R : Set H) (A D : Finset H) (a b i : H)
    (hA : ∀ x ∈ A, x ∈ R) (hD : ∀ x ∈ D, x ∉ R) :
    ImmuneOne2092.penalty R a b i ≤
      if (i = a ∨ i = b) ∧ ¬((a ∈ A ∧ b ∈ A) ∨ (a ∈ D ∧ b ∈ D)) then 1 else 0 := by
  unfold ImmuneOne2092.penalty
  by_cases h : (i = a ∨ i = b) ∧ ¬((a ∈ A ∧ b ∈ A) ∨ (a ∈ D ∧ b ∈ D))
  · rw [if_pos h]
    split_ifs <;> omega
  · rw [if_neg h]
    split_ifs with hpen
    · exfalso
      apply h
      refine ⟨hpen.1, ?_⟩
      intro hor
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · apply hpen.2
        rw [iff_true_intro (hA a ha), iff_true_intro (hA b hb)]
      · apply hpen.2
        rw [iff_false_intro (hD a ha), iff_false_intro (hD b hb)]
    · omega

open scoped Classical in
theorem two_direct_shared_reserved_coloring_penalty_in_R
    {H : Type} [DecidableEq H] (R : Set H) (a b i : H) (hir : i ∈ R) :
    ImmuneOne2092.penalty R a b i =
      if (i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R) then 1 else 0 := by
  unfold ImmuneOne2092.penalty
  by_cases h : (i = a ∨ i = b) ∧ ¬(a ∈ R ↔ b ∈ R)
  · rw [if_pos h]
    have h2 : (i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R) := by
      rcases h.1 with rfl | rfl
      · left; exact ⟨rfl, fun hb => h.2 (by rw [iff_true_intro hir, iff_true_intro hb])⟩
      · right; exact ⟨rfl, fun ha => h.2 (by rw [iff_true_intro ha, iff_true_intro hir])⟩
    rw [if_pos h2]
  · rw [if_neg h]
    have h2 : ¬((i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R)) := by
      intro h_or
      apply h
      rcases h_or with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · refine ⟨Or.inl rfl, ?_⟩
        rw [iff_true_intro hir, iff_false_intro hb]; simp
      · refine ⟨Or.inr rfl, ?_⟩
        rw [iff_false_intro ha, iff_true_intro hir]; simp
    rw [if_neg h2]

open scoped Classical in
theorem two_direct_shared_reserved_coloring_penalty_notin_R
    {H : Type} [DecidableEq H] (R : Set H) (a b i : H) (hir : i ∉ R) :
    ImmuneOne2092.penalty R a b i =
      if (i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R) then 1 else 0 := by
  unfold ImmuneOne2092.penalty
  by_cases h : (i = a ∨ i = b) ∧ ¬(a ∈ R ↔ b ∈ R)
  · rw [if_pos h]
    have h2 : (i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R) := by
      rcases h.1 with rfl | rfl
      · left; exact ⟨rfl, by by_contra hb; exact h.2 (by rw [iff_false_intro hir, iff_false_intro hb])⟩
      · right; exact ⟨rfl, by by_contra ha; exact h.2 (by rw [iff_false_intro ha, iff_false_intro hir])⟩
    rw [if_pos h2]
  · rw [if_neg h]
    have h2 : ¬((i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R)) := by
      intro h_or
      apply h
      rcases h_or with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · refine ⟨Or.inl rfl, ?_⟩
        rw [iff_false_intro hir, iff_true_intro hb]; simp
      · refine ⟨Or.inr rfl, ?_⟩
        rw [iff_true_intro ha, iff_false_intro hir]; simp
    rw [if_neg h2]

open scoped Classical in
theorem two_direct_shared_reserved_coloring_direct_split
    {H : Type} [DecidableEq H] (R : Set H) (a b i : H) :
    (if (i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R) then 1 else 0) +
    (if (i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R) then 1 else 0) =
    if (i = a ∨ i = b) then 1 else 0 := by
  by_cases hi : i = a ∨ i = b
  · rw [if_pos hi]
    by_cases ha : i = a
    · by_cases hb : b ∈ R
      · have h1 : ¬((i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R)) := by
          rintro (⟨-, hnb⟩ | ⟨hab, hna⟩)
          · exact hnb hb
          · rw [ha] at hab; rw [hab] at hna; exact hna hb
        have h2 : (i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R) := Or.inl ⟨ha, hb⟩
        rw [if_neg h1, if_pos h2]
      · have h1 : (i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R) := Or.inl ⟨ha, hb⟩
        have h2 : ¬((i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R)) := by
          rintro (⟨-, hnb⟩ | ⟨hab, hna⟩)
          · exact hb hnb
          · rw [ha] at hab; rw [hab] at hna; exact hb hna
        rw [if_pos h1, if_neg h2]
    · have hb : i = b := hi.resolve_left ha
      by_cases haR : a ∈ R
      · have h1 : ¬((i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R)) := by
          rintro (⟨hia, -⟩ | ⟨-, hna⟩)
          · exact ha hia
          · exact hna haR
        have h2 : (i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R) := Or.inr ⟨hb, haR⟩
        rw [if_neg h1, if_pos h2]
      · have h1 : (i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R) := Or.inr ⟨hb, haR⟩
        have h2 : ¬((i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R)) := by
          rintro (⟨hia, -⟩ | ⟨-, hna⟩)
          · exact ha hia
          · exact haR hna
        rw [if_pos h1, if_neg h2]
  · rw [if_neg hi]
    have h1 : ¬((i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R)) := fun h => hi (h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.1))
    have h2 : ¬((i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R)) := fun h => hi (h.elim (fun x => Or.inl x.1) (fun x => Or.inr x.1))
    rw [if_neg h1, if_neg h2]

open scoped Classical in
theorem two_direct_shared_reserved_coloring_leaf_paint_iff
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C A D : Finset H) (P : H → Finset L) (R : Set H)
    (hA : ∀ x ∈ A, x ∈ R) (hD : ∀ x ∈ D, x ∉ R)
    (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      (i ∈ A ∧ j ∈ A) ∨ (i ∈ D ∧ j ∈ D) ∨ Disjoint (P i) (P j))
    (i : H) (hi : i ∈ C) (e : L) (he : e ∈ P i) :
    (e ∈ ({x | ∃ j ∈ C, j ∈ R ∧ x ∈ P j} : Set L)) ↔ i ∈ R := by
  constructor
  · rintro ⟨j, hjC, hjR, hjP⟩
    by_contra hni
    have hne : i ≠ j := by rintro rfl; exact hni hjR
    rcases dis i hi j hjC hne with ⟨hiA, hjA⟩ | ⟨hiD, hjD⟩ | hdisj
    · exact hni (hA i hiA)
    · exact hD j hjD hjR
    · exact Finset.disjoint_left.mp hdisj he hjP
  · intro hiR
    exact ⟨i, hi, hiR, he⟩

open scoped Classical in
theorem two_direct_shared_reserved_coloring_errors_eq_sdiff
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C A D : Finset H) (N P : H → Finset L) (R : Set H)
    (hA : ∀ x ∈ A, x ∈ R) (hD : ∀ x ∈ D, x ∉ R)
    (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      (i ∈ A ∧ j ∈ A) ∨ (i ∈ D ∧ j ∈ D) ∨ Disjoint (P i) (P j))
    (i : H) (hi : i ∈ C) :
    ImmuneOne2092.errors N R {x | ∃ j ∈ C, j ∈ R ∧ x ∈ P j} i =
      {l ∈ N i \ P i | ¬(l ∈ {x | ∃ j ∈ C, j ∈ R ∧ x ∈ P j} ↔ i ∈ R)}.card := by
  unfold ImmuneOne2092.errors
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hlN, hlnot⟩
    refine ⟨⟨hlN, ?_⟩, hlnot⟩
    intro hlP
    apply hlnot
    exact (two_direct_shared_reserved_coloring_leaf_paint_iff C A D P R hA hD dis i hi l hlP)
  · rintro ⟨⟨hlN, -⟩, hlnot⟩
    exact ⟨hlN, hlnot⟩

open scoped Classical in
theorem two_direct_shared_reserved_coloring
  {H L : Type} [DecidableEq H] [DecidableEq L]
  (C A D : Finset H) (N P : H → Finset L) (a b c d : H)
  (asub : A ⊆ C) (dsub : D ⊆ C) (ad : Disjoint A D)
  (an : A.Nonempty) (dn : D.Nonempty)
  (own : ∀ i ∈ C, P i ⊆ N i)
  (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
    (i ∈ A ∧ j ∈ A) ∨ (i ∈ D ∧ j ∈ D) ∨ Disjoint (P i) (P j))
  (capacity : ∀ i ∈ C,
    (N i).card +
      (if (i = a ∨ i = b) ∧ ¬((a ∈ A ∧ b ∈ A) ∨ (a ∈ D ∧ b ∈ D)) then 1 else 0) +
      (if (i = c ∨ i = d) ∧ ¬((c ∈ A ∧ d ∈ A) ∨ (c ∈ D ∧ d ∈ D)) then 1 else 0) ≤
    (P i).card + (if i ∈ A ∨ i ∈ D then 2 else 5)) :
  ∃ (R : Set H) (B : Set L), (∀ i ∈ A, i ∈ R) ∧ (∀ i ∈ D, i ∉ R) ∧
    ∀ i ∈ C, ImmuneOne2092.errors N R B i +
      ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  let paint (R : Set H) : Set L := {e | ∃ j ∈ C, j ∈ R ∧ e ∈ P j}
  let dir1_red (R : Set H) (i : H) : ℕ := if (i = a ∧ b ∈ R) ∨ (i = b ∧ a ∈ R) then 1 else 0
  let dir1_blue (R : Set H) (i : H) : ℕ := if (i = a ∧ b ∉ R) ∨ (i = b ∧ a ∉ R) then 1 else 0
  let dir2_red (R : Set H) (i : H) : ℕ := if (i = c ∧ d ∈ R) ∨ (i = d ∧ c ∈ R) then 1 else 0
  let dir2_blue (R : Set H) (i : H) : ℕ := if (i = c ∧ d ∉ R) ∨ (i = d ∧ c ∉ R) then 1 else 0
  let leaves_red (R : Set H) (i : H) : ℕ := {e ∈ N i \ P i | e ∈ paint R}.card
  let leaves_blue (R : Set H) (i : H) : ℕ := {e ∈ N i \ P i | e ∉ paint R}.card
  let votes_red (R : Set H) (i : H) : ℕ := leaves_red R i + dir1_red R i + dir2_red R i
  let votes_blue (R : Set H) (i : H) : ℕ := leaves_blue R i + dir1_blue R i + dir2_blue R i
  let F : OrderHom (Set H) (Set H) :=
    { toFun := fun R => {i | i ∈ A ∨ (i ∉ D ∧ 3 ≤ votes_red R i)},
      monotone' := fun R R' hsub i hi => by
        rcases hi with hiA | ⟨hiD, h3⟩
        · exact Or.inl hiA
        · refine Or.inr ⟨hiD, ?_⟩
          have h1 : leaves_red R i ≤ leaves_red R' i := by
            apply Finset.card_le_card
            intro e he
            simp only [Finset.mem_filter] at he ⊢
            rcases he.2 with ⟨j, hjC, hjR, hjP⟩
            exact ⟨he.1, ⟨j, hjC, hsub hjR, hjP⟩⟩
          have h2 : dir1_red R i ≤ dir1_red R' i := by
            unfold dir1_red
            split_ifs with ha ha'
            · rfl
            · exfalso; apply ha'
              rcases ha with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
              · exact Or.inl ⟨rfl, hsub hb⟩
              · exact Or.inr ⟨rfl, hsub ha⟩
            · omega
            · rfl
          have h3' : dir2_red R i ≤ dir2_red R' i := by
            unfold dir2_red
            split_ifs with hc hc'
            · rfl
            · exfalso; apply hc'
              rcases hc with ⟨rfl, hd⟩ | ⟨rfl, hc⟩
              · exact Or.inl ⟨rfl, hsub hd⟩
              · exact Or.inr ⟨rfl, hsub hc⟩
            · omega
            · rfl
          dsimp [votes_red] at *
          omega }
  let R := OrderHom.lfp F
  let B := paint R
  have fixed : ∀ i, i ∈ R ↔ i ∈ A ∨ (i ∉ D ∧ 3 ≤ votes_red R i) := by
    intro i
    have hFR : F R = R := OrderHom.map_lfp F
    have hmem : (i ∈ R) = (i ∈ F R) := congr_arg (fun s => i ∈ s) hFR.symm
    exact hmem ▸ Iff.rfl
  have hA : ∀ i ∈ A, i ∈ R := fun i hi => (fixed i).mpr (Or.inl hi)
  have hD : ∀ i ∈ D, i ∉ R := by
    intro i hiD hir
    rcases (fixed i).mp hir with hiA | ⟨hniD, -⟩
    · exact Finset.disjoint_left.mp ad hiA hiD
    · exact hniD hiD
  refine ⟨R, B, hA, hD, fun i hi => ?_⟩
  have hext_pen1 := two_direct_shared_reserved_coloring_penalty_le_ext R A D a b i hA hD
  have hext_pen2 := two_direct_shared_reserved_coloring_penalty_le_ext R A D c d i hA hD
  have herr_eq := two_direct_shared_reserved_coloring_errors_eq_sdiff C A D N P R hA hD dis i hi
  have hown_card := Finset.card_sdiff_add_card_eq_card (own i hi)
  have hcap := capacity i hi
  by_cases hpin : i ∈ A ∨ i ∈ D
  · rw [if_pos hpin] at hcap
    have herr_le : ImmuneOne2092.errors N R B i ≤ (N i \ P i).card := by
      rw [herr_eq]
      exact Finset.card_filter_le _ _
    omega
  · rw [if_neg hpin] at hcap
    have hiA : i ∉ A := fun h => hpin (Or.inl h)
    have hiD : i ∉ D := fun h => hpin (Or.inr h)
    have hext1 : (if (i = a ∨ i = b) ∧ ¬((a ∈ A ∧ b ∈ A) ∨ (a ∈ D ∧ b ∈ D)) then 1 else 0) =
        if i = a ∨ i = b then 1 else 0 := by
      by_cases h : i = a ∨ i = b
      · rw [if_pos h, if_pos]
        refine ⟨h, ?_⟩
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rcases h with rfl | rfl <;> exact hiA (by assumption)
        · rcases h with rfl | rfl <;> exact hiD (by assumption)
      · rw [if_neg h, if_neg (fun h' => h h'.1)]
    have hext2 : (if (i = c ∨ i = d) ∧ ¬((c ∈ A ∧ d ∈ A) ∨ (c ∈ D ∧ d ∈ D)) then 1 else 0) =
        if i = c ∨ i = d then 1 else 0 := by
      by_cases h : i = c ∨ i = d
      · rw [if_pos h, if_pos]
        refine ⟨h, ?_⟩
        rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
        · rcases h with rfl | rfl <;> exact hiA (by assumption)
        · rcases h with rfl | rfl <;> exact hiD (by assumption)
      · rw [if_neg h, if_neg (fun h' => h h'.1)]
    rw [hext1, hext2] at hcap
    have hsplit1 : dir1_blue R i + dir1_red R i = if i = a ∨ i = b then 1 else 0 :=
      two_direct_shared_reserved_coloring_direct_split R a b i
    have hsplit2 : dir2_blue R i + dir2_red R i = if i = c ∨ i = d then 1 else 0 :=
      two_direct_shared_reserved_coloring_direct_split R c d i
    have hsplit_leaves : leaves_red R i + leaves_blue R i = (N i \ P i).card := by
      dsimp [leaves_red, leaves_blue]
      exact Finset.card_filter_add_card_filter_not (fun e => e ∈ B)
    have hsum_votes : votes_red R i + votes_blue R i ≤ 5 := by
      dsimp [votes_red, votes_blue]
      omega
    by_cases hir : i ∈ R
    · have hvote : 3 ≤ votes_red R i := by
        have := (fixed i).mp hir
        rcases this with h | ⟨-, h3⟩
        · exact False.elim (hiA h)
        · exact h3
      have herr : ImmuneOne2092.errors N R B i = leaves_blue R i := by
        rw [herr_eq]
        dsimp [leaves_blue]
        congr 1
        ext l
        simp only [Finset.mem_filter]
        rw [iff_true_intro hir, iff_true]
        rfl
      have hpen1 : ImmuneOne2092.penalty R a b i = dir1_blue R i :=
        two_direct_shared_reserved_coloring_penalty_in_R R a b i hir
      have hpen2 : ImmuneOne2092.penalty R c d i = dir2_blue R i :=
        two_direct_shared_reserved_coloring_penalty_in_R R c d i hir
      rw [herr, hpen1, hpen2]
      change votes_blue R i ≤ 2
      omega
    · have hvote : votes_red R i ≤ 2 := by
        by_contra h
        have h3 : 3 ≤ votes_red R i := by omega
        exact (fixed i).not.mp hir (Or.inr ⟨hiD, h3⟩)
      have herr : ImmuneOne2092.errors N R B i = leaves_red R i := by
        rw [herr_eq]
        dsimp [leaves_red]
        congr 1
        ext l
        simp only [Finset.mem_filter]
        rw [iff_false_intro hir, iff_false, Classical.not_not]
        rfl
      have hpen1 : ImmuneOne2092.penalty R a b i = dir1_red R i :=
        two_direct_shared_reserved_coloring_penalty_notin_R R a b i hir
      have hpen2 : ImmuneOne2092.penalty R c d i = dir2_red R i :=
        two_direct_shared_reserved_coloring_penalty_notin_R R c d i hir
      rw [herr, hpen1, hpen2]
      change votes_red R i ≤ 2
      exact hvote
