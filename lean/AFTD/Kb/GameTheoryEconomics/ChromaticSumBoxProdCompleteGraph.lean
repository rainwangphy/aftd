import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ChromaticSum

/-!
# chromatic_sum_box_prod_complete_graph

Topic: combinatorial_games   Node: 1ef6641b3674

Provenance: formalization of a published result. Source: arXiv:2612.32287 -- Slow Coloring of Ferrers Rook Graphs, Section 3

For any natural numbers m and n with m ≤ n and any simple graph H on vertex set Fin m, the chromatic sum of the Cartesian product H □ K_n equals m * Nat.choose (n + 1) 2.
-/

open SimpleGraph Finset in
private lemma chromatic_sum_box_prod_complete_graph_sum_ge_choose (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    (s.card + 1).choose 2 ≤ ∑ x ∈ s, x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s = ∅
    · simp [hs]
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.2 hs
      let M := s.max' hne
      have hMmem : M ∈ s := Finset.max'_mem s hne
      let s' := s.erase M
      have hsub : s ⊆ Finset.Icc 1 M := by
        intro x hx
        exact Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
      have hcardle : s.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      have hMge0 : s.card ≤ M := by
        simpa [Nat.card_Icc] using hcardle
      have hs'sub : s' ⊂ s := Finset.erase_ssubset hMmem
      have ih' := ih s' hs'sub (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
      have hcardpos : 0 < s.card := Finset.card_pos.mpr hne
      have hcard_s' : s'.card + 1 = s.card := by
        change (s.erase M).card + 1 = s.card
        rw [Finset.card_erase_of_mem hMmem]
        omega
      have hMge : s'.card + 1 ≤ M := by omega
      have hsum : ∑ x ∈ s, x = M + ∑ x ∈ s', x := by
        change ∑ x ∈ s, x = M + ∑ x ∈ s.erase M, x
        rw [add_comm]
        exact (Finset.sum_erase_add s id hMmem).symm
      have hchoose : (s.card + 1).choose 2 = (s'.card + 2).choose 2 := by
        rw [← hcard_s']
      calc
        (s.card + 1).choose 2 = (s'.card + 2).choose 2 := hchoose
        _ = (s'.card + 1).choose 2 + (s'.card + 1) := by
              have h : (s'.card + 2).choose 2 =
                  (s'.card + 1).choose 1 + (s'.card + 1).choose 2 :=
                Nat.choose_succ_succ (s'.card + 1) 1
              rw [Nat.choose_one_right] at h
              rw [h, add_comm]
        _ ≤ (∑ x ∈ s', x) + M := add_le_add ih' hMge
        _ = ∑ x ∈ s, x := by rw [hsum, add_comm]

open SimpleGraph Finset in
private lemma chromatic_sum_box_prod_complete_graph_row_sum (i n : ℕ) (hn : 0 < n) :
    ∑ j : Fin n, (((i + j.val) % n) + 1) = (n + 1).choose 2 := by
  classical
  have hmod_ne : ∀ x y b : ℕ, x < n → y < n → x ≠ y → (x + b) % n ≠ (y + b) % n := by
    intro x y b hx hy hxy h
    have hmod : x + b ≡ y + b [MOD n] := h
    have hxy_mod : x ≡ y [MOD n] :=
      Nat.ModEq.add_right_cancel (n := n) (c := b) (d := b) (Nat.ModEq.refl (n := n) b) hmod
    exact hxy (Nat.ModEq.eq_of_lt_of_lt hxy_mod hx hy)
  let f : Fin n → ℕ := fun j => ((i + j.val) % n) + 1
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    by_contra hne
    have hneval : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
    have hmod0 : (i + j₁.val) % n = (i + j₂.val) % n := Nat.succ.inj h
    have hmod : (j₁.val + i) % n = (j₂.val + i) % n := by
      simpa [Nat.add_comm] using hmod0
    exact hmod_ne j₁.val j₂.val i j₁.isLt j₂.isLt hneval hmod
  have hsub : univ.image f ⊆ Icc 1 n := by
    intro x hx
    rcases mem_image.mp hx with ⟨j, -, rfl⟩
    have hlt : (i + j.val) % n < n := Nat.mod_lt _ hn
    show f j ∈ Icc 1 n
    rw [mem_Icc]
    dsimp only [f]
    exact ⟨by omega, by omega⟩
  have hcard : (univ.image f).card = n := by
    rw [card_image_of_injective _ hf_inj]
    simp
  have hcardIcc : (Icc 1 n).card = n := by
    rw [Nat.card_Icc]; omega
  have heq : univ.image f = Icc 1 n :=
    eq_of_subset_of_card_le hsub (by omega)
  calc
    ∑ j : Fin n, f j = ∑ x ∈ univ.image f, x := by
      rw [sum_image]
      intro x _ y _ hxy
      exact hf_inj hxy
    _ = ∑ x ∈ Icc 1 n, x := by rw [heq]
    _ = (n + 1).choose 2 := by
      simpa [Nat.choose_one_right] using (Nat.sum_Icc_choose n 1)

open SimpleGraph Finset in
private lemma chromatic_sum_box_prod_complete_graph_lower
    (m n : ℕ) (H : SimpleGraph (Fin m)) (c : (H □ completeGraph (Fin n)).Coloring ℕ+) :
    m * (n + 1).choose 2 ≤ ∑ v, (c v : ℕ) := by
  classical
  have hrow : ∀ i : Fin m, (n + 1).choose 2 ≤ ∑ j : Fin n, (c (i, j) : ℕ) := by
    intro i
    let f : Fin n → ℕ := fun j => (c (i, j) : ℕ)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      by_contra hne
      have hadj : (H □ completeGraph (Fin n)).Adj (i, j₁) (i, j₂) := by
        rw [SimpleGraph.boxProd_adj]
        exact Or.inr ⟨by simpa [completeGraph, SimpleGraph.top_adj] using hne, rfl⟩
      have hcne : c (i, j₁) ≠ c (i, j₂) := c.valid hadj
      exact hcne (PNat.coe_injective h)
    let S : Finset ℕ := Finset.univ.image f
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injective _ hf_inj]
      simp
    have hSpos : ∀ x ∈ S, 0 < x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
      exact (c (i, j)).pos
    have hbound := chromatic_sum_box_prod_complete_graph_sum_ge_choose S hSpos
    rw [hScard] at hbound
    have hsumS : ∑ x ∈ S, x = ∑ j : Fin n, f j := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact hf_inj hxy
    rw [← hsumS]
    exact hbound
  calc m * (n + 1).choose 2 = ∑ i : Fin m, (n + 1).choose 2 := by simp
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, (c (i, j) : ℕ) :=
          Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑ v : Fin m × Fin n, (c v : ℕ) := by rw [Fintype.sum_prod_type]

open SimpleGraph Finset in
private lemma chromatic_sum_box_prod_complete_graph_upper
    (m n : ℕ) (hmn : m ≤ n) (H : SimpleGraph (Fin m)) :
    chromaticSum (H □ completeGraph (Fin n)) ≤ m * (n + 1).choose 2 := by
  classical
  by_cases hm : m = 0
  · subst hm
    let c : (H □ completeGraph (Fin n)).Coloring ℕ+ :=
      SimpleGraph.Coloring.mk (fun v => (⟨1, by omega⟩ : ℕ+))
        (fun {v w} _ => Fin.elim0 v.1)
    have hmem : (∑ v, (c v : ℕ)) ∈
        Set.range (fun c : (H □ completeGraph (Fin n)).Coloring ℕ+ => ∑ v, (c v : ℕ)) :=
      ⟨c, rfl⟩
    have hle : chromaticSum (H □ completeGraph (Fin n)) ≤ ∑ v, (c v : ℕ) := Nat.sInf_le hmem
    have hzero : (∑ v : Fin 0 × Fin n, (c v : ℕ)) = 0 := by simp
    rw [hzero] at hle
    simpa using hle
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hnpos : 0 < n := lt_of_lt_of_le hmpos hmn
    let col : Fin m × Fin n → ℕ+ := fun v =>
      ⟨((v.1.val + v.2.val) % n) + 1, by omega⟩
    have hvalid : ∀ {v w : Fin m × Fin n}, (H □ completeGraph (Fin n)).Adj v w → col v ≠ col w := by
      intro v w hvw heq
      rcases v with ⟨i₁, j₁⟩
      rcases w with ⟨i₂, j₂⟩
      simp only [SimpleGraph.boxProd_adj] at hvw
      have hmod : (i₁.val + j₁.val) % n = (i₂.val + j₂.val) % n :=
        Nat.succ.inj (congrArg PNat.val heq)
      have hmod_ne : ∀ x y b : ℕ, x < n → y < n → x ≠ y → (x + b) % n ≠ (y + b) % n := by
        intro x y b hx hy hxy h
        have hm' : x + b ≡ y + b [MOD n] := h
        have hxy_mod : x ≡ y [MOD n] :=
          Nat.ModEq.add_right_cancel (n := n) (c := b) (d := b)
            (Nat.ModEq.refl (n := n) b) hm'
        exact hxy (Nat.ModEq.eq_of_lt_of_lt hxy_mod hx hy)
      rcases hvw with ⟨hH, hj⟩ | ⟨hK, hi⟩
      · subst hj
        have hival : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hH.ne
        exact hmod_ne i₁.val i₂.val j₁.val (lt_of_lt_of_le i₁.isLt hmn)
          (lt_of_lt_of_le i₂.isLt hmn) hival hmod
      · subst hi
        have hjval : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hK.ne
        have hmod' : (j₁.val + i₁.val) % n = (j₂.val + i₁.val) % n := by
          simpa [Nat.add_comm] using hmod
        exact hmod_ne j₁.val j₂.val i₁.val j₁.isLt j₂.isLt hjval hmod'
    let c0 : (H □ completeGraph (Fin n)).Coloring ℕ+ :=
      SimpleGraph.Coloring.mk col (fun h => hvalid h)
    have hmem : (∑ v, (c0 v : ℕ)) ∈
        Set.range (fun c : (H □ completeGraph (Fin n)).Coloring ℕ+ => ∑ v, (c v : ℕ)) :=
      ⟨c0, rfl⟩
    have hle : chromaticSum (H □ completeGraph (Fin n)) ≤ ∑ v, (c0 v : ℕ) := Nat.sInf_le hmem
    have hsum : ∑ v : Fin m × Fin n, (c0 v : ℕ) = m * (n + 1).choose 2 := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : Fin m, ∑ j : Fin n, (c0 (i, j) : ℕ) = (n + 1).choose 2 := by
        intro i
        exact chromatic_sum_box_prod_complete_graph_row_sum i.val n hnpos
      simp only [hrow]
      simp
    rw [hsum] at hle
    exact hle

open SimpleGraph in
/-- The chromatic sum of the Cartesian product of an m-vertex graph H with K_n is m * (n + 1 choose 2) for any n ≥ m. -/
theorem chromatic_sum_box_prod_complete_graph
    (m n : ℕ) (hmn : m ≤ n) (H : SimpleGraph (Fin m)) :
    chromaticSum (H □ completeGraph (Fin n)) = m * (n + 1).choose 2 := by
  classical
  refine le_antisymm (chromatic_sum_box_prod_complete_graph_upper m n hmn H) ?_
  let e := Fintype.equivFin (Fin m × Fin n)
  let c : (H □ completeGraph (Fin n)).Coloring ℕ+ :=
    SimpleGraph.Coloring.mk (fun v => (⟨(e v).val + 1, Nat.succ_pos _⟩ : ℕ+)) (by
      intro v w hvw heq
      have hv : (e v).val = (e w).val := Nat.succ.inj (congrArg PNat.val heq)
      exact hvw.ne (e.injective (Fin.ext hv)))
  have hne : (Set.range (fun c : (H □ completeGraph (Fin n)).Coloring ℕ+ =>
      ∑ v, (c v : ℕ))).Nonempty := ⟨∑ v, (c v : ℕ), c, rfl⟩
  have hmem : chromaticSum (H □ completeGraph (Fin n)) ∈
      Set.range (fun c : (H □ completeGraph (Fin n)).Coloring ℕ+ => ∑ v, (c v : ℕ)) :=
    Nat.sInf_mem hne
  rcases hmem with ⟨c', hc'⟩
  rw [← hc']
  exact chromatic_sum_box_prod_complete_graph_lower m n H c'
