import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# minimal_exceeding_indep_ratio_connected

Topic: combinatorics   Node: 106858d5a3a0

Provenance: helper lemma. arXiv:2612.30807 Lemma 2.2

Let c > 0 and let H be a finite simple graph such that |V(H)| > c alpha(H). If every proper induced subgraph of H satisfies |V(H')| <= c alpha(H'), then H is connected.
-/

/-- A finite simple graph exceeding the independence ratio with every proper induced subgraph not exceeding it is connected. -/
theorem minimal_exceeding_indep_ratio_connected
    {V : Type*} [Fintype V] (H : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hH : c * (H.indepNum : ℝ) < Fintype.card V)
    (hmin : ∀ s : Set V, s ≠ Set.univ → (Nat.card s : ℝ) ≤ c * ((H.induce s).indepNum : ℝ)) :
    H.Connected := by
  classical
  have hcard_real_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have h0 : 0 ≤ c * (H.indepNum : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
    linarith
  have hcard_pos : 0 < Fintype.card V := by exact_mod_cast hcard_real_pos
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  refine @SimpleGraph.Connected.mk V H ?_ hnonempty
  intro u v
  by_contra hreach
  let s : Set V := {x | H.Reachable u x}
  let t : Set V := sᶜ
  have hu : u ∈ s := SimpleGraph.Reachable.refl u
  have hv : v ∉ s := hreach
  have hsne : s ≠ Set.univ := by
    intro hsu
    exact hv (hsu ▸ Set.mem_univ v)
  have htne : t ≠ Set.univ := by
    intro htu
    have hut : u ∈ t := htu ▸ Set.mem_univ u
    exact (Set.mem_compl_iff s u).mp hut hu
  have hno : ∀ x ∈ s, ∀ y ∈ t, ¬ H.Adj x y := by
    intro x hx y hy hadj
    exact (Set.mem_compl_iff s y).mp hy (hx.trans hadj.reachable)
  obtain ⟨A, hA⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := H.induce s)
  obtain ⟨B, hB⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := H.induce t)
  let A' : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
  let B' : Finset V := B.map ⟨Subtype.val, Subtype.val_injective⟩
  have hAi : H.IsIndepSet (↑A' : Set V) := by
    have hA0 : (H.induce s).IsIndepSet (↑A : Set s) := hA.isIndepSet
    rw [SimpleGraph.isIndepSet_iff] at hA0 ⊢
    intro x hx y hy hxy
    simp only [Finset.mem_coe, A', Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    intro hadj
    exact hA0 (show a ∈ (↑A : Set s) from ha) (show b ∈ (↑A : Set s) from hb)
      (fun hab => hxy (by rw [hab]))
      ((SimpleGraph.induce_adj).mpr hadj)
  have hBi : H.IsIndepSet (↑B' : Set V) := by
    have hB0 : (H.induce t).IsIndepSet (↑B : Set t) := hB.isIndepSet
    rw [SimpleGraph.isIndepSet_iff] at hB0 ⊢
    intro x hx y hy hxy
    simp only [Finset.mem_coe, B', Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    intro hadj
    exact hB0 (show a ∈ (↑B : Set t) from ha) (show b ∈ (↑B : Set t) from hb)
      (fun hab => hxy (by rw [hab]))
      ((SimpleGraph.induce_adj).mpr hadj)
  have hA'sub : ∀ x ∈ A', x ∈ s := by
    intro x hx
    simp only [A', Finset.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact a.property
  have hB'sub : ∀ x ∈ B', x ∈ t := by
    intro x hx
    simp only [B', Finset.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact a.property
  have hdisj_AB : Disjoint A' B' := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    have hxs : x ∈ s := hA'sub x hx
    have hyt : y ∈ t := hB'sub y hy
    intro heq
    exact (Set.mem_compl_iff s y).mp hyt (heq ▸ hxs)
  have hunion : H.IsIndepSet (↑(A' ∪ B') : Set V) := by
    rw [SimpleGraph.isIndepSet_iff] at hAi hBi ⊢
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_union] at hx hy
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
    · exact hAi hxA hyA hxy
    · exact hno x (hA'sub x hxA) y (hB'sub y hyB)
    · exact fun hadj => hno y (hA'sub y hyA) x (hB'sub x hxB) hadj.symm
    · exact hBi hxB hyB hxy
  have hcard_union : (A' ∪ B').card = A.card + B.card := by
    rw [Finset.card_union_of_disjoint hdisj_AB]
    simp [A', B']
  have hcardAB : (A' ∪ B').card = (H.induce s).indepNum + (H.induce t).indepNum := by
    rw [hcard_union, hA.card_eq, hB.card_eq]
  have hAlpha_nat : (H.induce s).indepNum + (H.induce t).indepNum ≤ H.indepNum := by
    rw [← hcardAB]
    exact SimpleGraph.IsIndepSet.card_le_indepNum hunion
  have hcard_nat : Fintype.card V = Fintype.card s + Fintype.card t := by
    calc
      Fintype.card V = Fintype.card (s ⊕ (sᶜ : Set V)) :=
        (Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ s))).symm
      _ = Fintype.card s + Fintype.card (sᶜ : Set V) := Fintype.card_sum
      _ = Fintype.card s + Fintype.card t := rfl
  have hcard_real : (Nat.card s : ℝ) + (Nat.card t : ℝ) = (Fintype.card V : ℝ) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact_mod_cast hcard_nat.symm
  have hreal1 := hmin s hsne
  have hreal2 := hmin t htne
  have hsumineq :
      (Nat.card s : ℝ) + (Nat.card t : ℝ) ≤
        c * (((H.induce s).indepNum + (H.induce t).indepNum : ℕ) : ℝ) := by
    calc
      (Nat.card s : ℝ) + (Nat.card t : ℝ)
          ≤ c * ((H.induce s).indepNum : ℝ) +
              c * ((H.induce t).indepNum : ℝ) := add_le_add hreal1 hreal2
      _ = c * (((H.induce s).indepNum + (H.induce t).indepNum : ℕ) : ℝ) := by
            push_cast
            ring
  have hrealAlpha :
      (((H.induce s).indepNum + (H.induce t).indepNum : ℕ) : ℝ) ≤
        (H.indepNum : ℝ) := by
    exact_mod_cast hAlpha_nat
  have hcontra : (Fintype.card V : ℝ) ≤ c * (H.indepNum : ℝ) := by
    calc
      (Fintype.card V : ℝ) = (Nat.card s : ℝ) + (Nat.card t : ℝ) := hcard_real.symm
      _ ≤ c * (((H.induce s).indepNum + (H.induce t).indepNum : ℕ) : ℝ) := hsumineq
      _ ≤ c * (H.indepNum : ℝ) := mul_le_mul_of_nonneg_left hrealAlpha hc.le
  linarith
