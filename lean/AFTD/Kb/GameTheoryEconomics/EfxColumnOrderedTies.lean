import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveOrientedTieUnique
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_column_ordered_ties

Topic: fair_division   Node: 9414fb5b0526

Provenance: helper lemma. Helper for efx_additive_failure_tie_test in IN-3724, OP-7. Strengthens the simultaneous equalities in efx_additive_column_failure_iff by ordering the tied comparisons.

Fix g and real additive rows with no nonzero integer dependence outside g. Assume each agent can hold g in a complete EFX allocation and every such allocation makes its holder tie some rival deletion. Then there are disjoint tied bundles A_i and B_i for each row i with g in A_i. Every EFX assignment has holder h receiving A_h and a rival deletion equal to B_h. A nonholder i tying a deletion of x other than g from the holder must have B_i and A_i equals A_h minus x. Under any real change of the table preserving all strictly ordered bundle comparisons, complete EFX exists exactly when at least one row weakly prefers its A_i over B_i.
-/

theorem efx_column_ordered_ties {n m : ℕ} (u : Fin n → Fin m → ℝ) (g : Fin m)
    (hi : ∀ i (z : Fin m → ℤ), z g = 0 → (∑ x, (z x : ℝ) * u i x) = 0 → z = 0)
    (hall : ∀ i, ∃ σ, is_efx_goods u σ ∧ σ g = i)
    (htie : ∀ σ, is_efx_goods u σ → ∃ j, σ g ≠ j ∧ ∃ x ∈ bundle_of σ j,
        additive_valuation (u (σ g)) ((bundle_of σ j).erase x) =
          additive_valuation (u (σ g)) (bundle_of σ (σ g))) :
    ∃ A B : Fin n → Finset (Fin m),
      (∀ i, g ∈ A i ∧ Disjoint (A i) (B i) ∧
        additive_valuation (u i) (A i) = additive_valuation (u i) (B i)) ∧
      (∀ σ, is_efx_goods u σ → bundle_of σ (σ g) = A (σ g) ∧
        ∃ j, σ g ≠ j ∧ ∃ x ∈ bundle_of σ j, (bundle_of σ j).erase x = B (σ g)) ∧
      (∀ σ, is_efx_goods u σ → ∀ i, i ≠ σ g → ∀ x ∈ bundle_of σ (σ g),
        g ≠ x → additive_valuation (u i) ((bundle_of σ (σ g)).erase x) =
          additive_valuation (u i) (bundle_of σ i) →
        bundle_of σ i = B i ∧ (A (σ g)).erase x = A i) ∧
      ∀ w : Fin n → Fin m → ℝ,
        (∀ i S T, additive_valuation (u i) S < additive_valuation (u i) T →
          additive_valuation (w i) S < additive_valuation (w i) T) →
        ((∃ σ, is_efx_goods w σ) ↔
          ∃ i, additive_valuation (w i) (B i) ≤ additive_valuation (w i) (A i)) := by
  classical
  have mem (σ : Fin m → Fin n) (i x) : x ∈ bundle_of σ i ↔ σ x = i := by
    simp [bundle_of]
  have sep (σ : Fin m → Fin n) (i j : Fin n) (hij : i ≠ j) (x) :
      Disjoint (bundle_of σ i) ((bundle_of σ j).erase x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact hij (((mem σ i y).mp hy).symm.trans
      ((mem σ j y).mp (Finset.mem_erase.mp hy').2))
  choose X hX ho using hall
  choose j hj x hx he using fun i => htie (X i) (hX i)
  let A := fun i => bundle_of (X i) i
  let B := fun i => (bundle_of (X i) (j i)).erase (x i)
  have hA (i) : g ∈ A i := (mem _ _ _).mpr (ho i)
  have hAB (i) : Disjoint (A i) (B i) :=
    sep (X i) i (j i) (by simpa only [ho] using hj i) _
  have hB (i) : g ∉ B i := Finset.disjoint_left.mp (hAB i) (hA i)
  have eq (i) : additive_valuation (u i) (A i) = additive_valuation (u i) (B i) := by
    simpa only [ho] using (he i).symm
  have rigid (i) := additive_oriented_tie_unique (u i) g (hi i) (A i) (B i) (hA i)
    (hAB i) (eq i)
  have pin (σ) (hσ : is_efx_goods u σ) : bundle_of σ (σ g) = A (σ g) ∧
      ∃ k, σ g ≠ k ∧ ∃ y ∈ bundle_of σ k, (bundle_of σ k).erase y = B (σ g) := by
    obtain ⟨k, hk, y, hy, heq⟩ := htie σ hσ
    have hg : g ∈ bundle_of σ (σ g) := (mem _ _ _).mpr rfl
    rcases rigid (σ g) _ _ (sep σ _ _ hk y) heq.symm with p | p | p
    · rw [p.1] at hg
      exact (Finset.notMem_empty g hg).elim
    · exact ⟨p.1, k, hk, y, hy, p.2⟩
    · exact (hB _ (p.1 ▸ hg)).elim
  refine ⟨A, B, fun i => ⟨hA i, hAB i, eq i⟩, pin, ?_, ?_⟩
  · intro σ hσ i hi' y hy hgy heq
    have hg : g ∈ (bundle_of σ (σ g)).erase y :=
      Finset.mem_erase.mpr ⟨hgy, (mem _ _ _).mpr rfl⟩
    rcases rigid i _ _ (sep σ _ _ hi' y) heq.symm with p | p | p
    · rw [p.2] at hg
      exact (Finset.notMem_empty g hg).elim
    · exact (hB i (p.2 ▸ hg)).elim
    · rw [← (pin σ hσ).1]
      exact p
  intro w hw
  constructor
  · rintro ⟨σ, hσ⟩
    have hu : is_efx_goods u σ := by
      intro i k hik y hy
      exact le_of_not_gt (fun h => (hσ i k hik y hy).not_gt (hw i _ _ h))
    obtain ⟨p, k, hk, y, hy, q⟩ := pin σ hu
    refine ⟨σ g, ?_⟩
    rw [← p, ← q]
    exact hσ _ _ hk y hy
  · rintro ⟨i, hgood⟩
    let S := Finset.univ.filter fun a => additive_valuation (w a) (B a) ≤
      additive_valuation (w a) (A a)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (fun b => (A b).card)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩⟩
    refine ⟨X a, ?_⟩
    intro b k hbk y hy
    rcases (hX a b k hbk y hy).lt_or_eq with hlt | heq
    · exact (hw b _ _ hlt).le
    rcases rigid b _ _ (sep (X a) _ _ hbk y) heq.symm with p | p | p
    · rw [p.1, p.2]
    · have hba : a = b := (ho a).symm.trans
        ((mem (X a) b g).mp (by rw [p.1]; exact hA b))
      subst b
      rw [p.1, p.2]
      exact (Finset.mem_filter.mp ha).2
    · rw [p.1, p.2]
      by_contra! hlt
      have hk : a = k := (ho a).symm.trans ((mem (X a) k g).mp (
        (Finset.mem_erase.mp (show g ∈ (bundle_of (X a) k).erase y by
          rw [p.2]; exact hA b)).2))
      subst k
      have hcard := hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩)
      rw [← p.2] at hcard
      exact (Finset.card_erase_lt_of_mem hy).not_ge hcard
