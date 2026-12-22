import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# mms_class_winner_exists

Topic: fair_division   Node: cdfb5328dfb0

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

On every nonempty class of a monotone subadditive valuation there is a monotone self-dual winning rule whose winners are worth at least half the value of the class.
-/

theorem mms_class_winner_exists {m : ℕ} {v : Finset (Fin m) → ℝ}
    (hv : is_monotone_valuation v) (hs : ∀ S T, v (S ∪ T) ≤ v S + v T)
    {C : Finset (Fin m)} (hc : C.Nonempty) :
    ∃ W, mms_self_dual C W ∧ ∀ S, W S → (1 / 2 : ℝ) * v C ≤ v S := by
  obtain ⟨x,hx⟩ := hc
  let W := fun S : Finset (Fin m) =>
    v (C \ S) < v (C ∩ S) ∨ (v (C \ S) = v (C ∩ S) ∧ x ∈ S)
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · intro S T hst hw
    have l := hv.2 (C \ T) (C \ S) (by
      intro y hy
      obtain ⟨hy,hny⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨hy, fun he => hny (hst he)⟩)
    have r := hv.2 (C ∩ S) (C ∩ T) (Finset.inter_subset_inter (Finset.Subset.refl C) hst)
    rcases hw with hlt | ⟨he,hs⟩
    · exact Or.inl (by linarith)
    · rcases lt_or_eq_of_le (show v (C \ T) ≤ v (C ∩ T) by linarith) with hlt | het
      · exact Or.inl hlt
      exact Or.inr ⟨het, hst hs⟩
  · intro S
    have h1 : C \ (C \ S) = C ∩ S := by ext y; simp
    have h2 : C ∩ (C \ S) = C \ S := by ext y; simp
    simp only [W, h1, h2, Finset.mem_sdiff, hx, true_and]
    rcases lt_trichotomy (v (C \ S)) (v (C ∩ S)) with hlt | he | hgt
    · simp [hlt, not_lt.mpr hlt.le, ne_of_lt hlt, (ne_of_lt hlt).symm]
    · simp [he]
    · simp [hgt, not_lt.mpr hgt.le, ne_of_lt hgt, (ne_of_lt hgt).symm]
  · intro S hw
    have e : C ∩ S ∪ (C \ S) = C := by ext y; simp; tauto
    have hle := hs (C ∩ S) (C \ S)
    rw [e] at hle
    have hm := hv.2 (C ∩ S) S Finset.inter_subset_right
    rcases hw with hp | ⟨hp,_⟩ <;> linarith
