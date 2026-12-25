import AFTD.Prelude

/-!
# plurality_dictatorship_mech

Topic: social_choice   Node: e615120e5649

Provenance: formalization of a published result. Source: arXiv:2612.38211 Mechanism 3

The deterministic Plurality+Dictatorship voting mechanism on n voters and m candidates: if n ≥ 3, it selects the candidate with the highest score breaking ties in favor of the smallest index; if n < 3 and n > 0, it selects the candidate reported by voter 0 (the first voter); and if n = 0, it defaults to candidate 0.
-/

/-- The Plurality+Dictatorship voting mechanism on n voters and m candidates. -/
def plurality_dictatorship_mech (n m : ℕ) (hm : 0 < m) (s : Fin n → Fin m) : Fin m :=
  if 3 ≤ n then
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let score : Fin m → ℕ := fun c => (Finset.univ.filter (fun i => s i = c)).card
    let max_score : ℕ := (Finset.image score Finset.univ).max' (Finset.univ_nonempty.image score)
    let best : Finset (Fin m) := Finset.univ.filter (fun c => score c = max_score)
    have hbest : best.Nonempty := by
      obtain ⟨c, -, hcmax⟩ := Finset.mem_image.mp ((Finset.image score Finset.univ).max'_mem (Finset.univ_nonempty.image score))
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcmax⟩⟩
    best.min' hbest
  else if h : 0 < n then
    s ⟨0, h⟩
  else
    ⟨0, hm⟩
