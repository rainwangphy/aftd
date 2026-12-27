import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.StraightCutOpenCell
import AFTD.Kb.GameTheoryEconomics.StraightLine

/-!
# planar_necklace_k_sub_one_cuts_empty

Topic: fair_division   Node: 5821a47e1c86

Provenance: helper lemma. step towards planar_necklace_k_sub_one_cuts

For any k ≥ 2, the empty set of planar points satisfies the k-sub-one cuts theorem with m = 0 cuts.
-/

/-- The empty point set P = ∅ admits a fair cut partition with m = 0 lines for any k ≥ 2. -/
theorem planar_necklace_k_sub_one_cuts_empty (k : ℕ) (hk : 2 ≤ k)
    (red : (ℝ × ℝ) → Bool) :
    ∃ (m : ℕ) (_ : m < k) (L : Fin m → StraightLine)
      (owner : (Fin m → Bool) → Fin k) (cell : (ℝ × ℝ) → Fin m → Bool),
      (∀ p ∈ (∅ : Finset (ℝ × ℝ)), p ∈ closure (straight_cut_open_cell L (cell p))) ∧
      ∀ (i : Fin k) (c : Bool),
        ((∅ : Finset (ℝ × ℝ)).filter (fun p => owner (cell p) = i ∧ red p = c)).card =
          ((∅ : Finset (ℝ × ℝ)).filter (fun p => red p = c)).card / k := by
  refine ⟨0, by omega, nofun, fun _ => ⟨0, by omega⟩, fun _ => nofun, ?_, ?_⟩
  · intro p hp
    simp at hp
  · intro i c
    simp
