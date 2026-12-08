import AFTD.Prelude
import AFTD.Kb.Tcs.IsDegreeEquivalent
import AFTD.Kb.Tcs.HasDegreeLe

/-!
# is_degree_equivalent_refl

Topic: cryptography   Node: 27352f6980b1

Provenance: helper lemma. arXiv:2612.07480 Definition 2.1

Every function F from (ZMod 2)^n to (ZMod 2)^m is degree-r equivalent to itself.
-/

/-- Degree-r equivalence of vectorial Boolean functions is reflexive. -/
theorem is_degree_equivalent_refl (n m r : ℕ) (F : (Fin n → ZMod 2) → Fin m → ZMod 2) :
    is_degree_equivalent F F r := by
  refine ⟨AffineEquiv.refl (ZMod 2) (Fin n → ZMod 2),
          AffineEquiv.refl (ZMod 2) (Fin m → ZMod 2),
          0, fun _ => ⟨∅, by simp⟩, fun _ => by simp⟩
