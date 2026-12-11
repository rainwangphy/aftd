import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFairBisection
import AFTD.Kb.GameTheoryEconomics.TwoColorNecklaceComplement

/-!
# necklace_fair_bisection_complement

Topic: fair_division   Node: 77e2ca7e201d

Provenance: helper lemma. arXiv:2612.09956 Section 4.1

If B is a fair bisection of an open necklace c, then its beadwise complement is also a fair bisection of c.
-/

/-- Complementing a fair bisection yields another fair bisection. -/
theorem necklace_fair_bisection_complement {n k : ℕ} (c : Fin n → Fin k) (B : Fin n → Bool)
    (h : necklace_fair_bisection c B) : necklace_fair_bisection c (two_color_necklace_complement B) := by
  intro j
  have hj := h j
  have h1 : ({i | c i = j ∧ B i = true} : Finset (Fin n)) =
      (Finset.filter (fun i => c i = j) Finset.univ).filter (fun i => B i = true) := by
    rw [Finset.filter_filter]
  have h2 : ({i | c i = j ∧ two_color_necklace_complement B i = true} : Finset (Fin n)) =
      (Finset.filter (fun i => c i = j) Finset.univ).filter (fun i => ¬(B i = true)) := by
    ext i
    simp [two_color_necklace_complement]
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.filter (fun i => c i = j) Finset.univ)
    (fun i => B i = true)
  rw [h1] at hj
  rw [h2]
  omega
