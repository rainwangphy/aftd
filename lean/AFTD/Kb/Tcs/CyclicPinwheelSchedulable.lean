import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicGap

/-!
# cyclic_pinwheel_schedulable

Topic: algorithms   Node: 6f59dad66587

Provenance: formalization of a published result. Source: arXiv:2612.27613 Lemma 1

For an implicit natural number L with hypothesis hL : 0 < L, a cyclic word w : Fin L → Fin 7, and deadlines d : Fin 7 → ℕ, cyclic_pinwheel_schedulable hL w d is the proposition that there exists an equivalence e : Fin 7 ≃ Fin 7 such that for every task i : Fin 7, cyclic_gap hL w (e i) ≤ d i.
-/

/-- A cyclic word w can be labelled to meet deadlines d if there is a bijection e from letters to tasks such that the cyclic gap of the letter assigned to task i is at most d i. -/
def cyclic_pinwheel_schedulable {L : ℕ} (hL : 0 < L) (w : Fin L → Fin 7) (d : Fin 7 → ℕ) : Prop := ∃ e : Fin 7 ≃ Fin 7, ∀ i : Fin 7, cyclic_gap hL w (e i) ≤ d i
