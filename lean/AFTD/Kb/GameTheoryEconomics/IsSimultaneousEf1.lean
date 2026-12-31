import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEf1Goods

/-!
# is_simultaneous_ef1

Topic: fair_division   Node: c28866fd2825

Provenance: formalization of a published result. Source: arXiv:2612.47109 Def. 2

An allocation A of m goods among n agents is simultaneously EF1 if it is EF1 with respect to subjective valuations v and EF1 with respect to the common market valuation c.
-/

/-- An allocation is simultaneously EF1 (weak sEF1) if it is EF1 for subjective valuations and for the common market valuation. -/
def is_simultaneous_ef1 {m n : ℕ} (v : Fin n → Fin m → ℝ) (c : Fin m → ℝ)
    (A : Fin m → Fin n) : Prop :=
  is_ef1_goods v A ∧ is_ef1_goods (fun _ => c) A
