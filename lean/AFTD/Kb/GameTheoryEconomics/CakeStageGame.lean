import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTableTerminal

/-!
# cake_stage_game

Topic: fair_division   Node: bba1fdef45ec

Provenance: helper lemma. OP-4191, IN-2663, session 6 of bounded_envy_free_two_intervals. Source goal at https://www.cs.toronto.edu/~nisarg/publication.html under Cake Cutting. Compare arXiv:2405.14068 for verification of fixed programs. The finite rational construction extends the back-and-forth argument of cake_two_intervals_ordered_field_criterion to synthesis at a fixed query budget.

A finite-depth synthesis game. One may finish with a cake_table_terminal leaf or, when budget remains, ask an evaluation or a cut. The two parameters and the response use three successive alphabets indexed from the length of the transcript. In the cut branch also handle a missing answer. The predicate P accumulates all reply constraints on cumulative values, beginning at true with the list [0,1].
-/

def cake_stage_game {n : ℕ} (c : ℕ) (G : ℕ → Set ℝ) :
    ℕ → List ℝ → ((Fin n → ℝ → ℝ) → Prop) → Prop :=
  Nat.rec (cake_table_terminal c G) fun _ play s P =>
    cake_table_terminal c G s P ∨
    ∃ (i : Fin n) (x : ℝ), x ∈ G (s.length+1) ∧ ∃ y ∈ G (s.length+2),
      (∀ r ∈ G (s.length+3), play (r::y::x::s)
        (fun F => P F ∧ max 0 (F i y - F i x) = r)) ∨
      ((∀ r ∈ G (s.length+3), play (r::y::x::s)
        (fun F => P F ∧ x ≤ r ∧ r ≤ 1 ∧ max 0 (F i r - F i x) = y)) ∧
        play (y::x::s) (fun F => P F ∧ ¬(x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1-F i x)))
