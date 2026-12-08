import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanExtendedSharpBlock
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore

/-!
# recaman_sharp_tail_descent_dominance_property

Topic: combinatorics   Node: cadafd591543

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

For every finite prefix and every sharp-block continuation after a new descent there is a sharp-block continuation before the descent whose witness surplus is at most one smaller.
-/

def recaman_sharp_tail_descent_dominance_property : Prop := ∀ (p : List Bool) (q : List (Option Bool)), ∃ b : List (Option Bool),
    let x := q.flatMap recaman_extended_sharp_block
    let y := b.flatMap recaman_extended_sharp_block
    RecamanSharp.score (p++[false]) x+y.count false ≤ RecamanSharp.score p y+x.count false+1
