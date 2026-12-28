import AFTD.Prelude

/-!
# op_3013_inexact_timing_obstructions

Topic: automata   Node: 4371f9517732

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Experiments 84919 and 84924 on the terminal split and first-hit synchronization in IN-3101.

With hits at 3,5,7,9,11,13 no translated reset block of length eight exits gate 12 precisely after 15 letters, though consecutive translations bracket that target. For the synchronization word with successive gaps 2 except for two gaps of 3 from 14 and 27, no single residue modulo 1 through 6, with either polarity and delay 6 or 7, fires once and then stays off through gate 28.
-/

namespace GateWidth.Inexact

/-- Start an eight-state reset block at s-8. Stop as soon as the
counter passes state 12. The only hits are at 3,5,7,9,11,13. -/
def scan (s i q fuel : Nat) : Nat :=
  match fuel with
  | 0 => i
  | f+1 => if 12 < q then i else
      let reset := 3 ≤ i ∧ i%2 = 1 ∧ s ≤ q+8 ∧ q < s
      scan s (i+1) (if reset then s-8 else q+1) f

def bit (i : Nat) : Bool :=
  if i ≤ 15 then i%2 == 0 else if i ≤ 28 then i%2 == 1 else i%2 == 0

/-- The first trigger must occur. From the landing site onward, no
trigger may occur on the delayed input. -/
def works (δ p r : Nat) (b : Bool) : Bool :=
  let active := (List.range 29).filter (fun q => δ ≤ q && q%p == r)
  match active.find? (fun q => bit q == b) with
  | none => false
  | some q => active.all fun i => i+δ ≤ q || bit (i+δ) != b

end GateWidth.Inexact

open GateWidth.Inexact in
theorem op_3013_inexact_timing_obstructions :
    scan 19 0 0 16 = 16 ∧ scan 20 0 0 16 = 13 ∧
    ((List.range 22).any (fun s => scan s 0 0 16 == 15)) = false ∧
    ([6,7].any (fun δ => (List.range 7).any (fun p =>
      (List.range p).any (fun r => works δ p r true || works δ p r false)))) = false := by
  decide
