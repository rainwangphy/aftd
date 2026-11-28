import AFTD.Prelude
import AFTD.Kb.Cube11CyclicResidueColor

/-!
# cube11_cyclic_sumset_no_monochromatic_cube

Topic: tcs   Node: d1505e2073e4

Provenance: helper lemma. Finite additive core of the cyclic coloring from experiments 44054 and 44056, related to OP-1866.

For any residue and three nonzero increments modulo eleven, the eight corresponding subset sums cannot all receive the same cyclic color.
-/

theorem cube11_cyclic_sumset_no_monochromatic_cube :
    ∀ t a b c : ZMod 11, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ¬ (cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+a) ∧
         cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+b) ∧
         cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+c) ∧
         cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+a+b) ∧
         cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+a+c) ∧
         cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+b+c) ∧
         cube11_cyclic_residue_color t = cube11_cyclic_residue_color (t+a+b+c)) := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 5000000 in
      intro t
      fin_cases t <;> decide
