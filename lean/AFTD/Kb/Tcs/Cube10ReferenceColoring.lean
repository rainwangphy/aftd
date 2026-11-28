import AFTD.Prelude

/-!
# cube10_reference_coloring

Topic: combinatorics   Node: 76a30515c176

Provenance: helper lemma. The published box-free 10-cube witness at https://github.com/algorithmachine/box-free-colorings/blob/main/cube10_success1.txt; experiment 44031.

The explicit published binary coloring of the 10 by 10 by 10 grid, indexed by layer, row, then column.
-/

def cube10_reference_coloring (z y x : Fin 10) : Bool := ((((![![412, 906, 611, 564, 234, 1008, 409, 589, 59, 346], ![626, 157, 86, 172, 299, 411, 842, 682, 929, 837], ![330, 614, 190, 557, 669, 657, 965, 331, 496, 572], ![373, 992, 409, 914, 115, 301, 78, 929, 535, 724], ![741, 221, 480, 811, 690, 780, 406, 602, 849, 422], ![248, 534, 912, 355, 29, 938, 801, 852, 679, 203], ![554, 915, 745, 221, 326, 198, 684, 316, 589, 309], ![603, 632, 293, 211, 678, 629, 47, 406, 458, 905], ![902, 171, 279, 962, 453, 376, 628, 91, 428, 569], ![15, 462, 297, 344, 632, 774, 242, 741, 372, 583]] : Fin 10 → Fin 10 → ℕ) z y).testBit x.val))
