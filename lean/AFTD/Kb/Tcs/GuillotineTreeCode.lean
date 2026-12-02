import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# guillotine_tree_code

Topic: algorithms   Node: 5448fec6c788

Provenance: helper lemma. Helper for the main statement of OP-2564 (arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard), Sec. 4.2): a prefix code of guillotine trees with natural-number cut coordinates; the bit layout is a local design choice.

guillotine_tree_code t : List Bool is the preorder prefix code of a guillotine tree t : GuillotineTree ℕ: a leaf is the bit false; cutH y t1 t2 is true, false, then nat_self_delimiting_code y, then the codes of t1 and t2; cutV x t1 t2 is true, true, then nat_self_delimiting_code x, then the codes of t1 and t2.
-/

def guillotine_tree_code : GuillotineTree ℕ → List Bool | .leaf => [false] | .cutH y t1 t2 => [true, false] ++ nat_self_delimiting_code y ++ guillotine_tree_code t1 ++ guillotine_tree_code t2 | .cutV x t1 t2 => [true, true] ++ nat_self_delimiting_code x ++ guillotine_tree_code t1 ++ guillotine_tree_code t2
