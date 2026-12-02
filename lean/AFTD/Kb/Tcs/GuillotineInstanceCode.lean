import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.GuillotineTreeCode

/-!
# guillotine_instance_code

Topic: algorithms   Node: dedc394ab41c

Provenance: helper lemma. Helper for the main statement of OP-2564 (arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard), Sec. 4.2): the binary word that presents an instance (domain and guillotine tree, natural-number coordinates) to a Turing machine; the bit layout is a local design choice.

guillotine_instance_code b t : List Bool is the binary word of an instance with natural-number coordinates: the concatenation of nat_self_delimiting_code of b.xmin, b.xmax, b.ymin, b.ymax (in this order) and guillotine_tree_code t.
-/

def guillotine_instance_code (b : BoundingBox ℕ) (t : GuillotineTree ℕ) : List Bool := nat_self_delimiting_code b.xmin ++ nat_self_delimiting_code b.xmax ++ nat_self_delimiting_code b.ymin ++ nat_self_delimiting_code b.ymax ++ guillotine_tree_code t
