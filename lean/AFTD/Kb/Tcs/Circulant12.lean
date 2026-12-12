import AFTD.Prelude

/-!
# circulant_1_2

Topic: graphs   Node: 627c773ef93b

Provenance: helper lemma. step towards ecd_index_c_n_1_2

The 4-regular circulant graph C_n(1,2) on vertex set ZMod n with connection set {1, -1, 2, -2}.
-/

/-- C_n(1,2): the circulant graph on ZMod n with jump set {1, -1, 2, -2}. -/
def circulant_1_2 (n : ℕ) [NeZero n] : SimpleGraph (ZMod n) := SimpleGraph.circulantGraph ((({1, -1, 2, -2} : Finset (ZMod n))) : Set (ZMod n))
