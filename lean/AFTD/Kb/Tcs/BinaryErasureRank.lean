import AFTD.Prelude

/-!
# binary_erasure_rank

Topic: information   Node: cb1849325f7a

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Definition used to state the lemma.

For a binary linear code H of length n and a set R of coordinates, the dimension over ZMod 2 of the image of H under restriction to R.
-/

/-- For a binary linear code H of length n and a set R of coordinates, the dimension over ZMod 2 of the image of H under restriction to R. -/
noncomputable def binary_erasure_rank {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (R : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod 2) (H.map (LinearMap.funLeft (ZMod 2) (ZMod 2)
    (fun i : R => (i : Fin n))))
