import AFTD.Prelude

/-!
# gmm_top_item

Topic: social_choice   Node: 0a0b261b27eb

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

For n with Fin n nonempty and a linear order ord on Fin n, gmm_top_item n ord is the maximum of Finset.univ under ord, i.e. the most preferred item of an agent with preference order ord.
-/

/-- The top-ranked item of an agent whose preference order is `ord` (the internal `topItem` of `gmm_matching`). -/
noncomputable def gmm_top_item (n : ℕ) [Nonempty (Fin n)] (ord : LinearOrder (Fin n)) : Fin n := @Finset.max' (Fin n) ord Finset.univ Finset.univ_nonempty
