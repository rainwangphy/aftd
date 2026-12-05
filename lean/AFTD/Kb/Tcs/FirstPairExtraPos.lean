import AFTD.Prelude

/-!
# first_pair_extra_pos

Topic: graphs   Node: 635ef6e53dd6

Provenance: helper lemma. step towards fixed_core_first_pair_signed_anchor_split

Given a permutation of the token indices {0,…,q}, the index at which the extra token (index `Fin.last q`) occurs; equivalently the position of the extra vertex x in the ordering.
-/

/-- The position of the extra token `Fin.last q` in a permutation, i.e. `p.symm (Fin.last q)`. -/
noncomputable def first_pair_extra_pos {q : ℕ} (p : Equiv.Perm (Fin (q+1))) : Fin (q+1) := p.symm (Fin.last q)
