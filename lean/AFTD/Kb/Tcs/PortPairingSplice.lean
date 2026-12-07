import AFTD.Prelude

/-!
# port_pairing_splice

Topic: graphs   Node: 145f6831547a

Provenance: formalization of a published result. Source: arXiv:2612.04090 Program 3

Given a port pairing permutation π on a type of ports P and two ports i_bar and j_bar, port_pairing_splice π i_bar j_bar is the permutation swap i_bar j_bar * π * swap i_bar j_bar that replaces the port pairs containing i_bar and j_bar.
-/

/-- Splicing two port pairs in a port pairing involution π by transposing their outgoing ports. -/
def port_pairing_splice {P : Type*} [DecidableEq P] (π : Equiv.Perm P) (i_bar j_bar : P) : Equiv.Perm P := Equiv.swap i_bar j_bar * π * Equiv.swap i_bar j_bar
