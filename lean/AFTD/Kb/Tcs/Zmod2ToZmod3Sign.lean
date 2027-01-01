import AFTD.Prelude

/-!
# zmod2_to_zmod3_sign

Topic: circuits   Node: c578e73f3776

Provenance: formalization of a published result. Source: arXiv:2612.45030, Section 3.1

The sign map $\sigma : \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z}$ sends $0$ to $1$ and any non-zero element ($1$) to $-1$ (which is $2$ in $\mathbb{Z}/3\mathbb{Z}$).
-/

/-- Sign map from ZMod 2 to ZMod 3, sending 0 to 1 and 1 to -1. -/
def zmod2_to_zmod3_sign (x : ZMod 2) : ZMod 3 := if x = 0 then 1 else -1
