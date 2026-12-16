import AFTD.Prelude
import AFTD.Kb.Tcs.DPCover

/-!
# dp_is_coloring

Topic: graphs   Node: 3009d6e294ff

Provenance: formalization of a published result. Source: arXiv:2612.22875 Section 1.1

A vertex coloring $c : V \to \mathrm{Fin}(m)$ is a DP coloring of $G$ with respect to a full $m$-fold cover $C$ if for every dart $d$, $c(d.\mathrm{snd}) \neq C.\mathrm{perm}(d)(c(d.\mathrm{fst}))$, meaning no edge of the cover matching is used.
-/

/-- Predicate for a valid DP coloring under a full cover C. -/
def dp_is_coloring {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (C : DPCover G m) (c : V → Fin m) : Prop := ∀ d : G.Dart, c d.snd ≠ C.perm d (c d.fst)
