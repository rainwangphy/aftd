import AFTD.Prelude

/-!
# DPCover

Topic: graphs   Node: a3f30afed5a6

Provenance: formalization of a published result. Source: arXiv:2612.22875 Section 1.1

A full $m$-fold DP cover (correspondence cover) of a simple graph $G$ assigns to each dart $d$ a permutation $\pi_d$ of $\mathrm{Fin}(m)$ such that reversing the dart inverts the permutation.
-/

/-- A full m-fold DP cover of a simple graph G assigns to each dart a permutation of Fin m. -/
structure DPCover {V : Type*} (G : SimpleGraph V) (m : ℕ) where
  perm : G.Dart → Equiv.Perm (Fin m)
  symm : ∀ d : G.Dart, perm d.symm = (perm d).symm
