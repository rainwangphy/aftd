import AFTD.Prelude

/-!
# CopsCanWinWithin

Topic: graphs   Node: 50b776d31abb

Provenance: original. Related work: Finite turn budget for the game of AFTD's CopsCanWinFrom, proposed for OP-4075.

On any simple graph G, CopsCanWinWithin G c t C r means that c cops at C can force capture of a robber at r within t cop turns, with the cops to move. At zero turns some cop must already be at r. With t + 1 turns they may already overlap or choose simultaneous destinations D, each cop staying or following one edge, such that some destination is r or every robber response z staying at r or following an edge allows capture from D and z within t turns.
-/

def CopsCanWinWithin {V : Type*} (G : SimpleGraph V) (c : ℕ) : ℕ → (Fin c → V) → V → Prop := Nat.rec (motive := fun _ => (Fin c → V) → V → Prop) (fun C r => ∃ i, C i = r) (fun _ prev C r => (∃ i, C i = r) ∨ ∃ D : Fin c → V, (∀ i, D i = C i ∨ G.Adj (C i) (D i)) ∧ ((∃ i, D i = r) ∨ ∀ z, (z = r ∨ G.Adj r z) → prev D z))
