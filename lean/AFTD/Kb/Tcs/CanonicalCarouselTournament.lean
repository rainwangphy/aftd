import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselTournament

/-!
# canonical_carousel_tournament

Topic: combinatorics   Node: 2a4119233c5f

Provenance: formalization of a published result. Source: Burke, Lidický, Pfender and Phillips, arXiv:2103.07047, Section 2, the individual C_n used in Conjecture 3. The same formula defines the trivial cases n < 3.

For natural n, define the digraph on Fin n in which i has an arc to j exactly when their natural values, cast to residues modulo 2⌊n/2⌋+1, have that arc in the odd carousel of parameter ⌊n/2⌋. This takes the first n residues, deleting the last vertex in even order.
-/

def canonical_carousel_tournament (n : ℕ) : Digraph (Fin n) where
  Adj i j := (carousel_tournament (n / 2)).Adj
    (i.val : ZMod (2 * (n / 2) + 1)) (j.val : ZMod (2 * (n / 2) + 1))
