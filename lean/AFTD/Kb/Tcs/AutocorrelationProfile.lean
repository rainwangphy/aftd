import AFTD.Prelude

/-!
# autocorrelation_profile

Topic: combinatorics   Node: 9a99fc1592d7

Provenance: formalization of a published result. Source: scout/2612-33153-which-coins-admit-cyclic-races.md:143

The autocorrelation profile of a binary word w: the finite set of pairs (j, k) of length j and number of ones k of all non-empty borders of w, where a border of length j is a non-empty prefix that is also a suffix.
-/

/-- The autocorrelation profile of a binary word: length and one-count of non-empty borders. -/
def autocorrelation_profile (w : List Bool) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 w.length).filter (fun j => w.take j = w.drop (w.length - j))).image
    (fun j => (j, (w.take j).count true))
