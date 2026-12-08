import AFTD.Prelude
import AFTD.Kb.Tcs.RibbonBouquetPrefixVec

/-!
# ribbon_bouquet_difference_finset

Topic: graphs   Node: 5fc06654e77f

Provenance: formalization of a published result. Source: arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Section 1, Eq. (1)

For a function w : Fin (2 * n) → Fin n, the difference set ribbon_bouquet_difference_finset w is the Finset of all vectors in Fin n → ZMod 2 obtained as ribbon_bouquet_prefix_vec w p.1 + ribbon_bouquet_prefix_vec w p.2 for pairs p : Fin (2 * n + 1) × Fin (2 * n + 1).
-/

/-- The difference set D(w) of pairwise sums of prefix parity vectors of w in (ZMod 2)^n. -/
def ribbon_bouquet_difference_finset {n : ℕ} (w : Fin (2 * n) → Fin n) :
    Finset (Fin n → ZMod 2) := Finset.image (fun p : Fin (2 * n + 1) × Fin (2 * n + 1) =>
    ribbon_bouquet_prefix_vec w p.1 + ribbon_bouquet_prefix_vec w p.2) Finset.univ
