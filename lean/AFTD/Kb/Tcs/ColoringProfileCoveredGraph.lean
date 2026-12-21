import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringIsCoveredPair

/-!
# coloring_profile_covered_graph

Topic: information   Node: ab2ce7358ec7

Provenance: formalization of a published result. Source: Bariffi, Cohen, Wachter-Zeh and Yaakobi, Capacity and Reconstructibility of Coloring Channels, arXiv:2612.27023, Section III, covered pairs and the covered graph in Section IV.

With an implicit natural number {q : ℕ}, let F : Finset (Finset (Fin q)) be a finite set of finite sets of symbols. The simple graph coloring_profile_covered_graph F on Fin q has adjacency a ≠ b ∧ coloring_is_covered_pair F.toList a b. Thus two distinct symbols are adjacent exactly when they belong to some common member of F. The conversion F.toList is used only to call the covered-pair predicate.
-/

def coloring_profile_covered_graph {q : ℕ} (F : Finset (Finset (Fin q))) :
    SimpleGraph (Fin q) where
  Adj a b := a ≠ b ∧ coloring_is_covered_pair F.toList a b
  symm := ⟨by
    rintro a b ⟨hne, I, hI, ha, hb⟩
    exact ⟨hne.symm, I, hI, hb, ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩
