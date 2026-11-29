import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStarFlexibleCore
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarDenseSpanning

/-!
# even_linked_double_star_dense_core_upper

Topic: combinatorics   Node: 643823af1720

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Let the host have at least the conjectured Ramsey order, with p≥2, m<p and 1≤s≤min(n,m+1). If a vertex set of size at least n+m+2p−s has maximum missing degree at most p−2 in the first color, one color contains the full linked double star with arms n,m.
-/

open SimpleGraph Classical
open scoped BigOperators

theorem even_linked_double_star_dense_core_upper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p n m s : ℕ) (hp : 2 ≤ p) (hmp : m < p)
    (hs : 1 ≤ s) (hsn : s ≤ n) (hsm : s ≤ m+1)
    (hN : max (2*n+2*p-1) (n+2*m+3*p-1) ≤ Fintype.card V)
    (C : Finset V) (hcard : n+m+2*p-s ≤ C.card)
    (hMiss : ∀ x ∈ C, (C.filter (Gᶜ.Adj x)).card ≤ p-2) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  classical
  obtain ⟨D,hDC,hDc⟩ := Finset.exists_subset_card_eq hcard
  apply even_linked_double_star_flexible_core G p n m s (by omega) hs hsn hsm hN D D hDc (Finset.Subset.refl _) (by omega)
  intro x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (D.erase x).card by rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨hne,hyD⟩ := Finset.mem_erase.mp hy
  obtain ⟨f,hf,h1,_⟩ := even_linked_double_star_dense_spanning G p (n-s) m hp D (by omega)
    (fun z hz => (Finset.card_le_card (Finset.filter_subset_filter _ hDC)).trans (hMiss z (hDC hz)))
    x y hx hyD hne.symm
  exact ⟨f,hf,h1⟩
