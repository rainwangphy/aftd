import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarPaddedBlueCycleUpper
import AFTD.Kb.Tcs.EvenLinkedDoubleStarPaddedRedCycleUpper

/-!
# even_linked_double_star_padded_cycle_upper

Topic: combinatorics   Node: 0b7e2b5ff904

Provenance: original. Related work: https://arxiv.org/abs/2611.19632, OP-1853.

Take p≥5, n≥m≥2 and m≤p−1. Outside two distinct centers there are disjoint sets A of n+1 vertices and W of at least 2m+3p−4 vertices. The centers are red- and blue-complete, respectively, to A. Let U consist of all vertices of W red-complete to A, with at least m+p+1 such vertices. Suppose W contains a monochromatic cycle on 2p−2 vertices, at most p−3 of its vertices are outside U, and at least p−1 vertices outside U and the cycle lie in W. Assume also that at most floor((p−1)/2) cycle vertices lie outside U, or that W outside U has size at most 2p−3 and p≤2m+3. Then one color contains the even-linked double star of path order 2p and arms n,m.
-/

open SimpleGraph Classical
open scoped BigOperators

theorem even_linked_double_star_padded_cycle_upper {V : Type*} [DecidableEq V] (G : SimpleGraph V) (p n m : ℕ)
    (hp : 5 ≤ p) (hm : 2 ≤ m) (hmk : m ≤ p-1) (hnm : m ≤ n) (r b : V) (hrb : r ≠ b)
    (A W U : Finset V) (hAW : Disjoint A W)
    (hrA : r ∉ A) (hrW : r ∉ W) (hbA : b ∉ A) (hbW : b ∉ W)
    (hA : A.card=n+1) (hr : ∀ a ∈ A, G.Adj r a) (hb : ∀ a ∈ A, Gᶜ.Adj b a)
    (hW : 2*m+3*p-4 ≤ W.card) (hU : U ⊆ W) (hUc : m+p+1 ≤ U.card)
    (hUr : ∀ u ∈ U, ∀ a ∈ A, G.Adj u a)
    (hUb : ∀ z ∈ W, z ∉ U → ∃ a ∈ A, Gᶜ.Adj z a)
    (Z : Fin (2*(p-1)) ↪ V) (hZ : Finset.univ.map Z ⊆ W)
    (hcyc : (∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨
      (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i))))
    (hexc : (Finset.univ.map Z \ U).card ≤ p-3)
    (hbalance : 2*(Finset.univ.map Z \ U).card ≤ p-1 ∨ ((W \ U).card ≤ 2*p-3 ∧ p ≤ 2*m+3))
    (hrest : p-1 ≤ ((W \ U) \ Finset.univ.map Z).card) :
    (even_linked_double_star p n m).IsContained G ∨ (even_linked_double_star p n m).IsContained Gᶜ := by
  have hp' : p-1+1=p := by omega
  have htr (H : SimpleGraph V) : (even_linked_double_star (p-1+1) n m).IsContained H ↔
      (even_linked_double_star p n m).IsContained H := by rw [hp']
  rw [←htr G,←htr Gᶜ]
  rcases hcyc with h|h
  · exact even_linked_double_star_padded_red_cycle_upper G (p-1) n m (by omega) (by omega) r b A W U
      hAW hrA hrW hbA hbW (by omega) hr hb (by omega) hU (by omega) hUr hUb Z hZ h (by omega) hrest
  · exact even_linked_double_star_padded_blue_cycle_upper G (p-1) n m (by omega) (by omega) hmk r b A W U
      hAW hrA hrW hbA hbW (by omega) hr hb (by omega) hU (by omega) hUr hUb Z hZ h (by omega) (by
        rcases hbalance with hh|⟨hh,hq⟩
        · exact Or.inl hh
        · exact Or.inr ⟨by omega,by omega⟩) hrest
