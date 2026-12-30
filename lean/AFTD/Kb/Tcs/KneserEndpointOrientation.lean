import AFTD.Prelude

/-!
# kneser_endpoint_orientation

Topic: combinatorics   Node: aba0741fcb71

Provenance: helper lemma. Helper for OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. General tail section reduction.

For positive s and any m the graph on natural ranks linking distinct j,k when j+k=m+1 or j+k+s=m+1 is two-colorable.
-/

theorem kneser_endpoint_orientation (m s : ℕ) (hs : 0 < s) :
    ∃ rev : ℕ → Bool, ∀ j k, j ≠ k → j+k = m+1 ∨ j+k+s = m+1 → rev j ≠ rev k := by
  have aux (r lo hi : ℕ) (hr : hi ≤ lo+r) :
      ∃ c : ℕ → Bool, ∀ i j, lo ≤ i → i ≤ hi → lo ≤ j → j ≤ hi →
        i ≠ j → i+j = m+1 ∨ i+j+s = m+1 → c i ≠ c j := by
    induction r generalizing lo hi with
    | zero => exact ⟨fun _ => true, by intros; omega⟩
    | succ r ih =>
      by_cases trivial : hi ≤ lo
      · exact ⟨fun _ => true, by intros; omega⟩
      have extend (u v z w : ℕ) (hr' : v ≤ u+r)
          (inside : ∀ i, lo ≤ i → i ≤ hi → i ≠ z → u ≤ i ∧ i ≤ v)
          (only : ∀ i, lo ≤ i → i ≤ hi → i+z = m+1 ∨ i+z+s = m+1 → i = w) :
          ∃ c : ℕ → Bool, ∀ i j, lo ≤ i → i ≤ hi → lo ≤ j → j ≤ hi →
            i ≠ j → i+j = m+1 ∨ i+j+s = m+1 → c i ≠ c j := by
        obtain ⟨c,hc⟩ := ih u v hr'
        refine ⟨fun i => if i = z then !(c w) else c i, ?_⟩
        intro i j il iu jl ju ne adj
        by_cases iz : i = z
        · have jz : j ≠ z := by omega
          have jw := only j jl ju (by omega)
          simp only [if_pos iz,if_neg jz]
          rw [jw]
          cases c w <;> decide
        by_cases jz : j = z
        · have iw := only i il iu (by omega)
          simp only [if_neg iz,if_pos jz]
          rw [iw]
          cases c w <;> decide
        obtain ⟨u1,v1⟩ := inside i il iu iz
        obtain ⟨u2,v2⟩ := inside j jl ju jz
        simpa only [if_neg iz,if_neg jz] using hc i j u1 v1 u2 v2 ne adj
      by_cases small : lo+hi < m+1
      · exact extend (lo+1) hi lo (m+1-s-lo) (by omega) (by intros; omega) (by intros; omega)
      · exact extend lo (hi-1) hi (m+1-hi) (by omega) (by intros; omega) (by intros; omega)
  obtain ⟨c,hc⟩ := aux (m+1) 0 (m+1) (by omega)
  exact ⟨c, fun j k ne he => hc j k (by omega) (by omega) (by omega) (by omega) ne he⟩
