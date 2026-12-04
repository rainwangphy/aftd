import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechEvenContiguousChain
import AFTD.Kb.Tcs.CubeCechOddContiguousChain
import AFTD.Kb.Tcs.CubeCechFaces

/-!
# cube_cech_successive_contiguous_chain

Topic: combinatorics   Node: c25d3d6f0f0d

Provenance: helper lemma. Auxiliary all-scale contiguity step for OP-2957, arXiv:2212.05871, Question 7.5.

For every positive cube dimension and every natural scale, there is a finite chain of vertex maps from the identity to a constant such that adjacent pairs are contiguous from the scale-r Čech faces into the scale-(r+1) faces.
-/

theorem cube_cech_successive_contiguous_chain (n r : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (f : Fin (m + 1) → (Fin n → Fin 2) → (Fin n → Fin 2))
      (v₀ : Fin n → Fin 2), f 0 = id ∧ f (Fin.last m) = Function.const _ v₀ ∧
      ∀ (j : Fin m) (σ : Finset (Fin n → Fin 2)), σ ∈ cube_cech_faces n r →
        σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ cube_cech_faces n (r+1) := by
  by_cases h : r%2=0
  · have e1 : 2*(r/2)=r := by omega
    have e2 : 2*(r/2)+1=r+1 := by omega
    simpa only [e1,e2] using cube_cech_even_contiguous_chain n (r/2) hn
  · have e1 : 2*(r/2)+1=r := by omega
    have e2 : 2*(r/2)+2=r+1 := by omega
    simpa only [e1,e2] using cube_cech_odd_contiguous_chain n (r/2) hn
