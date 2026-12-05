import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.FiniteGeneratorIncidenceChainCollapse
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.HammingProductSkewPairBound
import AFTD.Kb.Tcs.HammingProductCechFacesDownwardClosed
import AFTD.Kb.Tcs.HammingProductEdgeTubes
import AFTD.Kb.Tcs.HammingProductOddCechFacesEqTubeDownclosure
import AFTD.Kb.Tcs.HammingProductOddCechCollapsibleUpper
import AFTD.Kb.Tcs.HammingProductOddCechCollapseLowerBound

/-!
# hamming_product_odd_cech_collapsibility_bounds

Topic: combinatorics   Node: 1f95a592009d

Provenance: original. Related work: Original extension of OP-2852, related to Adams–Shukla–Singh, Question 7.4 (https://arxiv.org/pdf/2212.05871), Gao–Zhao, Theorem 2.2 (https://arxiv.org/pdf/2607.17261), and the critical ternary transversal question OP-2951.

Let k and n be natural numbers with k<n and let q be n finite alphabet sizes, each at least two. For the finite family of graph Čech faces of the Hamming product at odd scale 2k+1 there exists a least natural number D such that a finite sequence, possibly empty, of elementary D-collapses reduces that family to the empty family. A collapse removes all cofaces of a face of size at most D with a greatest coface. This least D is at most (k+3) times 2 to the power k, minus one. If at least k+1 of the coordinate alphabets have size at least three, the same D is at least (k+1) times 2 to the power k, plus one.
-/

open Finset

theorem hamming_product_odd_cech_collapsibility_bounds (n k : ℕ) (q : Fin n → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hk : k < n) :
    ∃ D : ℕ, IsLeast {b : ℕ | Relation.ReflTransGen (finite_face_elementary_collapse b)
        (hamming_product_cech_faces q (2 * k + 1)) ∅} D ∧
      D ≤ (k + 3) * 2 ^ k - 1 ∧
      (k + 1 ≤ (Finset.univ.filter (fun i : Fin n => 3 ≤ q i)).card →
        (k + 1) * 2 ^ k + 1 ≤ D) := by
  classical
  have hu := hamming_product_odd_cech_collapsible_upper n k q hq hk
  have he : ∃ d : ℕ, Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_cech_faces q (2*k+1)) ∅ := ⟨_,hu⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun _ hb => Nat.find_min' he hb⟩,
    Nat.find_min' he hu,hamming_product_odd_cech_collapse_lower_bound n k _ q hq hk (Nat.find_spec he)⟩
