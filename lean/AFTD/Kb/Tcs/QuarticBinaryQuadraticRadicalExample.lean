import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticBinaryOddRadicalExample

/-!
# quartic_binary_quadratic_radical_example

Topic: graphs   Node: bc37fd9fd189

Provenance: original. Related work: OP-3798. Internal tests of the two proposed additive code extensions in lean/AFTD/Scratch/CC2298Notes.md and lean/AFTD/Scratch/In2146/Plan.md. Computations with the AFTD tool binary_graph_code_moments. The graphical question remains separate. Compare https://arxiv.org/pdf/2304.05299 Theorem 5.17 for the original tree invariant.

Use little-endian natural bit masks to present a simple graph on n vertices by a symmetric list A of n adjacency rows with zero diagonal. The binary graph code consists of pairs (x,Ax). Call x good if each coordinate pair is nonzero and the only y with x_i (Ay)_i = y_i (Ax)_i at every site are zero and x. Write H for the good words and H(l) for those with binary dot product l·x equal to one. The moment rows on a list Y encode the matrix of sums of x_i x_j over Y modulo two, with the diagonal included. Count directed Hamilton cycles starting at vertex zero, so each undirected cycle occurs twice. Let P be the matrix of moment rows on H. There is a simple graph on thirteen vertices with 39 undirected Hamilton cycles and a nonzero thirteen-bit l such that H has 98 elements, H(l) has 66 elements, every moment row on H(l) vanishes, and the sum of P_ij l_i l_j over j < i is one in the binary field. This refutes the quadratic vanishing test for the third-moment radical on general binary graph codes.
-/

set_option maxHeartbeats 6500000
set_option maxRecDepth 3900
namespace Q3798Mask
def sampleB : List Nat := [1286,6641,433,304,1582,4254,130,1382,655,1296,2705,5122,2082]

def allB : List Nat := [8132, 1524, 1964, 8108, 7580, 8092, 6332, 1532, 7676, 8188, 3442, 6002, 3954, 6122, 4074, 5594, 7642, 6106, 8154, 5498,
 3450, 3962, 2298, 3686, 2934, 3182, 7150, 2942, 5886, 3838, 1697, 7841, 7825, 1457, 7601, 7089, 1969, 8113, 1193, 7337,
 7097, 8069, 1189, 7605, 1973, 8117, 1709, 6637, 2029, 8173, 1981, 6909, 1789, 7933, 6595, 6083, 5347, 7395, 211, 5619,
 7667, 3059, 4083, 971, 5995, 3947, 5867, 7915, 6875, 5851, 7899, 6267, 5627, 3067, 4091, 8187, 5863, 3815, 7479, 5943,
 3895, 3575, 7159, 6135, 4087, 8143, 2927, 7023, 5359, 3311, 7711, 5471, 5983, 5951, 3903, 7999, 7167, 6143]
def someB : List Nat := [1524, 7580, 8092, 1532, 7676, 8188, 3442, 6002, 3954, 5594, 7642, 6106, 8154, 5498, 3450, 3962, 3686, 2934, 3182, 2942,
 1697, 7841, 1457, 7601, 7089, 1969, 8113, 1193, 7337, 7097, 1189, 7605, 1973, 8117, 1709, 1981, 5347, 7395, 5619, 7667,
 3059, 4083, 5867, 7915, 5627, 3067, 4091, 8187, 5863, 3815, 7479, 5943, 3895, 3575, 7159, 6135, 4087, 5359, 3311, 5471,
 5983, 5951, 3903, 7999, 7167, 6143]

lemma allB_eq : whole sampleB = allB := by decide +kernel
lemma someB_eq : slice sampleB 227 = someB := by decide +kernel
end Q3798Mask

open Q3798Mask in
theorem quartic_binary_quadratic_radical_example :
    ∃ (A : List Nat) (l : Nat), A.length = 13 ∧ simple A = true ∧
      tours A 12 1 0 = 78 ∧ 0 < l ∧ l < 2^13 ∧
      (whole A).length = 98 ∧ (slice A l).length = 66 ∧
      vanishes 13 (slice A l) = true ∧ quad 13 (whole A) l = 1 := by
  refine ⟨sampleB, 227, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide
  · decide
  rw [allB_eq,someB_eq]
  decide +kernel
