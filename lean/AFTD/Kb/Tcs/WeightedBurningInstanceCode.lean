import AFTD.Prelude
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# weighted_burning_instance_code

Topic: approximation   Node: 4c408d7b8d41

Provenance: helper lemma. Helper encoding serving OP-2881 (arXiv:2612.02839 (Vertex-Weighted Graph Burning: Bounds and Algorithms), Section 5). The paper gives the input as a graph with positive integer vertex weights; the bit layout (unary n, adjacency matrix, binary weights) is a choice made here.

Bit-string code of an instance of vertex-weighted graph burning: takes, in this order, n : ℕ, a simple graph G on Fin n and weights w : Fin n → ℕ+, and returns the word over Bool made of n in unary (n times true, then false), then the n*n bits of the adjacency matrix row by row (bit (i,k) is true iff G.Adj i k), then for i = 0..n-1 the self-delimiting binary code relu_encode_nat (w i) of the weight of vertex i. Weights are in binary, so polynomial time in the length of the code is polynomial in n and in the bit lengths of the weights.
-/

noncomputable def weighted_burning_instance_code (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) : List Bool :=
  haveI := Classical.decRel G.Adj
  List.replicate n true ++ [false] ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun k => decide (G.Adj i k))) ++
    (List.finRange n).flatMap (fun i => relu_encode_nat ((w i : ℕ+) : ℕ))
