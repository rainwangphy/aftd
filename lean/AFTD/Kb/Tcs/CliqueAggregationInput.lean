import AFTD.Prelude

/-!
# clique_aggregation_input

Topic: algorithms   Node: baa3367c285d

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Explicit binary input encoding for Open Question 10. The width is a promise on the supplied sequence and need not be given separately.

Encode n and the precision index q as unary strings of true bits, each terminated by false. Append the n by n adjacency matrix of G and the n by n by n bits testing whether each pair belongs to the same part at each stage of C. All arrays use the standard lexicographic flattening of finite indices.
-/

/-- Encode n and the precision index q as unary strings of true bits, each terminated by false. Append the n by n adjacency matrix of G and the n by n by n bits testing whether each pair belongs to the same part at each stage of C. All arrays use the standard lexicographic flattening of finite indices. -/
noncomputable def clique_aggregation_input {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Fin n → Fin n → Fin n) (q : ℕ) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++ List.replicate q true ++ [false] ++
    List.ofFn (fun i : Fin (n*n) =>
      let p := (@finProdFinEquiv n n).symm i
      decide (G.Adj p.1 p.2)) ++
    List.ofFn (fun i : Fin (n*(n*n)) =>
      let t := (@finProdFinEquiv n (n*n)).symm i
      let p := (@finProdFinEquiv n n).symm t.2
      decide (C t.1 p.1 = C t.1 p.2))
