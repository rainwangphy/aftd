# Open problems

Generated 2026-10-05 18:28 from the knowledge base (`aftd problems export`). 6 entries; the scout has screened 51 papers and read 3 in full.

*stated*: the source poses it (the quote is checked against the text). *proposed*: raised by the scout from what the source proves. Only a Lean proof settles an entry here.

## Formalized (a Lean statement exists, not yet settled) (6)

### OP-1 · Existence of a 22-multiplication algorithm for 3x3 matrix multiplication over ℤ

- **topic** algebraic_complexity · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.01639, Sec. 8 — *Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers*

Does there exist an algorithm for 3x3 matrix multiplication with integer constants that can be applied recursively (or equivalently, a bilinear decomposition of the 3x3 matrix multiplication tensor over ℤ) using 22 multiplications, or is 23 multiplications the minimum?

> This proof leaves open the question of whether or not a 22-multiplication algorithm is possible for matrix multiplication.

*Why:* The authors prove a lower bound of 22 multiplications for any recursive 3x3 algorithm with integer constants, improving the previous bound of 21. Laderman's 1976 algorithm provides an upper bound of 23. Whether 22 is achievable over the integers remains unresolved.

*In Lean:* Using the paper's Lean formalization, this is stated as either the existence of `L : Decomposition` with `IsValidDecomposition L ∧ L.length = 22`, or the theorem `RecursiveAlgorithmMultiplicationsAtLeast 23`. In Mathlib, this rests on `Matrix (Fin 3) (Fin 3) ℤ` and tensor rank / bilinear identities. An upper bound of 22 can be verified in Lean by `decide` on a concrete certificate of 22 triples of matrices, while the lower bound requires extending the table search and rank-sum arguments.

*Nodes:* `matrix3_tensor_rank_z_le_22` (statement), `matrix3_tensor_rank_z_ge_22` (partial), `matrix3_tensor_rank_z_le_23` (partial), `matrix3_tensor_rank_z_dichotomy` (partial), `matrix3_tensor_rank_z_22_exact` (partial), `matrix3_tensor_rank_le_23_of_comm_ring` (partial), `matrix3_tensor_rank_ge_of_surjective` (partial), `matrix3_tensor_rank_int_ge_of_zmod2` (partial), `matrix3_tensor_rank_int_le_22` (statement)

### OP-2 · Tensor rank of 3x3 matrix multiplication over F2

- **topic** algebraic_complexity · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.01639, Sec. 7, Table 1 (row 0) — *Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers*

Is the tensor rank of 3x3 matrix multiplication over the finite field F2 equal to 22 or 23? That is, does there exist a set of 22 triad products whose F2-linear combinations compute the product of two arbitrary 3x3 matrices over F2, or is the rank at least 23?

*Why:* The paper proves in Lean that the tensor rank of 3x3 matrix multiplication over F2 is at least 22 (class 495 in Wang's table), improving on the lower bound of 21 from Wang (2026) and Yang et al. (2026). Laderman's 1976 decomposition yields an upper bound of 23 over F2. Thus the exact rank over F2 is either 22 or 23, leaving a gap of exactly one.

*In Lean:* In the paper's Lean framework, element 495 of Wang's table corresponds to unconstrained 3x3 matrix multiplication over ℤ/2ℤ (`Bit3x3Matrix`). The problem is whether `TableAtLeast ((table[495]!).map mask_matrix) 23` holds or whether there exists a valid decomposition over F2 of length 22 (`TableAtMost ((table[495]!).map mask_matrix) 22`). A candidate decomposition of length 22 over F2 is finite and verifiable in Lean by `decide`.

*Nodes:* `matrix3_tensor_rank_f2_le_22` (statement), `matrix3_tensor_rank_f2_ge_22` (partial), `matrix3_tensor_rank_f2_le_23` (partial), `matrix3_tensor_rank_f2_dichotomy` (partial), `matrix3_tensor_rank_not_le_22_iff_ge_23` (partial), `matrix3_tensor_rank_le_of_surjective` (partial), `matrix3_tensor_rank_zmod2_le_of_int` (partial), `matrix3_tensor_rank_zmod2_le_22` (statement), `matrix3_tensor_rank_zmod2_ge_22` (partial)

### OP-6 · FPT-sized resolution refutations parameterized by incidence treewidth

- **topic** proof_complexity · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.02047, Sec. 8 — *Short Resolution Refutations for CNFs with Bounded Weighted Incidence Treewidth*

Does every unsatisfiable CNF formula have an FPT-sized resolution refutation parameterized by its incidence treewidth? Precisely: do there exist a computable function $g: \mathbb{N} \to \mathbb{N}$ and a constant $c \ge 1$ such that for every unsatisfiable CNF formula $F$ with $n$ variables and $m$ clauses, there exists a resolution refutation of $F$ of length at most $g(\mathrm{tw}^*(F)) (n+m)^c$? Here, a CNF formula $F$ is a finite set of clauses over a finite set of Boolean variables $V$, where each clause is a finite disjunction of literals (variables or their negations); the incidence graph $G^*(F)$ is the bipartite graph with vertex set $V \cup F$ and edges $\{x, C\}$ for every variable $x \in \mathrm{var}(C)$; $\mathrm{tw}^*(F)$ is the treewidth of $G^*(F)$; and a resolution refutation is a sequence of clauses ending in $\bot$ derived by weakening and resolution.

> These results improve previous upper bounds, but it remains open whether every unsatisfiable CNF formula has an FPT-sized resolution refutation parameterized by incidence treewidth.

*Why:* Central open question in parameterized proof complexity, explicitly highlighted in the paper's abstract, introduction, and conclusion.

*In Lean:* In Lean 4, CNF formulas can be represented as finsets/lists of clauses (finsets of literals), and a resolution refutation as an inductive derivation of the empty clause using initial clauses, weakening, and resolution rules. Graph treewidth can be formalized via tree decompositions over Mathlib's `SimpleGraph` (with incidence graph as a bipartite graph on variables and clauses). The open problem asserts the existence of a computable function `g : ℕ → ℕ` and `c : ℕ` such that for every unsatisfiable `F : CNF`, there is a refutation `π` of `F` with `π.length ≤ g (incidenceTreewidth F) * (F.numVars + F.numClauses) ^ c`. For fixed small formulas and proof length bounds, existence of a refutation is decidable by bounded exhaustive search.

*Nodes:* `resolution_refutation_exists_of_unsat` (partial), `resolution_fpt_incidence_treewidth` (statement)

### OP-5 · Exact T-count of the GF(8) multiplication oracle

- **topic** quantum · **origin** stated · **tractability** 4/5 · **interest** 3/5
- **source** arXiv:2610.01024, Open Problem 10 — *Exact $T$-counts of Toffoli layers from an isotropy bound*

Let U_3 be the reversible multiplication oracle for the finite field GF(8) = GF(2^3) acting on 9 qubits by |a, b, c⟩ ↦ |a, b, c ⊕ (a · b)⟩ for a, b, c ∈ GF(8). Under Clifford equivalence to a diagonal level-three gate, its T-count δ(U_3) in Hadamard-free {CNOT, T} circuits with clean ancillas is known to satisfy 20 ≤ δ(U_3) ≤ 23, where 20 is the slice-rank lower bound (Proposition 59) and 23 is achieved by known compiled circuits. What is the exact T-count δ(U_3) of the GF(8) oracle? Specifically, is it 20, 23, or an intermediate value (21 or 22)?

> The $T$ -count of the $\mathrm{GF}(8)$ oracle lies between $20$ , its slice-rank floor (Proposition 59 ), and $23$ , the count of the best published circuit [ 26 ] . It is the smallest field multiplier whose $T$ -count is open, since the count $17$ at $k=2$ is known (Remark 56 ). Is the $\mathrm{GF}(8)$ oracle’s $T$ -count $20$ , $23$ , or strictly between?

*In Lean:* The finite field GF(8) is available in Mathlib as `GaloisField 2 3`. Multiplication in GF(8) defines a reversible truth table on 9 bits (three 3-bit registers), corresponding to the unitary |a, b, c⟩ ↦ |a, b, c ⊕ (a · b)⟩. By standard Clifford transformation this translates into a diagonal phase polynomial. The question asks whether δ lies in {20, 21, 22, 23}. Because the gate acts on 9 qubits, deciding the exact value is a finite optimization problem amenable to branch-and-bound or SAT solvers.

*Nodes:* `slice_rank_floor_three` (partial), `gf8_oracle_t_count_le_23` (statement), `gf8_oracle_t_count_ge_24` (negation), `gf8_oracle_t_count_le_29` (partial), `gf8_oracle_t_count_ge_20` (partial)

### OP-4 · Exact T-count of the line cubic phase gate family

- **topic** quantum · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.01024, Appendix K.2, item 1 — *Exact $T$-counts of Toffoli layers from an isotropy bound*

For an integer n ≥ 5, let f_n : (ZMod 2)^n → ZMod 2 be the cubic form f_n(x_1, ..., x_n) = ∑_{i=1}^{n-2} x_i x_{i+1} x_{i+2}, and let U_{f_n} be the diagonal n-qubit gate acting by |x⟩ ↦ (-1)^{f_n(x)} |x⟩. Let δ(U_{f_n}) denote the minimum number of T gates required to implement U_{f_n} in a Hadamard-free {CNOT, T} circuit with diagonal Clifford gates free. By Proposition 65, δ(U_{f_n}) ≥ 2n + 1 for all n ≥ 5, with equality δ(U_{f_n}) = 2n + 1 known to hold for 5 ≤ n ≤ 12. Does δ(U_{f_n}) = 2n + 1 hold for all n ≥ 5?

> Does the line family have $\delta=2n+1$ for every $n$ (Proposition 65 )? The wrapped cycle does not, since $\delta(C_{6})=17$ .

*In Lean:* In Lean, the boolean cube is modeled as `Fin n → ZMod 2`. A phase polynomial is a function from `Fin n → ZMod 2` to `ZMod 8` given by a linear combination of parities ∑ c_y (y · x). The Hadamard-free T-count δ(U) is the minimum number of odd coefficients c_y modulo 8 among all phase representations of U. The cubic form f_n is defined directly as a sum of products of adjacent triples. For any fixed n (such as n = 13), checking whether a synthesis with 2n+1 odd parities exists is decidable via finite search or SAT/ILP encoding.

*Nodes:* `line_cubic_t_count_lower_bound` (partial), `line_cubic_t_count_five` (partial), `line_cubic_t_count_six` (partial), `open_problem_line_cubic_t_count` (statement)

### OP-3 · T-count of parallel CCZ gates in general Clifford+T with Hadamards

- **topic** quantum · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.01024, Abstract (line 11 / 45) — *Exact $T$-counts of Toffoli layers from an isotropy bound*

Let m ≥ 2 be an integer, and let U_m = ⨂_{j=1}^m CCZ_{3j-2, 3j-1, 3j} be the unitary operator on 3m qubits that acts as the three-qubit Controlled-Controlled-Z gate CCZ = diag(1, 1, 1, 1, 1, 1, 1, -1) on each disjoint triplet of qubits (3j-2, 3j-1, 3j). In a general Clifford+T quantum circuit with an arbitrary number a ≥ 0 of clean ancilla qubits (initialized and returned to |0⟩), where gates may be arbitrary single-qubit Hadamards H, phase gates S = diag(1, i), CNOT gates, and T = diag(1, e^{iπ/4}) gates: can U_m be implemented using strictly fewer than 6m + 1 gates of type T?

*Why:* The paper proves that every Hadamard-free Clifford+T circuit with clean ancillas implementing m disjoint CCZ gates requires at least 6m+1 T gates, which matches the Campbell-Howard construction. However, general Clifford+T circuits may place Hadamard gates freely between T gates. For m = 1, it is known that CCZ requires 7 T gates even with Hadamards, but for m ≥ 2 it is unknown whether intermediate Hadamard gates can reduce the T-count below 6m+1.

*In Lean:* Can be formalized using finite-dimensional complex Hilbert spaces (C^(2^n)) and unitary representations of the Clifford+T group. A Clifford+T circuit on n + a qubits is a word over the gate alphabet {H_i, S_i, CNOT_{i,j}, T_i}. The property that the circuit implements U_m with a clean ancillas means that for all state vectors |ψ⟩ in (C^2)^(⊗3m), the circuit maps |ψ⟩ ⊗ |0^a⟩ to (U_m |ψ⟩) ⊗ |0^a⟩. For fixed m and fixed ancilla bound, the existence of such a circuit with T-count k is decidable by exhaustive search or SMT encoding over the finite Clifford group modulo T-depth/count.

*Nodes:* `ccz_layer_parity_repr_card_ge` (partial), `ccz_layer_parity_repr_two` (partial), `ccz_layer_t_count_below_6m_plus_1_with_hadamards` (statement)
