# Open problems

Generated 2026-10-26 20:00 from the knowledge base (`aftd problems export`). 536 entries; the scout has screened 2197 papers and read 232 in full.

*stated*: the source poses it (the quote is checked against the text). *proposed*: raised by the scout from what the source proves. Only a Lean proof settles an entry here.

## Open (283)

### OP-387 · VNP-Completeness of the Vandermonde Permanent

- **topic** algebraic_complexity · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.25181, Sec. 5, Removal of variable count restriction — *When Are Monomial Symmetric Polynomials Hard?*

Let $n \ge 1$ be an integer. The Vandermonde permanent in $n$ variables $x_1, \ldots, x_n$ over $\mathbb{C}$ is defined by
$$\operatorname{VPer}_n(x_1, \ldots, x_n) \coloneqq \operatorname{Per}\left((x_i^j)_{i,j \in [n]}\right) = \sum_{\sigma \in S_n} \prod_{i=1}^n x_i^{\sigma(i)},$$
which equals the monomial symmetric polynomial $m_{(n, n-1, \ldots, 1)}(x_1, \ldots, x_n)$ of degree $\binom{n+1}{2}$. Is the polynomial family $(\operatorname{VPer}_n)_{n \ge 1}$ $\mathsf{VNP}$-complete under $c$-reductions (or under $p$-projections)? In particular, does computing $\operatorname{VPer}_n$ require arithmetic circuits of superpolynomial size over $\mathbb{C}$, assuming $\mathsf{VP} \ne \mathsf{VNP}$?

> This family is not covered by our results, since it has only $n$ variables but degree $\binom{n+1}{2}$ . It is a natural open problem whether the Vandermonde permanent family is ${\mathsf{VNP}}$ -complete.

*Why:* All hardness results in the paper require the number of variables to be at least the degree because they rely on the algebraic independence of power sum symmetric polynomials. The Vandermonde permanent is the canonical test case with few variables (n) but large degree (n(n+1)/2) where this independence fails.

*In Lean:* Defining the Vandermonde permanent is straightforward using `Matrix.permanent` or an explicit sum over permutations `Equiv.Perm (Fin n)` of ∏_{i=1}^n x_i^{σ(i)} in `MvPolynomial (Fin n) ℂ`. To formalize the complexity question, one needs a definition of arithmetic circuits over ℂ, circuit size, and either Valiant's complexity classes VP and VNP with c-reductions (or p-projections), or explicit circuit size lower bounds. For small fixed n (e.g. n = 2, 3, 4), the polynomial has degree n(n+1)/2 and n! terms, and circuit size upper and lower bounds can be investigated by computational circuit search.

### OP-388 · Complexity of Monomial Symmetric Polynomials with Subpolynomially Many Distinct Parts

- **topic** algebraic_complexity · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.25181, Sec. 5, Fine-grained complexity in the middle regime — *When Are Monomial Symmetric Polynomials Hard?*

Let $\bm{\lambda}_n$ be a sequence of integer partitions with $D(\bm{\lambda}_n)$ distinct parts and degree $d(\bm{\lambda}_n)$, and let $v_n \ge d(\bm{\lambda}_n)$ be a sequence of variable counts such that $(m_{\bm{\lambda}_n}(x_1, \ldots, x_{v_n}))_{n \ge 1}$ forms a $p$-family of polynomials over $\mathbb{C}$. Suppose that $D(\bm{\lambda}_n) = \omega(1)$ as $n \to \infty$, but $D(\bm{\lambda}_n) \le n^{o(1)}$ (for example, $D(\bm{\lambda}_n) = \Theta(\log^c n)$ for some constant $c \ge 1$). What is the algebraic circuit complexity of the family $(m_{\bm{\lambda}_n})_{n \ge 1}$? Specifically, can every such family be computed by polynomial-size arithmetic circuits (i.e., is it in $\mathsf{VP}$), or are there such families that are $\mathsf{VNP}$-complete under $c$-reductions, or does parameterization by $D(\bm{\lambda})$ yield a separation under parameterized algebraic complexity assumptions such as $\mathsf{VFPT} \ne \mathsf{VW}[1]$?

> What is the complexity of the monomial symmetric polynomial family $m_{\bm{\lambda}}$ when the number of distinct parts in $\bm{\lambda}$ is $\omega(1)$ but lies outside the range covered by our hardness theorem, e.g., ${\mathsf{poly}}(\log n)$ ? Can we show a lower bound for this case?

*Why:* The paper establishes polynomial-size circuits for O(1) distinct parts and VNP-completeness for n^Ω(1) distinct parts (when n >= deg), leaving open the intermediate subpolynomial regime such as polylogarithmic growth.

*In Lean:* Partitions of integers are available via `Mathlib.Combinatorics.Partition`, and monomial symmetric polynomials can be defined in `MvPolynomial`. Formalizing the complexity question requires defining arithmetic circuits, circuit size, and Valiant's classes VP, VNP, or parameterized classes VFPT and VW[1] with parameter given by the number of distinct parts. For concrete intermediate functions (such as D(λ_n) = ⌈log n⌉), upper bounds could be established by formalizing the Kronecker-substitution circuit construction of Theorem 1.2 and bounding the resulting circuit size.

### OP-101 · Explicit 3-tensors with border rank exceeding 3n

- **topic** algebraic_complexity · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.08504, Sec. 1.2, open question (i) — *Explicit tensors beyond the linear flattening barrier*

Does there exist a polynomial-time explicit family of tensors $T_n \in (\mathbb{C}^n)^{\otimes 3}$ whose border rank satisfies $\underline{\mathrm{R}}(T_n) > 3n$ for all sufficiently large $n$, or more generally satisfies $\underline{\mathrm{R}}(T_n) \ge c n$ for some constant $c > 3$? Here, a tensor family $(T_n)_{n \ge 1}$ is polynomial-time explicit if each entry of $T_n$ is an integer computable in binary in time polynomial in $n$.

> Can we find explicit tensors of border rank (or even, tensor rank) greater than $3n$ ? This will require techniques beyond the method of border substitution + linear flattenings on the restricted tensors, such as border apolarity [ 18 , 19 ] or the recently introduced Kronecker-Young flattenings [ 20 ] .

*In Lean:* Requires defining the border rank $\underline{\mathrm{R}}(T)$ of a 3-tensor $T \in (\mathbb{C}^n)^{\otimes 3}$ as the minimal $r$ such that $T$ lies in the topological closure of the set of tensors of rank at most $r$ in Mathlib's topological vector space structure over $\mathbb{C}$. Polynomial-time computability of tensor coordinates can be formalized using `Computability.TuringDegree` or Boolean circuit complexity, though the algebraic core is whether any concrete family of tensors achieves border rank $> 3n$.

### OP-265 · Worst-case comparison complexity of finding the median of 16 elements

- **topic** algorithms · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.18740, Sec. 7, open problems — *Selecting the 7th Smallest of 16 Elements Takes Exactly 28 Comparisons*

Let $V_i(n)$ denote the minimum number of pairwise comparisons needed in the worst case by a deterministic comparison algorithm (decision tree) to find the $i$-th smallest element among $n$ distinct elements of a totally ordered set. It is known that $28 \le V_8(16) \le 29$. Determine whether $V_8(16) = 28$ or $V_8(16) = 29$.

> Is $V_{8}(16)$ equal to 28 or 29? A 28-comparison certificate would settle it constructively; a proof of 29 must exclude all such algorithms and, by Remark 9 , needs more than a total leaf count.

*Why:* The paper proves V_8(16) <= 29 using a 2937-function decision tree certificate and notes that known lower bounds give V_8(16) >= 28, leaving V_8(16) in {28, 29}. Proof-number search runs at budget 28 remained undecided, and leaf-count lower bounds cannot exceed 28 due to a certificate having fewer than 2^28 leaves.

*In Lean:* Can be formalized using a binary decision tree model for comparisons over `Fin 16` or a verified checker for selection programs. The question is a decidable finite game-tree search (`V_8(16) = 28 ∨ V_8(16) = 29`), where exhibiting an explicit 28-comparison decision tree (or verified selection program certificate) would prove $V_8(16) \le 28$, while proving $V_8(16) = 29$ requires showing no comparison decision tree of depth 28 correctly selects the 8th element on all permutations of `Fin 16`.

*Nodes:* `v_selection_16_8_upper_bound` (partial), `v_selection_16_8_lower_bound` (partial), `v_selection_16_8_in_28_29` (partial), `v_selection_16_8_eq_28` (statement)

### OP-347 · Closing the gap between 3/2 and O(log n) metric distortion for deterministic ordinal MST

- **topic** algorithms · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.23032, Sec. 10 — *On the Metric Distortion of the Minimum Spanning Tree Problem*

Let V be a finite set of n vertices and d a pseudometric on V. An ordinal profile π consistent with d specifies, for each v ∈ V, a strict ranking of V \ {v} where u appears before w whenever d(v, u) < d(v, w). A deterministic ordinal algorithm takes π and outputs a spanning tree T of the complete graph on V. Its distortion is sup_{d consistent with π} cost_d(T) / cost_d(MST_d). Does there exist a deterministic ordinal algorithm with distortion o(log n) (or O(1)) on all finite metric spaces, or does every deterministic ordinal algorithm have distortion ω(1) or Ω(log n)?

> The most immediate open question is to close the gap between the general upper and lower bounds, through a stronger lower bound or a sharper ordinal algorithm.

*Why:* The paper establishes an upper bound of 2 ceil(log_2 n) on the metric distortion of deterministic ordinal algorithms for minimum spanning trees, and a lower bound of 3/2 - ε. Closing this exponential gap between O(log n) and 3/2 is the central open problem left by the paper.

*In Lean:* Formalizable in Lean 4 using Mathlib's SimpleGraph and PseudoMetricSpace on Fin n. An ordinal profile is a family of strict linear orders on Fin n \ {v} for each v, and consistency states d(v, u) ≤ d(v, w) whenever u ≻_v w. Spanning trees are defined as acyclic connected subgraphs. Metric distortion is the supremum over consistent metrics d of cost_d(T) / cost_d(MST_d). For small n (n = 4, 5), the optimal distortion of deterministic ordinal algorithms can be decided by finite case analysis or linear programming.

### OP-430 · Deterministic polynomial-time solvability of ARRIVAL

- **topic** algorithms · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.28241, Sec. 1, p. 3 — *ARRIVAL in cube-root subexponential time*

Does there exist a deterministic algorithm that solves the ARRIVAL problem on switch digraphs in polynomial time? In ARRIVAL, one is given a directed graph $G = (V, E)$ on $n$ vertices with two designated sink terminals $t, t' \in V$ of out-degree zero, an origin vertex $o \in V$, and for each non-terminal vertex $v \in V \setminus \{t, t'\}$, an ordering of its two outgoing arcs into a first (initially active) arc and a second (initially inactive) arc, such that every vertex has a directed path to $\{t, t'\}$. A token starts at $o$ and moves along the active out-arc of its current vertex, upon which the vertex switches its active out-arc. The problem is to decide whether the token reaches $t$ before $t'$.

> This raises the question of whether Arrival can be solved in polynomial time.

*Why:* ARRIVAL is one of the premier problems known to lie in NP ∩ coNP for which no polynomial-time algorithm is known. While this paper improves the upper bound from n^{O(sqrt(n))} to 2^{O(n^{1/3} log^{2/3} n)}, the existence of a deterministic polynomial-time algorithm remains open.

*In Lean:* An instance of ARRIVAL is formalized as a finite switch digraph: a finite vertex set `V` with two distinguished sinks `t, t' : V`, an origin `o : V`, and for each other vertex a pair of outgoing edges ordered by an active bit `V \to Fin 2`. The state consists of the token position and the current edge choices `V \to Fin 2`. The deterministic step function transitions the token along the active arc and toggles the switch. The termination condition (reaching t or t') is well-founded. The problem asks whether the language of ARRIVAL instances reaching t before t' is decidable in deterministic polynomial time (e.g. in `Computability.Language.P`). For any concrete finite graph, the reachability query is computable via `#eval` or `decide`.

### OP-99 · Polynomial-time (4/3 + ε)-approximation for weighted 3-set packing

- **topic** approximation · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.10036, Thm 1.1; the paper does not ask it — *Breaking the $\sqrt{3}$ Barrier for Maximum Weighted $3$-Set Packing*

Let an instance of Maximum Weighted $3$-Set Packing consist of a finite ground set $U$, a family $\mathcal{S}$ of subsets of $U$ with $|S| \le 3$ for each $S \in \mathcal{S}$, and a weight function $w : \mathcal{S} \to \mathbb{Q}_{>0}$. A packing is a collection $A \subseteq \mathcal{S}$ of pairwise disjoint sets, and an optimum packing $O$ maximizes $\sum_{S \in O} w(S)$. Does there exist, for every fixed $\varepsilon > 0$, a deterministic polynomial-time algorithm that computes a packing $A$ satisfying $\sum_{S \in O} w(S) \le (4/3 + \varepsilon) \sum_{S \in A} w(S)$?

*Why:* The best polynomial-time approximation ratio for unweighted 3-Set Packing is 4/3 + ε. The present work improves the ratio for weighted 3-Set Packing from sqrt(3) ≈ 1.732 to 1.6908, breaking the squared-weight local search barrier. The known NP-hardness lower bound is only 95/94 ≈ 1.0106. Whether weighted 3-Set Packing can match the 4/3 ratio of the unweighted case remains open.

*In Lean:* In Lean 4 using Mathlib's `Finset` and `PairwiseDisjoint`, define a 3-set packing instance as `S : Finset (Finset α)` with `∀ s ∈ S, s.card ≤ 3` and weights `w : Finset α → ℚ`. The optimal weight is the maximum of `∑ s ∈ A, w s` over pairwise disjoint subfamilies `A ⊆ S`. The question asserts the existence of a polynomial-time algorithm achieving approximation ratio 4/3 + ε for every ε > 0. Although the asymptotic complexity claim is not decidable by finite computation, the approximation factor on finite families of small conflict graphs can be formulated and checked algorithmically.

### OP-154 · Approximation ratio strictly below 6 for metric heterogeneous TSP

- **topic** approximation · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.12195, Theorem 1.1; the paper does not ask it — *Improved Approximations for Vehicle Routing with Nonuniform Speeds*

Let $(V, d)$ be a finite metric space with a designated depot vertex $r \in V$ and client set $V^\circ = V \setminus \{r\}$. Given $k \in \mathbb{N}_{\ge 1}$ vehicles with positive speeds $s_1, \dots, s_k \in \mathbb{Q}_{>0}$, a feasible solution to the heterogeneous traveling salesman problem (HetTSP) is a tuple of $k$ closed walks $(T_1, \dots, T_k)$ each starting and ending at $r$ (possibly empty) such that every client $v \in V^\circ$ is visited by at least one tour $T_i$. The makespan of the solution is $\max_{1 \le i \le k} \ell(T_i) / s_i$, where $\ell(T_i) = \sum_{j=1}^m d(u_{j-1}, u_j)$ for a walk $T_i = (u_0, u_1, \dots, u_m)$ with $u_0 = u_m = r$. Let $\mathrm{OPT}_{\mathrm{HetTSP}}$ denote the infimum makespan over all feasible solutions. Does there exist a polynomial-time algorithm for HetTSP that, on every finite metric instance, outputs a feasible solution with makespan at most $\rho \cdot \mathrm{OPT}_{\mathrm{HetTSP}}$ for a constant factor $\rho < 6$?

*Why:* Theorem 1.1 establishes the first single-digit constant-factor approximation algorithm for HetTSP with nonuniform vehicle speeds, achieving a ratio of 6 and improving upon the previous guarantee of 90(1+δ) from 2016. When all vehicle speeds are identical, the classical 1978 tour-splitting method combined with Christofides' algorithm yields an approximation ratio of 5/2. For nonuniform speeds, APX-hardness inherited from metric TSP and makespan scheduling leaves a significant gap between known lower bounds (at least 2 under standard complexity assumptions) and the upper bound of 6. Whether the layered decomposition technique or an alternative relaxation can bridge this gap to achieve an approximation ratio strictly below 6—or match the equal-speed ratio of 5/2—remains open.

*In Lean:* In Lean 4 / Mathlib, this problem can be formalized using standard combinatorial definitions: (1) a finite type `V` with a distance function `d : V → V → ℝ` satisfying metric axioms (or `PseudoMetricSpace V`); (2) a designated depot `r : V` and client subset `V \ {r}`; (3) vehicle speeds `s : Fin k → ℝ_{>0}`; (4) a tour defined as a list of vertices starting and ending at `r`, with length defined by summing consecutive distances; (5) the makespan objective `⨆ i, length (T i) / s i` and optimal makespan `OPT = ⨅ T_feasible, makespan T`. The open question asks whether there exists a polynomial-time computable function (via `Computability` in Mathlib or an explicit algorithmic function on discrete representations) that produces tours with `makespan ≤ ρ * OPT` for some rational constant `ρ < 6`. For small instances (e.g. k=2, |V| ≤ 5), the optimal makespan and feasibility can be computed and verified by exhaustive evaluation (`decide`).

### OP-438 · Approximation ratio strictly greater than 2/3 for residual maximum matching

- **topic** approximation · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27833, Sec. 6 — *A 2/3-Approximation Algorithm for the Residual Maximum Matching Problem in General Graphs*

Let $G = (V, E)$ be a finite simple undirected graph. Let $\nu(G)$ denote the matching number of $G$, and let $\mathcal{M}(G)$ denote the set of all maximum matchings of $G$. The residual maximum matching problem asks to find a maximum matching $M \in \mathcal{M}(G)$ maximizing $\nu(G \setminus M)$, whose optimum is $L(G) = \max_{M \in \mathcal{M}(G)} \nu(G \setminus M)$. Does there exist a polynomial-time algorithm that achieves an approximation ratio strictly greater than $2/3$ for the residual maximum matching problem on general unweighted graphs? That is, does there exist a constant $\alpha > 2/3$ and a polynomial-time algorithm that, given any finite simple graph $G$, outputs a maximum matching $M \in \mathcal{M}(G)$ satisfying $\nu(G \setminus M) \ge \alpha L(G)$?

> Further research may investigate whether stronger local improvement conditions can yield a ratio better than $2/3$ , and how the structural analysis developed here can be extended to the residual maximum matching problem in weighted graphs.

*Why:* The paper proves that any maximum matching satisfying property (S), obtained via single-edge exchanges, guarantees a 2/3-approximation to the residual maximum matching number, and this bound is tight for property (S). The author poses whether stronger local improvement conditions or other polynomial-time methods can achieve an approximation ratio strictly exceeding 2/3.

*In Lean:* In Lean 4 with Mathlib's `SimpleGraph`, a matching is a subgraph satisfying `IsMatching`. For a finite graph `G`, `matchingNum G` is the maximum cardinality of a matching. The residual maximum matching optimum is `L G = ⨆ (M : G.Subgraph) (hM : IsMaximumMatching G M), matchingNum (G \ M)`. The problem asks whether there exists a polynomial-time computable function `f : SimpleGraph (Fin n) → Subgraph` producing a maximum matching `M` such that `3 * matchingNum (G \ M) ≥ (2 + ε) * L G` for some constant `ε > 0`. For small graphs, exhaustively checking all local minima under 2-edge exchanges is decidable.

### OP-358 · Decidability of Reachability for Symmetric d-Counter Machines with d >= 3

- **topic** automata · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.23495, Conjecture 3 — *Symmetric two-counter machines*

Let d ≥ 3 be an integer. A d-counter machine M = (Q, T) consists of a finite state set Q and transitions T ⊆ Q × I × Q, where instructions I are counter updates update(w) with w ∈ ℤ^d and zero-tests zero-test(i) for i ∈ {1, ..., d}. The machine is symmetric if its update transitions are invariant under the action of the full symmetric group S_d on coordinates (with no symmetry restriction on zero-tests). Is the configuration-to-configuration reachability problem decidable for symmetric d-counter machines?

> In particular, is the reachability problem still decidable for symmetric 3-counter machines, whose update transitions are invariant under all 6 permutations of the 3 counters?

*Why:* The paper proves decidability for symmetric 2-counter machines (Theorem 1) and undecidability for cyclic permutation groups of order d >= 3 (Theorem 2), but leaves open whether symmetry under the full symmetric group S_d makes reachability decidable for d >= 3.

*In Lean:* Define a d-counter machine as an LTS on configurations Q × (Fin d → ℕ), where transitions apply vector additions in ℤ^d (staying non-negative) or test coordinates for 0. The symmetry condition asserts invariance of update transitions under permutations of Fin d (via `Equiv.Perm (Fin d)`). The problem asks for the existence of a decision procedure for `Relation.ReflTransGen step s t`.

### OP-88 · Universal Constant for General-to-Internal Collage System Conversion

- **topic** automata · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.04520, Sec. 7, para. 2 — *A Factor-5 Conversion to Internal Collage Systems*

Let $\Sigma$ be a finite alphabet. A collage system $\mathcal{C}$ over $\Sigma$ is an acyclic sequence of nonterminal definitions $X_1, \dots, X_m$, where each nonterminal $X_i$ is defined by exactly one rule of the following types:
1. an atomic character: $X_i \to a$ for $a \in \Sigma$;
2. a concatenation: $X_i \to Y Z$ where $Y, Z \in \{X_1, \dots, X_{i-1}\}$;
3. a repetition: $X_i \to Y^r$ with integer $r > 2$ and $Y \in \{X_1, \dots, X_{i-1}\}$;
4. a substring truncation: $X_i \to Y[b..e)$ with $1 \le b < e \le |\langle Y \rangle| + 1$ and $Y \in \{X_1, \dots, X_{i-1}\}$, where $\langle Y \rangle$ is the string derived by $Y$.

The size of $\mathcal{C}$ is $|\mathcal{C}| = m$. The string generated by $\mathcal{C}$ is $\langle X_m \rangle$. A nonterminal $X_j$ is structurally reachable from $X_m$ if there is a directed path from $X_m$ to $X_j$ in the dependency graph consisting exclusively of concatenation and repetition edges (truncation edges $X \to Y[b..e)$ do not expose $Y$). A collage system is internal if every nonterminal $X_1, \dots, X_m$ is structurally reachable from $X_m$.

For a nonempty string $T \in \Sigma^+$, let $c(T)$ denote the minimum size of a collage system generating $T$, and let $\widehat{c}(T)$ denote the minimum size of an internal collage system generating $T$.

Can the universal conversion constant 5 be strictly reduced? That is, does there exist a constant $C < 5$ such that for all nonempty strings $T$, $\widehat{c}(T) \le C \cdot c(T)$?

> The analysis still contains deliberate slack. Every live original truncation lineage is allowed the full four-helper Case-2 budget, and every generated lineage receives a two-helper baseline even if it later becomes internal without creating helpers. It is therefore natural to ask whether the universal conversion constant can be reduced further.

*Why:* The paper proves an upper bound of $5m$ (and more precisely $4m+a-b$, where $a$ is the number of original truncation rules and $b$ is the breaker count) for converting an arbitrary collage system of size $m$ into an equivalent internal collage system. The proof intentionally allows worst-case helper charges to each lineage, suggesting that a tighter accounting could further reduce the constant.

*In Lean:* A collage system over an alphabet $\Sigma$ can be formalized in Lean 4 as a structure containing a size $m : \mathbb{N}$ and a sequence of productions `rule : Fin m \to CollageRule (Fin m) \Sigma`, where `CollageRule` is an inductive type with constructors `char (a : \Sigma)`, `concat (y z : Fin m)`, `rep (y : Fin m) (r : \mathbb{N})`, and `trunc (y : Fin m) (b e : \mathbb{N})`, with the acyclicity invariant that referenced variables precede the rule index. The string evaluation `eval : Fin m \to List \Sigma` is defined by well-founded recursion. Structural reachability is the reflexive-transitive closure of dependencies through `concat` and `rep` only. Internality requires all nonterminals to be structurally reachable from the start symbol `Fin.last`. The minimum sizes $c(T)$ and $\widehat{c}(T)$ are defined via `sInf` over sizes of systems generating $T$. The open question asks whether `\exists C < 5, \forall T : List \Sigma, T \ne [] \to \widehat{c}(T) \le C * c(T)`. For any small alphabet and small string lengths, the spaces of collage systems up to a given size are finite and decidable by exhaustive search.

### OP-133 · Expressiveness of Unambiguous Cactus Automata

- **topic** automata · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.11717, Thm 1.1, Sec. 4; the paper does not ask it — *Every Regular Language Has a Bipartite Cactus Automaton*

Does every regular language admit an unambiguous finite automaton (an ε-free NFA in which every accepted word has a unique accepting run) whose transition graph is a bipartite cactus? If not, which subclass of regular languages is characterized by unambiguous bipartite cactus NFAs?

*Why:* The paper proves that every regular language has an epsilon-free NFA with a bipartite cactus transition graph, heavily exploiting nondeterminism and state duplication. In Section 4, the authors suggest investigating restrictions forced by the cactus property in deterministic, unambiguous, and finitely ambiguous automata. For deterministic automata, planarity is already known to strictly restrict the class of recognizable languages (Book and Chandra, 1976). Whether unambiguous finite automata (where every accepted word has a unique accepting run) can recognize all regular languages with a bipartite cactus transition graph remains untouched and open.

*In Lean:* Define an unambiguous finite automaton (UFA) in Lean as an NFA where for every word `w`, the set of accepting runs on `w` is a subsingleton (`Subsingleton (AcceptingRun A w)`). The problem asks whether for every regular language `L`, there exists a UFA `A` accepting `L` whose transition graph is a bipartite cactus. Counterexamples or small instances over small alphabets could be tested via SAT/SMT or exhaustive search on small candidate state spaces.

### OP-136 · Polynomial versus Polylogarithmic Word Separation by Permutation Automata

- **topic** automata · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.11098, Section 1; the paper does not ask it — *An Improved Lower Bound for Separating Words by Permutation Automata*

Let \operatorname{Sepp}(n) denote the maximum over all pairs of distinct binary words u, v \in \{0, 1\}^* of length at most n of the minimum number of states in a deterministic finite automaton whose input letters act as permutations on the state set that separates u and v. Does there exist a constant \varepsilon > 0 such that \operatorname{Sepp}(n) = \Omega(n^\varepsilon) as n \to \infty, or is \operatorname{Sepp}(n) = (\log n)^{O(1)}?

*Why:* Robson (1996) proved an upper bound of O(\sqrt{n}) for separating length-n words by permutation automata. The present paper improves the lower bound from (3/2 - o(1)) log n (Bulatov et al., arXiv:1609.03199) to \Omega(\log n \log \log n). A substantial gap remains between this polylogarithmic lower bound and the O(\sqrt{n}) upper bound, leaving completely open whether the true complexity is polynomial n^{\Omega(1)} or polylogarithmic (\log n)^{O(1)}.

*In Lean:* In Lean, a permutation automaton over alphabet Fin 2 consists of a finite type Q with two permutations σ₀, σ₁ : Equiv.Perm Q, an initial state q₀ : Q, and an accepting set F : Set Q. Define word evaluation on Q by list fold, and separation of words u, v : List (Fin 2) by accepting one and rejecting the other. Define Sepp(n) as the maximum over all distinct u, v of length at most n of the minimum Fintype.card Q of a permutation automaton separating them. Small instances (e.g. n ≤ 6) can be decided by exhaustive search over permutation automata.

### OP-137 · Positive Binary Symmetric Group Identities of Maximum Element Order Scale

- **topic** automata · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.11098, Section 5.1; the paper does not ask it — *An Improved Lower Bound for Separating Words by Permutation Automata*

For each integer k \ge 1, let \mathfrak{S}_k be the symmetric group on k elements, and let \ell_{+,2}(k) be the minimum common length of a pair of distinct words u, v \in \{0, 1\}^* such that u(\sigma_0, \sigma_1) = v(\sigma_0, \sigma_1) for every pair of permutations \sigma_0, \sigma_1 \in \mathfrak{S}_k. Does there exist a constant C > 0 such that \log \ell_{+,2}(k) \le C \sqrt{k \log k} for all sufficiently large k?

*Why:* Theorem 1.2 constructs positive binary identities of \mathfrak{S}_k of length \exp(O(k / \log k)). In Section 5.1, the authors note that the maximum element order in \mathfrak{S}_k is Landau's function M(k) = \exp((1+o(1))\sqrt{k \log k}), and that any numerical identity has length at least M(k)/2. Constructing positive binary identities of length M(k)^{O(1)} = \exp(O(\sqrt{k \log k})) would achieve the conjectured optimal numerical identity length and yield the improved lower bound \operatorname{Sepp}(n) = \Omega((\log n)^2 / \log \log n).

*In Lean:* In Lean, represent binary words as List (Fin 2). For k : ℕ, permutations are Equiv.Perm (Fin k). The evaluation of a word u on a pair (σ₀, σ₁) : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) is defined by mapping 0 ↦ σ₀ and 1 ↦ σ₁ and folding group multiplication. A positive binary identity of \mathfrak{S}_k is a pair of distinct words u, v such that eval u (σ₀, σ₁) = eval v (σ₀, σ₁) for all pairs. Let ℓ_{+,2}(k) be the minimum common length |u| = |v| of such an identity. Small cases (k ≤ 4) can be verified by exhaustive search over short words.

### OP-285 · Optimal Leading Constant for Complementation of Two-Way Deterministic Finite Automata

- **topic** automata · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.18897, Sec. 9 — *A Factor-Two Lower Bound for Complementing Two-Way Deterministic Finite Automata*

Let $\operatorname{sc}(L)$ denote the two-way deterministic state complexity of a regular language $L \subseteq \Sigma^*$ (the minimum number of states of a 2DFA recognizing $L$ with acceptance at the left endmarker and rejection by halting or looping). For an integer $n \ge 1$, let $C(n) = \max \{ \operatorname{sc}(\Sigma^* \setminus L(A)) : A \text{ is a 2DFA with } |Q_A| \le n \}$. What is the optimal asymptotic leading constant $c = \limsup_{n \to \infty} \frac{C(n)}{n}$? In particular, is $c = 2$, or does there exist a family of $n$-state 2DFAs whose complement requires $(c - o(1))n$ states for some $c \in (2, 4]$?

> The witness reaches the $2n$ upper bound for direction-determinate sources. For general sources, the bound $2n+2b$ shows that a larger leading constant requires linearly many states that can be entered from both directions. The optimal general constant remains between two and four.

*Why:* The paper proves that direction-determinate n-state 2DFAs can be complemented in 2n states, and general n-state 2DFAs in 2n+2b <= 4n states, where b is the number of states entered from both directions. It establishes a lower bound of 2n states using a direction-determinate witness over a 3-letter alphabet, leaving open the exact leading constant for general sources between 2 and 4.

*In Lean:* Two-way deterministic finite automata can be formalized in Lean 4 as a structure with a finite state type `Q`, tape alphabet `α`, transition function `δ : Q × (α ⊕ TapeEnd) → Option (Q × Dir)`, initial state `s : Q`, and accepting state `f : Q` at the left endmarker. A configuration is `Q × ℕ`. The language `L(M)` consists of words whose computation reaches `(f, 0)`. The state complexity `sc L` is the infimum of `Fintype.card Q` over 2DFAs recognizing `L`. The worst-case complementation complexity `C(n)` is the maximum of `sc (L(M)ᶜ)` over `|Q| ≤ n`. Small cases for fixed small $n$ (such as $n \in \{2, 3\}$) are decidable by finite search over transition tables.

### OP-231 · Product-measure Fourier entropy-influence bound for weighted threshold functions

- **topic** circuits · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16069, Sec. 9.2 — *Fourier entropy of threshold functions and their compositions*

Does there exist an absolute constant $C > 0$ such that for every $n \ge 1$, every product probability measure $\mu = \bigotimes_{i=1}^n \mu_i$ on $\{-1, 1\}^n$ with marginals $q_i = \mu_i(\{1\}) \in (0, 1)$, and every weighted linear threshold function $f(x) = \operatorname{sgn}(\sum_{i=1}^n w_i x_i - \theta)$ (where $w \in \mathbb{R}^n, \theta \in \mathbb{R}$), the non-empty Fourier entropy under $\mu$ satisfies
$$\mathsf{H}_{\mu}^{+}(f) \le C \bigl(\mathsf{I}_{\mu}(f) - \operatorname{Var}_{\mu}(f)\bigr),$$
where $\mathsf{H}_{\mu}^{+}(f) = \sum_{S \subseteq [n], S \neq \varnothing} \widehat{f}_{\mu}(S)^2 \log_2 \frac{\prod_{i \in S} 4 q_i (1 - q_i)}{\widehat{f}_{\mu}(S)^2}$, $\mathsf{I}_{\mu}(f) = \sum_{i=1}^n \mathbb{P}_{X \sim \mu}[f(X) \neq f(X^{\oplus i})]$, and $\operatorname{Var}_{\mu}(f) = 1 - \mathbb{E}_{\mu}[f]^2$?

> The next composition question is whether an absolute constant $C$ satisfies   $\mathsf{H}_{\mu}^{+}(f)\leq C\bigl(\mathsf{I}_{\mu}(f)-\Var_{\mu}(f)\bigr)$    for every weighted linear threshold function and every product measure.

*Why:* Theorem 6.6 settles this inequality for symmetric threshold functions with C_T = 80 + 460 / ln 2 under every product measure. The general weighted case is left open and is required to establish read-once composition with arbitrary weighted internal gates without balance assumptions.

*In Lean:* Stated using Mathlib's probability and discrete Fourier analysis: define product measures mu on the discrete hypercube {-1, 1}^n with marginal biases q_i in (0, 1). Define the normalized Fourier-Walsh basis with respect to mu, the spectral entropy H_mu^+(f) = sum_{S != empty} \hat{f}_mu(S)^2 log(prod_{i in S} 4 q_i (1 - q_i) / \hat{f}_mu(S)^2), total influence I_mu(f) = sum_i Inf_i^mu(f), and variance Var_mu(f). The question is whether there exists a constant C > 0 such that every LTF f satisfies H_mu^+(f) <= C * (I_mu(f) - Var_mu(f)). For any fixed n and small rational weights, this is verifiable by global numerical optimization / certification.

### OP-278 · Separation of Majority from ACC0

- **topic** circuits · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.19174, Sec. 1, lines 135-136 — *Majority and Torus Polynomials: Bounded-Lift Lower Bounds and Explicit Constructions*

Is the Majority function family $(\mathsf{MAJ}_n)_{n \ge 1}$ contained in the complexity class $\mathsf{ACC}^0$? That is, do there exist constants $d \in \mathbb{N}$, $c \in \mathbb{N}$, and an integer modulus $m \ge 2$ such that for every $n \ge 1$, the function $\mathsf{MAJ}_n : \{0,1\}^n \to \{0,1\}$ (where $\mathsf{MAJ}_n(x) = 1$ if $\sum_{i=1}^n x_i > n/2$ and $0$ otherwise) is computed by a Boolean circuit of depth at most $d$ and size at most $n^c$ with unbounded fan-in AND, OR, NOT, and modular gates $\mathrm{MOD}_m$?

> There was little progress on obtaining lower bounds against $\mathsf{ACC}^{0}$ until Williams [ Wil14 ] showed that $\mathsf{NEXP}$ (nondeterministic exponential time) is not contained in the class. Murray and Williams [ MW18 ] improved this result from $\mathsf{NEXP}$ to $\mathsf{NQP}$ (nondeterministic quasi-polynomial time). A major open question is whether the Majority function is in $\mathsf{ACC}^{0}$ .

*Why:* Separating Majority from ACC0 is the overarching open question motivating the torus polynomial approximation framework introduced by Bhrushundi et al. (2019).

*In Lean:* In Lean 4, circuit classes can be defined via a type of circuits with gates `And`, `Or`, `Not`, and `Mod m` for fixed $m$. The question asks whether there exist $d, c : \mathbb{N}$ and $m \ge 2$ such that for every $n : \mathbb{N}$, `strictMajority n` is computable by an $\mathrm{ACC}^0[m]$ circuit of depth at most $d$ and size at most $n^c$.

### OP-210 · Surjectivity of Grundy values of trees in the Game of Arrows

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.15145, Conjecture 11.1 — *Nim heaps in the Game of Cycles: the parity conjecture fails on trees*

In the Game of Arrows on finite trees (normal-play impartial game where players alternate orienting unmarked edges without creating any sink or source, with the last player to move winning), does every non-negative integer g ∈ ℕ occur as the Grundy value g(T) of some finite tree T? Equivalently, does the set of attainable Grundy values contain an element in [2^r, 2^(r+1)) for every non-negative integer r?

> The Grundy values of the Game of Arrows on trees are unbounded. In fact $\mathcal{G}=\mathbb{N}$ : every non-negative integer is the Grundy value of some tree.

*In Lean:* Define the Game of Arrows on a finite tree T: positions are edge-orientations without sinks or sources. The Grundy value g(T) is defined via normal-play Sprague-Grundy mex recursion (using combinatorial game definitions in Mathlib). The conjecture asserts that the set of attainable Grundy values is all of ℕ: ∀ g : ℕ, ∃ T : Tree, grundyValue T = g. By Corollary 5.3, G is closed under bitwise XOR (nim-sum), so it suffices to show that for every r : ℕ, there exists a tree with Grundy value in [2^r, 2^(r+1)). Finite instances for g ≤ 63 are computationally verified.

### OP-508 · Expectation-Threshold Lower Bound for Picker-Chooser Games

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.30730, Conjecture 1.5 — *Probabilistic and game thresholds*

Let $X$ be a finite set and let $\mathcal{F} \subseteq 2^X$ be a non-trivial increasing family ($\emptyset \notin \mathcal{F}$, $X \in \mathcal{F}$, and $A \in \mathcal{F} \implies A' \in \mathcal{F}$ whenever $A \subseteq A' \subseteq X$). Let $b(\mathcal{F})$ denote the threshold bias of the Picker-Chooser game on $X$ with winning family $\mathcal{F}$, defined as the largest positive integer $b$ such that Picker has a winning strategy in the game where Picker offers $b$ unclaimed elements per round and Chooser keeps 1 and discards $b-1$. Let $q(\mathcal{F})$ be the expectation threshold of $\mathcal{F}$, defined as the supremum of $q \in [0, 1]$ such that there exists a cover $\mathcal{G} \subseteq 2^X$ (every $A \in \mathcal{F}$ contains some $B \in \mathcal{G}$) satisfying $\sum_{T \in \mathcal{G}} q^{|T|} \le 1/2$. Does there exist an absolute constant $\alpha > 0$ such that $b(\mathcal{F}) \ge \alpha q(\mathcal{F})^{-1}$ for every finite set $X$ and every non-trivial increasing property $\mathcal{F} \subseteq 2^X$?

> Let $X$ be a finite set and $\mathcal{F}\subseteq 2^{X}$ a non-trivial increasing property. Then    $b(\mathcal{F})\geq\alpha q(\mathcal{F})^{-1},$    for some absolute constant $\alpha>0$ .

*Why:* Resolving this conjecture would show that the bias threshold b(F) is always theta(1/q(F)), completely characterizing the bias threshold for all monotone properties up to a constant factor.

*In Lean:* The power set 2^X is Mathlib's `Finset (Finset X)`. An increasing property F is an upper set in the boolean lattice `Finset X`. The Picker-Chooser game can be formalized as an extensive-form game or inductively via alternating winning predicates tracking chosen elements S and discarded elements D. The threshold bias b(F) is the maximum b >= 1 such that Picker has a winning strategy. The expectation threshold q(F) is defined using covers G <= 2^X and polynomial sums in `Real`. Small cases (|X| <= 5) are finite combinatorial games decidable by backward induction / minimax search using `decide`.

### OP-163 · Polynomial Transient Bound for the Rational Hunger Game

- **topic** combinatorial_games · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.08949, Thm 3.8; the paper does not ask it — *Primitive periods in greedy chip-firing games*

Let $(V, P, F)$ be an irreducible rational hunger game on $n$ states with stationary distribution $\pi$ and minimal period $T$ such that $T\pi$ is integral. For an initial hunger vector $h \in \mathbb{Q}^n$ with $\sum_{i=1}^n h_i = 0$, let $\tau(h) = \min \{t \ge 0 : F^t(h) \in B\}$ denote the transient time to reach the recurrent basin $B$. Is $\tau(h)$ bounded by a polynomial in $n$, $T$, $\|h\|_\infty$, and the least common denominator of the entries of $P$?

*Why:* The paper proves that every rational hunger game trajectory on the zero-sum hyperplane is eventually periodic and converges to a unique recurrent state tiling the hyperplane by lattice shifts, but provides no quantitative bounds on the number of steps required to reach this recurrent basin as a function of the initial state or transition matrix.

*In Lean:* Define the hunger map `F` on `Fin n → ℝ` and on `Fin n → ℚ`, the recurrent basin `B = {h | F^T h = h}`, and the transient hitting time `τ(h) = Nat.find ...`. State the open question as whether `τ(h)` is bounded above by a polynomial in `n`, `T`, `‖h‖_∞`, and the maximum denominator of the entries of `P`. Small rational matrices and initial configurations can be simulated and checked with `decide`.

### OP-318 · Linear-Time Decidability of the Claw Game on Graphs with Maximum Degree 3

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21878, Sec. 6, paragraph 1 — *A Linear-Time Algorithm for the Unbiased Claw Game on Graphs with Maximum Degree 4*

Does there exist an algorithm that, given any claw-connected finite simple graph $G$ with maximum degree $\Delta(G) \le 3$, decides whether Maker has a winning strategy in the unbiased claw Maker-Breaker game on $G$ in time $\mathcal{O}(|V(G)|)$?

> We have given a linear time algorithm for the unbiased claw game on board graphs with maximum degree different from three. Can a linear running time also be achieved for graphs with maximum degree three? By Corollary 4.3 , such an algorithm would settle the complexity of the problem.

*Why:* The paper solves the unbiased claw game in linear time for all claw-connected graphs except those with maximum degree 3, reducing the general game to this case via Corollary 4.3.

*In Lean:* Defined on a finite SimpleGraph G. The game board is the edge set E(G). Winning sets are subsets S ⊆ E(G) with |S| = 3 sharing a common vertex. A winning strategy for Maker is formalized as an inductive predicate on alternating game states. For any fixed finite graph, the game is finite and Maker's win is decidable by minimax computation (decide). The question asks for an algorithm with O(|V(G)|) time complexity.

### OP-410 · Boiling Point of Partizan Arc Kayles with Bounded Degree

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24117, Sec. 5.1, Degree restrictions — *PArcK trees can get as hot as you want*

In the combinatorial game Partizan Arc Kayles (played on an edge-colored graph where Left removes a blue edge and both incident vertices, and Right removes a red edge and both incident vertices), does there exist a universal upper bound on the temperature of positions whose underlying graph has maximum degree at most 4, or where each vertex is incident to at most 2 blue edges and at most 2 red edges?

> Each vertex in a partizan arc kayles position equivalent to a domineering position has degree at most $4$ , with at most $2$ blue edges and at most $2$ red edges. The $T_{n}$ family has unbounded maximum degree, so a natural restriction would be to consider only those partizan arc kayles positions with a bounded maximum degree and/or those where the number of edges of one color incident with each vertex is bounded.

*In Lean:* A finite edge-colored graph G = (V, E_L, E_R) represents a Partizan Arc Kayles position where Left moves on E_L and Right on E_R by deleting an edge and its two endpoints. Temperature in combinatorial game theory is defined via cooling: temp(G) is the infimum of t ≥ 0 such that the cooled game G_t is a number. The problem asks whether there exists a constant C such that every edge-colored graph G with maximum degree at most 4 (or with maximum monochromatic degree at most 2) satisfies temp(G) ≤ C. Small cases on bounded-degree graphs can be searched computationally via combinatorial game thermography algorithms.

### OP-411 · Boiling Point of Grid-Embeddable Partizan Arc Kayles

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24117, Sec. 5.1, Grid structure — *PArcK trees can get as hot as you want*

Consider the family of Partizan Arc Kayles positions whose underlying graph is a finite subgraph of the 2-dimensional Cartesian grid ℤ × ℤ, with each edge arbitrarily colored blue or red (relaxing the Domineering restriction that vertical edges are blue and horizontal edges are red). Is the temperature of every such position bounded by a universal constant, or can the temperature be arbitrarily large?

> We can also consider the family of partizan arc kayles positions which can be embedded in a Cartesian grid, but relaxing the domineering condition of having vertical edges blue and horizontal edges red. Since we are restricting to graphs with maximum degree at most $4$ , these positions are a sub-family of the previous family. Thus if the temperature is still found to be unbounded (or have a constant bound larger than $2$ ) when restricting the degree, this family would be the next obvious one to consider.

*In Lean:* Positions are defined as subgraphs of the standard integer grid graph ℤ × ℤ with each edge colored blue or red. In Lean, this can be stated using a subgraph type on the grid graph with an edge-coloring function. The problem asks whether {temp(G) : G is an edge-colored grid subgraph} is bounded from above in ℝ.

### OP-509 · Picker-Chooser Bias Threshold for 3-Uniform Hypergraph Matchings

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.30730, Section 1.1, after Theorem 1.4 — *Probabilistic and game thresholds*

Let $X$ be the edge set of the complete 3-uniform hypergraph $K_n^{(3)}$ on $n$ vertices, and let $\mathcal{M}_n \subseteq 2^X$ denote the property of containing a matching of maximum possible size $\lfloor n/3 \rfloor$. Does the bias threshold $b(\mathcal{M}_n)$ for the Picker-Chooser game satisfy $b(\mathcal{M}_n) = \Theta(n^2)$, or is $b(\mathcal{M}_n) = o(n^2)$ (for example, $\Theta(n^2 / \log n)$)?

> The upper bound in the previous result comes from a straightforward estimate of $q(\mathcal{M})$ . It remains a challenging problem to determine the order of $b(\mathcal{M})$ .

*Why:* Theorem 1.4 proves c n^2 / log n <= b(M) <= C n^2 for 3-uniform hypergraph matchings, leaving a logarithmic gap between the lower and upper bounds.

*In Lean:* Vertices are `Fin n`, edges are 3-element subsets of `Fin n`, and matchings are sets of pairwise disjoint 3-sets. The property M_n is a decidable predicate on `Finset (Finset (Fin n))`. The bias threshold b(M_n) is computable for small n (n = 6 has 20 edges and matching size 2). Asymptotics in Lean would be formulated as existence of constants c > 0 and n_0 in Nat such that b(M_n) >= c * n^2 for all n >= n_0.

### OP-38 · Sylver Coinage After the Opening Move 16

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** Winning Ways for your Mathematical Plays (Vol. 3, 2nd ed.); also 'Unsolved Problems in Combinatorial Games' (Games of No Chance, MSRI Publ. 29, 1996) — *Winning Ways for your Mathematical Plays*

Sylver coinage is a two-player game. Players alternately name a positive integer that is not a sum of nonnegative integer multiples of the integers named so far. The player who names $1$ loses. Equivalently, $1$ is excluded and a player with no other legal move loses. Every play is finite, so every position is either a first-player win (N) or a second-player win (P). Question: after the first player opens with $16$, does the player to move (the second player) have a winning reply? That is, is the position $\{16\}$ an N-position or a P-position? If it is N, which replies win?

*Why:* This is a famous prize problem in combinatorial game theory. All openings below $16$ have known outcomes, and every prime $p\ge5$ is a known winning opening (a classical theorem on 'ender' primes). The game has infinitely many options until the named set has gcd $1$, so plain search does not apply directly. Positions with gcd $1$ reduce to numerical semigroups with finitely many gaps. Recent computational campaigns (2025-2026) have certified hundreds of thousands of sub-positions under $\{16\}$, but they report that the opening remains undecided.

*In Lean:* Positions are `Finset ℕ`, and `legal S n := n ≥ 1 ∧ n ∉ AddSubmonoid.closure S`. Termination: show the move relation is well-founded. The proof first reaches gcd 1, after which the complement of the closure is finite. Define `isP` by `WellFounded.fix`. The conjecture-free statement is `Decide (isP {16})`. Partial results are certified sub-positions `isP {16, a, b, …}`, proved by explicit move tables and `decide`/`native_decide`.

### OP-162 · Characterization of Periodic Firing Words in Fixed-Priority Chip-Firing

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.08949, Sec. 4, after Thm 4.1 — *Primitive periods in greedy chip-firing games*

Let $D=(V,E)$ be a finite strongly connected digraph, and let $\prec$ be a total order on $V$. Let $\Delta_D$ be the Laplacian matrix of $D$, and let $\rho \in \mathbb{N}^V$ be the primitive generator of the integer left kernel of $\Delta_D$, with $\ell_D = \sum_{v \in V} \rho_v$. Under the fixed-priority chip-firing map $\Phi$, which at each step fires the $\prec$-least vertex with at least as many chips as its out-degree, every active periodic orbit has period $\ell_D$ and vertex firing count vector $\rho$. What is the characterization of the words in $V^{\ell_D}$, up to cyclic rotation, that can occur as the firing sequence of an active periodic orbit of $\Phi$?

> A problem of particular interest is therefore to characterize, for a fixed strongly connected digraph $D$ and priority order $\prec$ , the words, considered up to cyclic rotation, that occur as the firing words of active periodic orbits of $\Phi$ .

*Why:* Theorem 4.1 proves that every active periodic orbit has least period equal to the sum of coordinates of the primitive kernel vector and fires each vertex with that exact frequency. The specific sequential orderings of these firings that can actually appear remain uncharacterized.

*In Lean:* In Lean 4, define a directed graph `D = (V, E)` on a finite type `V`, its Laplacian matrix `Δ_D`, and the priority map `Φ : (V → ℕ) → (V → ℕ)` choosing the `≺`-least legal vertex. Define active periodic orbits and their firing words as elements of `List V` modulo cyclic equivalence. For small graphs and small chip configurations, realizable firing words are computable via finite state graph traversal using `decide`.

### OP-180 · Game Chromatic Number of Complete Multipartite Graphs with Triples

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.12508, Open problem 5.1 — *The Game Chromatic Number of Complete Multipartite Graphs with Singletons and Large Parts*

Let A, C, D be non-negative integers with A + C + D ≥ 1, and let r₁ ≥ r₂ ≥ ... ≥ r_D ≥ 4 be integers. Let K_{1^A, 3^C, r₁, ..., r_D} denote the complete multipartite graph with A singleton parts, C parts of size 3, and D parts of sizes r₁, ..., r_D. In the graph coloring game played on a graph G with k colors, Alice and Bob alternate coloring uncolored vertices of G with a legal color from {1, ..., k} such that no two adjacent vertices share a color, with Alice playing first. Alice wins if all vertices are successfully colored, and Bob wins if at any point an uncolored vertex cannot be legally colored. The game chromatic number χ_g(G) is the minimum integer k for which Alice has a winning strategy. What is an exact closed-form expression for χ_g(K_{1^A, 3^C, r₁, ..., r_D}) in terms of A, C, D and the sequence (r₁, ..., r_D)?

> Find the exact formula for $\chi_{g}$ for all complete multipartite graphs $K_{1^{A},3^{C},r_{1},\dots,r_{D}}$ where $r_{1}\geq r_{2}\geq\dots\geq r_{D}\geq 4$ .

*Why:* The paper completely resolves the case C = 0 (no parts of size 3) when all non-singleton parts have size at least 4, but explicitly poses finding an exact formula when parts of size 3 are also present.

*In Lean:* The graph coloring game on a finite graph G can be formalized as an extensive-form game of perfect information with finite horizon (at most |V(G)| moves), or recursively via minimax on the game tree of valid partial proper colorings σ : V(G) → Option(Fin k). Complete multipartite graphs are defined in Mathlib as `completeMultipartiteGraph`. For any fixed small tuple (A, C, D, r₁,...,r_D), the exact value of χ_g is computable by finite game-tree search and decidable by `decide`.

### OP-412 · Unbounded Temperature of Partizan Arc Kayles in Graphs of Large Girth

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.24117, Sec. 5.1 — *PArcK trees can get as hot as you want*

For every fixed integer g ≥ 3, does there exist a sequence of finite edge-colored graphs G_k with girth at least g such that the temperatures of G_k in Partizan Arc Kayles satisfy temp(G_k) → ∞ as k → ∞?

> In particular, can we still have unbounded temperature in dense graphs or in graphs of large girth? Are there other families of trees with alternating coloring and high degree where the temperature grows more quickly compared to the size of the board?

*In Lean:* Girth is the minimum length of a cycle in the graph. The statement can be formalized as: for every g : ℕ with g ≥ 3 and every M : ℝ, there exists a finite edge-colored graph G such that the girth of G is at least g and the temperature of G in Partizan Arc Kayles is strictly greater than M.

### OP-40 · Guy's Conjecture: Finite Octal Games Are Eventually Periodic

- **topic** combinatorial_games · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** Winning Ways for your Mathematical Plays; 'Unsolved Problems in Combinatorial Games' (Games of No Chance, MSRI Publ. 29, 1996) — *Winning Ways for your Mathematical Plays*

A finite octal game is given by a code $0.d_1d_2\dots d_k$ with digits $d_j\in\{0,\dots,7\}$. On a position (a multiset of heaps), a move takes one heap of size $h$ and removes $j\le h$ tokens from it. The remainder $h-j$ is left as zero heaps if bit $1$ of $d_j$ is set (requires $h=j$). It is left as one nonempty heap if bit $2$ is set (requires $h>j$). It is left as two nonempty heaps $a+b=h-j$, $a,b\ge1$, if bit $4$ is set. Under normal play, the single-heap Grundy values are $G(h)=\operatorname{mex}$ of $G(h-j)$ (bit 2), of $0$ (bit 1, $h=j$) and of $G(a)\oplus G(b)$ (bit 4). Conjecture: for every finite octal code, the sequence $G$ is eventually periodic. The smallest unresolved examples include $0.007$.

*Why:* This is the central conjecture of impartial heap games. The octal periodicity theorem makes eventual periodicity checkable for a single game once a long enough periodic stretch is observed. Many octal games have been settled this way, but several small codes ($0.007$ and others) show no period after hundreds of millions of values. Proving it for even a single such game, or finding a non-periodic finite octal game, would be a landmark.

*In Lean:* Encode the code as `List (Fin 8)` and define `G : ℕ → ℕ` by strong recursion with `Nat.testBit`. The conjecture is `∀ code, ∃ N p, 0 < p ∧ ∀ n ≥ N, G code (n+p) = G code n`. The octal periodicity theorem (a finite check suffices) is itself a nice Lean target. First check overlap with google-deepmind/formal-conjectures.

### OP-39 · Periodicity of Grundy's Game

- **topic** combinatorial_games · **origin** stated · **tractability** 1/5 · **interest** 3/5
- **source** Winning Ways for your Mathematical Plays — *Winning Ways for your Mathematical Plays*

In Grundy's game a position is a multiset of heap sizes. A move picks one heap of size $n$ and splits it into two nonempty heaps of different sizes $a+b=n$, $a\ne b$. A player with no move loses (normal play). The Grundy value of a single heap is $g(n)=\operatorname{mex}\{g(a)\oplus g(b): a+b=n,\ 1\le a<b\}$, where $\oplus$ is bitwise XOR and $g(1)=g(2)=0$. Question: is the sequence $g$ eventually periodic, i.e., are there $N$ and $p\ge1$ with $g(n+p)=g(n)$ for all $n\ge N$?

*Why:* Grundy's game is the best-known test case for (non-)periodicity of impartial heap games. It is conjectured to be eventually periodic. Very long computations (the first $2^{35}$ values have been reported) show no period, but the values grow very slowly and show strong structure, e.g. almost all values are $0,1,2$ mod small patterns. No proof technique is known in either direction.

*In Lean:* Define `g : ℕ → ℕ` by strong recursion, with mex over `Finset.image (fun a => g a ^^^ g (n - a)) (Finset.Ico 1 ((n+1)/2))` taking care of a<b. The conjecture is `∃ N p, 0 < p ∧ ∀ n ≥ N, g (n + p) = g n`. Small values can be checked with `decide`. A Sprague–Grundy bridge to the actual game is available via the CGT library ideas in Mathlib's `SetTheory.PGame`.

### OP-41 · Hex: Classify All Opening Moves on the 10×10 Board

- **topic** combinatorial_games · **origin** stated · **tractability** 1/5 · **interest** 3/5
- **source** Scalable Parallel DFPN Search (Computers and Games 2013, LNCS 8427) — *Scalable Parallel DFPN Search*

Hex on an $n\times n$ rhombic board of hexagonal cells: Black owns the top and bottom sides and White owns the left and right sides. Players alternately place a stone of their colour on an empty cell, with Black moving first. A player wins on forming a connected chain of their stones joining their two sides. Draws are impossible, and the first player wins on an empty board, by a non-constructive strategy-stealing argument. For each cell $c$, let $\mathrm{Win}_n(c)$ mean that Black, after opening at $c$, has a winning strategy (with White to move next and no swap rule). Question: determine $\mathrm{Win}_{10}(c)$ for all 100 cells $c$. More ambitiously, exhibit any explicit winning opening and strategy on the $11\times11$ board.

*Why:* Hex is the classical example of a game where strategy stealing proves a first-player win without a strategy. Every opening is solved for $n\le9$, while for $n=10$ only a handful are, including the centre. Nothing is known constructively for the standard $11\times11$ board. Progress is purely computational (proof-number search with virtual-connection and inferior-cell pruning), which makes certificate-checking in a proof assistant an interesting, if very large, target.

*In Lean:* Board `Fin n × Fin n` with the hex adjacency relation and colouring `Fin n × Fin n → Option Bool`. A win is `SimpleGraph.Reachable` within a colour class between the two sides. Win/loss of finite positions is defined by recursion on the number of empty cells. The statement for 10×10 is a finite but astronomically large computation, so a feasible Lean target is verifying a proof-tree certificate for small boards (n ≤ 5) or for specific openings.

### OP-42 · The Sprouts Conjecture

- **topic** combinatorial_games · **origin** stated · **tractability** 1/5 · **interest** 3/5
- **source** Computer Analysis of Sprouts (Carnegie Mellon Univ. tech. report CMU-CS-91-144, 1991); Winning Ways for your Mathematical Plays — *Computer Analysis of Sprouts*

Sprouts starts with $n$ spots in the plane. A move draws a simple curve joining two spots, or a spot to itself, that crosses no existing curve or spot. The player then places a new spot on the interior of the new curve. Each spot may be the endpoint of at most three curve-ends; a loop counts twice. A player unable to move loses (normal play). The game always ends within $3n-1$ moves. Conjecture: the first player has a winning strategy in $n$-spot Sprouts iff $n\equiv 3,4,5 \pmod 6$.

*Why:* This is a well-known conjecture about a famous topological game, and it is supported by massive computation. Outcomes are known for all $n\le62$ plus 27 larger cases up to $n=104$ ('Massively Parallel Proof-Number Search for Impartial Games and Beyond', arXiv:2511.10339), up from $n\le 44$ with a few sporadic larger values (earlier work, e.g. 'Computer analysis of Sprouts with nimbers', arXiv:1008.2320). There is no theoretical approach to the mod-6 pattern.

*In Lean:* The planar topology is the obstacle. Use the standard combinatorial encoding of Sprouts positions as planar embedded graphs (rotation systems or the region/boundary string representation used by solvers). Prove the moves equivalent to the topological game, or simply take the combinatorial model as the definition. The conjecture is `∀ n, FirstPlayerWins (start n) ↔ n % 6 ∈ {3,4,5}`. Small-n cases (n ≤ 6) are realistic `decide` targets once the encoding is fixed.

### OP-343 · Recursive-Line Equality for Second-Order Zarankiewicz Numbers at the Four Unsettled Orders

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.22875, Sec. 7, "The four open orders" — *Overtake and the recursive-line equality for second-order Zarankiewicz numbers*

Does the recursive-line equality z_2(m,n) = z_RL(m,n) hold at the four open orders (m,n) in {(12,4), (14,4), (11,5), (8,7)} in the range n <= 7, yielding the exact values z_2(12,4) = 32, z_2(14,4) = z_RL(14,4), z_2(11,5) = 37, and z_2(8,7) = 38?

> In the computed range $n\leq 7$ the orders at which the equality is left open are exactly those at which the literature supplies an interval rather than a value: $(12,4)$ , $(14,4)$ , $(11,5)$ , and $(8,7)$ . All four have $h_{\mathrm{RL}}\leq 2$ , with $h_{\mathrm{RL}}=2$  except at $(14,4)$ , where $z_{RL}(14,4)$ is only bracketed and  $h_{\mathrm{RL}}(14,4)\in\{0,2\}$ .

*In Lean:* Stated in Lean by defining the recursive-line Zarankiewicz number z_RL(m,n) and the second-order Zarankiewicz number z_2(m,n). For the four specific pairs (12,4), (14,4), (11,5), and (8,7), the questions reduce to checking whether z_2 reaches the upper bound of the known interval [z_RL, z_RL + 1], which is decidable by exhaustive search for an irreducible configuration of length z_RL + 1.

*Note:* not formalizable: OP-343 asks whether the recursive-line equality z_2(m,n) = z_RL(m,n) holds at the four open orders (12,4), (14,4), (11,5), and (8,7). Stating this faithfully in Lean requires an extensive new mathematical theory that is completely absent from Mathlib and the current knowledge base: (1) biquadratic forms and their SOS rank (the least number of squares of real bilinear forms whose sum is the displayed biquadratic form P_G); (2) the combinatorial theory of augmented bipartite graphs with 1-edges and 2-edges under simplicity constraints; (3) the second-order Zarankiewicz number z_2(m,n), defined as the maximum displayed length of an SOS-irreducible limited augmented bipartite graph; and (4) the recursive-line Zarankiewicz number z_RL(m,n), defined via the multi-rule inductive proof system of strengthened recursive rectangle admissibility (RW3+) comprising line rules, saturation rules, rectangle transfer rules, and complementary-pair resolutions. Formalizing these intertwined definitions faithfully requires developing a foundational library for biquadratic SOS rank and recursive rectangle admissibility closures.

### OP-200 · Erdos Matching Conjecture for Uniform Hypergraphs with Small Matching Number

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.16203, Section 1.2, after Conjecture 1.3 — *A Proof of the Erd\H{o}s Matching Conjecture for Large Matchings via Sharp Tail Probability for Sums of i.i.d. Nonnegative Random Variables*

Let k >= 5, s >= 1, and n >= k*(s+1) be integers. Let F be a k-uniform hypergraph on n vertices with matching number nu(F) <= s (that is, containing no s+1 pairwise disjoint edges). Is it true that the number of edges in F satisfies |F| <= max { Nat.choose (k*(s+1)-1) k, Nat.choose n k - Nat.choose (n-s) k }?

> For $k\geq 5$ , Conjecture 1.3 remains open in full generality.

*Why:* The paper resolves Conjecture 1.3 for all sufficiently large s, but leaves open the case of small s for k >= 5 (and k = 4 for s < 6004).

*In Lean:* In Lean 4, k-uniform hypergraphs on a finite vertex set Fin n can be represented as Finset (Finset (Fin n)) where each edge e in F satisfies e.card = k. The matching number nu(F) is the maximum cardinality of a pairwise disjoint subcollection of F. The extremal sizes C_k(s) = Nat.choose (k*(s+1)-1) k and M_k(n,s) = Nat.choose n k - Nat.choose (n-s) k can be expressed directly with Nat.choose. For small fixed values of n, k, s, the conjecture can be checked by finite computation or formulated as an integer linear program.

### OP-225 · Linear Piercing Bound for Axis-Parallel Rectangles

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.16703, Sec. 1, p. 2 — *Piercing boxes and products of trees*

Does there exist an absolute constant C > 0 such that every nonempty finite family F of closed axis-parallel rectangles in ℝ² satisfies τ(F) ≤ C ν(F), where τ(F) is the piercing number (minimum size of a set of points meeting every member of F) and ν(F) is the packing number (maximum size of a subfamily of pairwise disjoint members of F)?

> The weaker conjecture that $\tau(\mathcal{F})$ is linear in $\nu(\mathcal{F})$ remains open, and the previously best known bound is $\tau(\mathcal{B})=O_{d}(\nu(\mathcal{B})(\log\nu(\mathcal{B}))^{d-2}(\log\log\nu(\mathcal{B}))^{2})$ when $d\geq 2$ [ 10 ] .

*In Lean:* Axis-parallel rectangles in ℝ² can be defined as Cartesian products of two closed intervals. For a finite family F of rectangles, the packing number nu(F) is the maximum cardinality of a subset of pairwise disjoint rectangles in F, and the piercing number tau(F) is the minimum cardinality of a set of points in ℝ² intersecting every rectangle in F. The conjecture is: ∃ C : ℝ, ∀ F : Finset (Set (ℝ × ℝ)), (∀ R ∈ F, IsAxisParallelRectangle R) → (tau F : ℝ) ≤ C * (nu F : ℝ). Finite configurations can be discretized by projecting endpoints onto a finite grid.

### OP-248 · Canonical Product Submatrix Conjecture for Forbidden Configurations

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.13987, Conjecture 10 — *Forbidding $r$-extension of $C_4$ -- a counterexample of the Anstee-Sali conjecture*

Let $F$ be a fixed $(0,1)$-matrix. For any simple $(0,1)$-matrix $S$, let $\mathrm{Avoid}(S, F)$ denote the set of simple matrices obtained from $S$ by deleting zero or more columns such that $F$ is not a configuration in $A$ ($F \not\prec A$), and let $\mathrm{forb}(S, F) = \max_{A \in \mathrm{Avoid}(S, F)} \|A\|$.
For non-negative integers $a, b, c$ with $p = a + b + c \ge 1$ and $n$ divisible by $p$, define the canonical product matrix
$$U^{a,b,c}_{n/p} = I_{n/p}^{\times a} \times (I^c_{n/p})^{\times b} \times T_{n/p}^{\times c},$$
where $I_m$ is the $m \times m$ identity matrix, $I_m^c$ is its $(0,1)$-complement, and $T_m$ is the $m \times m$ upper triangular $(0,1)$-matrix.
Is it true that for every $(0,1)$-matrix $F$, there exist non-negative integers $a, b, c$ such that
$$\mathrm{forb}(n, F) = \Theta(\mathrm{forb}(U^{a,b,c}_{n/p}, F))$$
as $n \to \infty$?

> The exists $a,b,c\in\mathbb{Z}^{\geq 0}$ , s.t. let $p=a+b+c$ ,    $U^{a,b,c}_{n/p}=\underbrace{I_{n/p}\times\dots\times I_{n/p}}_{\text{a}}\times\underbrace{I^{c}_{n/p}\times\dots\times I^{c}_{n/p}}_{\text{b}}\times\underbrace{T_{n/p}\times\dots\times T_{n/p}}_{\text{c}},$    we have    ${\mathrm{forb}}(n,F)=\Theta({\mathrm{forb}}(U^{a,b,c}_{n/p},F)).$

*Why:* The 2005 conjecture that forb(n, F) is always Theta(n^{X(F)-1}) for an integer X(F) is disproved by Theorem 4. Conjecture 10 replaces it by asserting that the extremal behavior of every forbidden configuration is achieved by taking a submatrix (deleting columns) of some canonical product of identity, complementary identity, and triangular matrices.

*In Lean:* In Lean 4, represent simple binary matrices as `Matrix (Fin m) (Fin n) Bool` with injective column maps, or as `Finset (Fin m → Bool)`. Define the submatrix configuration relation $F \prec A$ via embeddings on row and column indices. For $A, B$, define the matrix product $A \times B$ by column concatenation. Define $I_m$, $I_m^c$, and $T_m$. Define $\mathrm{Avoid}(S, F)$ as the type of submatrices formed by subsets of columns of $S$ avoiding $F$, and $\mathrm{forb}(S, F)$ as its maximum column count. The conjecture is stated asymptotically using `Asymptotics.IsBigO` in both directions as $n \to \infty$. Finite instances for fixed $n$ and fixed small $F$ are decidable by finite search over submatrices.

### OP-287 · Log-concavity of longest increasing subsequence distribution for intermediate lengths

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.18235, Sec. 4, para. 2 — *On Chen's conjecture for the log-concavity of the longest increasing subsequence distribution*

Let $\mathfrak{S}_n$ be the symmetric group of permutations of $\{1, \dots, n\}$. For $w \in \mathfrak{S}_n$, let $\operatorname{LIS}(w)$ denote the length of the longest increasing subsequence in $w$, and for $1 \le k \le n$, let $P_{n,k} = \#\{w \in \mathfrak{S}_n : \operatorname{LIS}(w) = k\}$, with $P_{n,0} = P_{n,n+1} = 0$. Does the log-concavity inequality $P_{n,k}^2 \ge P_{n,k-1} P_{n,k+1}$ hold for all integers $n$ in the range $51 \le n < 10^{10^{65}}$ and all $1 \le k \le n$?

> The explicit threshold is far too large for the remaining range to be checked directly. Thus a complete proof of Conjecture 1.1 requires either substantially sharper uniform estimates or an argument that avoids a large threshold.

*Why:* Theorem 1.2 proves strict log-concavity for all n >= 10^{10^65}, and prior computational work verified it for n <= 50. The intermediate range 51 <= n < 10^{10^65} remains open.

*In Lean:* In Lean 4, permutations of [n] are represented by `Equiv.Perm (Fin n)`. An increasing subsequence can be formalized as a strictly increasing map `f : Fin m → Fin n` such that `σ ∘ f` is strictly increasing. `LIS σ` is the supremum of lengths of such subsequences. The count $P_{n,k}$ is `Finset.card {σ : Equiv.Perm (Fin n) // LIS σ = k}`. Small values of $n$ can be checked computationally using `#eval` or `decide`.

### OP-365 · Simonovits-Sos Conjecture on 3-AP-Intersecting Families

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.26243, Conjecture 1.2 — *Families that intersect in an arithmetic progression*

Let $n \ge 3$ be an integer. A non-constant 3-term arithmetic progression (3-AP) in $\{1,\dots,n\}$ is a set of the form $\{a, a+d, a+2d\}$ with $a, d \ge 1$ and $a+2d \le n$. A family $\mathcal{F} \subseteq 2^{[n]}$ is 3-AP-intersecting if for every pair of sets $F_1, F_2 \in \mathcal{F}$, the intersection $F_1 \cap F_2$ contains at least one non-constant 3-AP. Does every 3-AP-intersecting family $\mathcal{F} \subseteq 2^{[n]}$ satisfy $|\mathcal{F}| \le 2^{n-3}$ (or equivalently, does the maximum uniform density satisfy $m_3 = 1/8$)?

> For every $n\geq 3$ , a $3$ -AP-intersecting family of subsets of $[n]$ has at most $2^{n-3}$ members. Equivalently, $m_{3}=1/8$ .

*In Lean:* Define `is_3AP (S : Finset ℕ) : Prop` as `∃ a d : ℕ, d ≥ 1 ∧ S = {a, a+d, a+2*d}`. For `n ≥ 3`, consider a family `F : Finset (Finset (Finset.Iic n))` such that for all `F1, F2 ∈ F`, the intersection `F1 ∩ F2` contains the image of some 3-AP under the coercion to `Finset.Iic n`. The conjecture states that `F.card ≤ 2^(n-3)`. For fixed small $n$, this is a finite check decidable by `decide` or SAT solving.

### OP-389 · Optimality of the Product Construction for Intersection-Union Families

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.25049, Section 1, after (1.1) — *Proving the optimality of the product construction for the intersection--union problem*

Let $n, p, q$ be positive integers with $p, q \ge 2$ and $n \ge p + q$. A family $\mathcal{F} \subseteq 2^{[n]}$ is $p$-intersecting if $|F \cap F'| \ge p$ for all $F, F' \in \mathcal{F}$, and $q$-union if $|F \cup F'| \le n - q$ for all $F, F' \in \mathcal{F}$. Let $w(n,p,q) = \max \{|\mathcal{F}|/2^n : \mathcal{F} \subseteq 2^{[n]} \text{ is } p\text{-intersecting and } q\text{-union}\}$. For $t \ge 1$ and $m \ge t$, let $w(m,t) = \max \{|\mathcal{A}|/2^m : \mathcal{A} \subseteq 2^{[m]} \text{ is } t\text{-intersecting}\}$. Does the product construction always maximize the uniform measure of a $(p,q)$-family, that is, does $w(n,p,q) = \max_{n_1 + n_2 = n} w(n_1,p) w(n_2,q)$ hold for all $p, q \ge 2$ and all $n \ge p + q$?

> Frankl’s Intersection-Union Product Conjecture, first appeared in [ 8 ] in the $p=q=2$ case, asserts that such a construction always attains the maximum. In [ 12 ] , the conjecture is verified for roughly $n\leq p+q+\frac{1}{2}(p+q)^{1/3}$ .

*Why:* The paper proves the conjecture for all n ≥ 2^15 (p+q-2)^3. Prior work established it for n ≤ p+q + (1/2)(p+q)^{1/3} and for p=1 or q=1. This leaves open the intermediate range p+q < n < 2^15 (p+q-2)^3 for all p, q ≥ 2.

*In Lean:* In Mathlib, define a predicate for a family `F : Finset (Finset (Fin n))` to be `p`-intersecting (`Pairwise fun s t ↦ p ≤ (s ∩ t).card`) and `q`-union (`Pairwise fun s t ↦ (s ∪ t).card ≤ n - q`). The uniform measure is `F.card / 2^n`. The single-family Katona bound `w(m,t)` is defined similarly on `Fin m`. Small cases (e.g. n ≤ 6) can be verified by decidable computation (`decide`).

### OP-391 · Value of the Growth Exponent gamma_3 for S_3-Free Poset Dimension

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.24774, Section 1, after Theorem 2 — *On dimension of posets excluding a standard example*

Let $f(3, n)$ denote the maximum dimension of an $n$-element poset containing no standard example $S_3$ of order 3 as an induced subposet (where $S_3$ consists of minimal elements $a_1, a_2, a_3$ and maximal elements $b_1, b_2, b_3$ such that $a_i \le b_j$ if and only if $i \ne j$). Define the polynomial growth exponent $\gamma_3 = \inf\{\gamma \in [0, 1] : f(3, n) = \mathcal{O}(n^\gamma)\}$. What is the exact value of $\gamma_3$? In particular, is $\gamma_3 = 1/3$, $\gamma_3 = 2/3$, or strictly between $1/3$ and $2/3$?

> Determining the value of $\gamma_{3}$ remains an exciting open problem. Currently, we only know that $1/3\leqslant\gamma_{3}\leqslant 2/3$ .

*In Lean:* A finite poset is modeled in Lean as `[Fintype P] [PartialOrder P]`. Poset dimension `dim P` is the minimum cardinal $k$ such that $P$ embeds into a product of $k$ linear orders (or the minimum size of a realizer of linear extensions). An induced subposet is a subtype with the induced order. The standard example $S_3$ is a 6-element poset with 3 minimal elements and 3 maximal elements where $a_i < b_j \iff i \ne j$. The function $f(3, n)$ is the maximum dimension among all posets of size $n$ that do not contain an induced $S_3$. The asymptotic exponent $\gamma_3$ can be defined using `Filter.atTop` and `Asymptotics.IsBigO`. Small values of $f(3, n)$ are in principle decidable by exhaustive finite search over small posets.

### OP-395 · Equivalence of strong sl_2-actions and symmetric chain decompositions for ranked posets

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.24148, Conjecture 1.2 — *Strong $\mathfrak{sl}_2$ Actions and Symmetric Chain Decompositions*

Let $P$ be a finite ranked poset with rank function $\omega : P \to \mathbb{Z}$ satisfying $\omega(a) = \omega(b) + 2$ whenever $a \gtrdot b$, with ranks symmetric about 0 (so the minimal rank is $-n$ and the maximal rank is $n$ for some $n \in \mathbb{N}$). Is it true that $P$ admits a strong $\mathfrak{sl}_2$-action (linear operators $E, F, H$ on $\mathbb{C}P$ satisfying $[E, F] = H$, $[H, E] = 2E$, $[H, F] = -2F$, with $H x = \omega(x) x$, $E$ supported only on upward cover relations $y \gtrdot x$, and $F$ supported only on downward cover relations $y \lessdot x$) if and only if $P$ admits a symmetric chain decomposition (a partition of $P$ into disjoint saturated chains each starting at rank $-k$ and ending at rank $k$ for some $k$)?

> A ranked poset $P$ admits a strong $\mathfrak{sl}_{2}$ -action if and only if it admits a symmetric chain decomposition.

*In Lean:* In Lean 4, a finite ranked poset can be formalized via `[Fintype α] [PartialOrder α]` equipped with a rank function `rank : α → ℤ` such that `a ⋖ b → rank b = rank a + 2`. Cover relations use Mathlib's `CovBy` (`· ⋖ ·`). The operators E and F are linear maps or matrices in `α → α → ℂ` with support restricted to `· ⋖ ·` and its converse, and H is diagonal with entries `rank x`. The commutation relation `[E, F] = H` translates into explicit polynomial equations on the coefficients. A symmetric chain decomposition is a partition of `α` into saturated chains each beginning and ending at opposite ranks -k and k. For any small fixed poset, existence of an SCD is decidable by `decide` via finite search or integer linear programming, while existence of a strong action is a polynomial system over ℂ decidable via Gröbner bases.

### OP-402 · Gao-Zhuang Conjecture on the Gao Constant of Finite Groups

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.26122, Conjecture 1.3 — *The Erd\H{o}s--Ginzburg--Ziv theorem for finite groups*

Let $G$ be a finite group. Is it true that $\mathsf{E}(G) = |G| + \mathsf{d}(G)$, where $\mathsf{E}(G)$ is the Gao constant of $G$ and $\mathsf{d}(G)$ is the small Davenport constant of $G$?

> In 2005, Zhuang and Gao [ 57 ] established it for dihedral groups of order $2p$ where $p\geq 4001$ is a prime, and proposed the following conjecture [ 57 , Conjecture 2] .

*Why:* This conjecture (Conjecture 1.3 in the paper) posits that the Gao constant equals |G| + d(G) for every finite group. The paper verifies several bounds and corollaries consistent with it, but the general equality remains open.

*In Lean:* Defined over a finite group `G` (`[Group G] [Fintype G]`). A sequence over `G` is a multiset `Multiset G`. A sequence is product-one if some permutation of its elements has product 1 in `G`. The small Davenport constant `d(G)` is the maximal length of a product-one free sequence. The Gao constant `E(G)` is the minimal length such that every sequence has an ordered product-one subsequence of length `|G|`. For any fixed finite group, this is decidable by exhaustive search over multisets of length at most `2 * Fintype.card G`.

### OP-448 · Precise Asymptotic Growth Rate of Coordinate Bounds for Higher-Dimensional Distinct Subset Sums

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.26970, Sec. 5, first paragraph — *Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions*

Fix a dimension $k \ge 1$. For a sequence of $n$ nonnegative integer vectors $\Sigma = (a_1, \ldots, a_n)$ with $a_i \in \mathbb{Z}_{\ge 0}^k$, say that $\Sigma$ is admissible if all $2^n$ subset sums $\sum_{i \in S} a_i$ for $S \subseteq \{1, \ldots, n\}$ are pairwise distinct. Let $M(\Sigma) = \max_{1 \le i \le n, 1 \le j \le k} (a_i)_j$, and define $m_k(n) = \min \{M(\Sigma) : \Sigma \text{ is an admissible sequence of length } n \text{ in } \mathbb{Z}_{\ge 0}^k\}$. Determine the precise asymptotic order of $m_k(n)$ as $n \to \infty$: in particular, is $m_k(n) = \Theta(2^{n/k})$, or is $m_k(n) = o(2^{n/k})$, or is $m_k(n) = \Theta(2^{n/k}/\sqrt{n})$?

> For fixed $k$ , combining Theorem 1.2 with the construction following Definition 1.1 gives, as $n\to\infty$ ,   $\bigl(C_{k}-o(1)\bigr)\frac{2^{n/k}}{\sqrt{n}}\leq m_{k}(n)\leq 2^{\lceil n/k\rceil-1}.$    These bounds do not determine the precise asymptotics of $m_{k}(n)$ .

*Why:* The paper establishes the lower bound (C_k - o(1)) 2^(n/k)/sqrt(n) and notes the simple upper bound 2^(ceil(n/k) - 1). The true asymptotic growth rate of m_k(n) remains open across all dimensions k ≥ 1.

*In Lean:* Define an admissible sequence of length n in (Fin k → ℕ) as an injective map from (Fin n → Bool) to (Fin k → ℕ) via subset sums: s ↦ ∑ i, (if s i then a i else 0). For each admissible sequence, compute M(a) = Finset.univ.sup (fun (i, j) => a i j). The sequence m_k(n) is the infimum of M(a) over admissible sequences. In Lean, the question asks whether there exists a constant c > 0 such that m_k(n) ≥ c * 2^(n / k) for all n, or whether the limit superior / limit inferior ratio is 0. Small instances for (k, n) = (2, 3), (2, 4), (2, 5) can be formulated as finite SAT / integer programming problems decidable by `decide`.

### OP-471 · Commonality of Apices of Connected Sidorenko Graphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.29469, Conjecture 1.1 — *An entropy proof of the commonality of apices of trees*

Let $H$ be a finite connected bipartite simple graph that satisfies the Sidorenko property, meaning that for every graphon $W \colon [0,1]^2 \to [0,1]$, the homomorphism density satisfies $t(H, W) \ge t(K_2, W)^{e(H)}$. For any positive integer $k$, let $H^{+k}$ be the $k$-apex of $H$, obtained by adding $k$ pairwise non-adjacent vertices each adjacent to every vertex of $H$. Is $H^{+k}$ necessarily common, that is, does $t(H^{+k}, W) + t(H^{+k}, 1-W) \ge 2^{1-e(H^{+k})}$ hold for every graphon $W$?

> If $H$ is a connected bipartite graph with the Sidorenko property, then $H^{+k}$ is common for every positive integer $k$ .

*Why:* Grzesik, Lee, Lidický, and Volec conjectured this in 2022 after proving it for graphs on at most 5 vertices. The paper settles it for all trees and forests with average degree at least 1, but the general conjecture for arbitrary connected Sidorenko graphs remains wide open.

*In Lean:* Requires formalizing graphons (symmetric measurable functions W : [0,1]^2 -> [0,1]), homomorphism density t(H, W), the Sidorenko property (t(H,W) >= t(K_2,W)^(e(H))), the k-apex construction on SimpleGraph, and commonality (t(H^{+k},W) + t(H^{+k},1-W) >= 2^(1-e(H^{+k}))). Small finite instances or specific graphons can be tested numerically, but the full conjecture is a general inequality over all graphons and is not decidable by computation.

### OP-499 · Tight Sample Complexity of Testing k-Colorability in the Dense Graph Model

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.31489, Sec. 1, paragraph 3 — *Near-Optimal Bounds for Testing k-Colorability*

Let k ≥ 2 be an integer and ε > 0. In the dense graph model, a graph G on n vertices is ε-far from being k-colorable if at least ε n^2 edges must be removed from G to make it k-colorable. The sample complexity S_k(ε) is the smallest positive integer q such that for every ε-far graph G, a uniformly random q-vertex induced subgraph of G is non-k-colorable with probability at least 2/3. Is S_k(ε) = Θ(log k / ε), or does it grow as Θ(k / ε) or Θ(k log k / ε) as k → ∞ and ε → 0?

> Kushnir and Shapira [ 19 ] refined this analysis, removing a factor of $\log(1/\varepsilon)$ and thereby attaining $O(\frac{k}{\varepsilon}\log\frac{1}{\varepsilon})$ , which was the previous state of the art, and complemented it with the lower bound $S_{k}(\varepsilon)=\Omega(\log k/\varepsilon)$ , conjecturing that $\Theta(\log k/\varepsilon)$ is the truth.

*Why:* The paper proves an upper bound of O(k log k / ε), leaving a gap with the conjectured Θ(log k / ε) bound.

*In Lean:* Can be formalized in Lean 4 using Mathlib's `SimpleGraph` on finite vertex types `V`. For a graph `G : SimpleGraph V` with `[Fintype V]`, say `n = Fintype.card V`, the property of being `ε`-far from `k`-colorable is that every coloring `c : V → Fin k` has at least `ε * n^2` monochromatic edges. The sample complexity `S_k(ε)` is the minimum `q : ℕ` such that for every `ε`-far graph `G`, the probability (under the uniform distribution on subsets of `V` of size `q`, or i.i.d. draws) that the induced subgraph has chromatic number exceeding `k` is at least 2/3. The open question is the asymptotic behavior of `S_k(ε)` in terms of both `k` and `ε`.

### OP-504 · Proper Growth Rates for Finitely Based Permutation Classes

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.30369, Question 2.4 — *Permutation classes need not have proper growth rates*

Let $\mathcal{C}$ be a proper permutation class (a downward-closed set of finite permutations under pattern containment that does not contain all permutations) with a finite basis $B$ (the set of minimal permutations not in $\mathcal{C}$). Does $\mathcal{C}$ necessarily have a proper growth rate, that is, does the limit $\lim_{n \to \infty} |\mathcal{C}_n|^{1/n}$ exist?

> Does every proper finitely based permutation class have a proper growth rate?

*In Lean:* In Lean 4, formalize finite permutations as `Equiv.Perm (Fin n)` or lists representing one-line notations. Define pattern containment as an induced sub-permutation order. A permutation class is a set of permutations closed downward under this order. Its basis consists of minimal permutations outside the class. The problem asks whether for every class with a finite basis, the limit of `(card (C n)) ^ (1 / n)` as `n -> infinity` exists in `ℝ`.

### OP-535 · Combinatorial bijection between pattern-avoiding words for patterns with equal self-border lengths

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.31967, Sec. 1, lines 91-92 — *Swapping Compatible Words*

Let Σ be a finite alphabet and let p, q ∈ Σ^k be two words of the same length having the same self-border lengths, meaning {m < k : the prefix of p of length m equals its suffix of length m} = {m < k : the prefix of q of length m equals its suffix of length m}. For each integer n ≥ k, let A_n(p) be the set of words in Σ^n avoiding p as a contiguous subword, and B_n(q) the set of words in Σ^n avoiding q as a contiguous subword. Does there exist an explicit, natural combinatorial bijection between A_n(p) and B_n(q) for all such pairs (p, q) and all n?

> In 2024 Carrigan et. al. [ 1 ] asked if there is a “natural” bijection between $A$ and $B$ .

*Why:* Guibas and Odlyzko (1981) proved that words of length n avoiding p and words of length n avoiding q are equinumerous iff p and q have identical self-border lengths. The question asks for an explicit combinatorial bijection without the extra restrictions of identical border sets or cross-border compatibility.

*In Lean:* Stated over `List α` with `α : Type` having `DecidableEq α`. A word `w` avoids `p` if `¬ List.isInfix p w`. The condition that `p` and `q` have equal self-border lengths is purely computable: `filter (fun k => take k p = drop (p.length - k) p) (range p.length) = filter (fun k => take k q = drop (q.length - k) q) (range q.length)`. A candidate bijection `f : List α → List α` can be verified computationally for small alphabets and lengths via `decide`.

### OP-129 · Extremal nontrivial intersecting families in (j, p)-norm at n = 2k

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.12433, Theorem 5; the paper does not ask it — *The Hilton-Milner theorem in the $\ell_2$-norm*

Let $k \\ge 4$ and $1 \\le j \\le k-1$ be integers, and let $p > 1$ be a real number. For $n = 2k$, what is the maximum value of $\\sum_{J \\in \\binom{[2k]}{j}} d_{\\mathcal{F}}(J)^p$ among all nontrivial intersecting families $\\mathcal{F} \\subset \\binom{[2k]}{k}$, and is the unique maximizer isomorphic to $\\binom{[2k-1]}{k}$?

*Why:* Theorem 5 determines that when n = 2k, the codegree squared sum (ℓ₂-norm) of any nontrivial intersecting family is maximized uniquely by the complement of a star, binom([2k-1], k). For the general (j, p)-norm, the paper's techniques establish asymptotic bounds for large n, leaving the boundary case n = 2k completely open.

*In Lean:* Over `Fin (2 * k)`, quantify over all intersecting families of `k`-subsets with empty total intersection, computing the sum of `p`-th powers of codegrees of `j`-subsets using `Finset` and `Real.rpow`. Computable brute-force search over maximal intersecting families can determine the exact maximizer for small `k` and integer `p`.

### OP-150 · Elimination of Epsilon Loss in Forbidden Trace Turán Bounds

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.08151, Sec. 3, Theorem 1; the paper does not ask it — *Polynomial-in-$r$ bounds for forbidden traces of uniform hypergraphs*

Let $H$ be a fixed hypergraph on $h \ge 1$ vertices, and let $\alpha \ge 0$. Suppose that for every fixed integer $j \ge 1$, there exists a constant $D_j > 0$ such that every trace-$H$-free $j$-uniform hypergraph on $s$ vertices has at most $D_j s^\alpha$ edges. Does there exist a constant $C_{H,\alpha} > 0$ such that for all integers $m \ge r \ge 2$, every trace-$H$-free $r$-uniform hypergraph on $m$ vertices has at most $C_{H,\alpha} r^{h-1-\alpha} m^\alpha$ edges (that is, with no $r^\varepsilon$ overhead)?

*Why:* Theorem 1 establishes that if $\operatorname{ex}_j(s, \operatorname{Tr}(H)) \le D_j s^\alpha$ for all fixed $j$, then $\operatorname{ex}_r(m, \operatorname{Tr}(H)) \le C_{H,\alpha,\varepsilon} r^{h-1-\alpha+\varepsilon} m^\alpha$ for every $\varepsilon > 0$. The factor $r^\varepsilon$ is introduced by setting the restriction size $s = \lfloor m / r^{1+\delta} \rfloor$ with $\delta > 0$ so that the probability of large trace sizes decays as $r^{-\delta L}$. It remains open whether this loss can be removed to give $\operatorname{ex}_r(m, \operatorname{Tr}(H)) \le C_{H,\alpha} r^{h-1-\alpha} m^\alpha$, or at least with polylogarithmic dependence $r^{h-1-\alpha} (\log r)^c$.

*In Lean:* Can be stated in Lean using `Finset (Finset α)`, `Finset.vcDim`, and an upper bound predicate $\forall m \ge r \ge 2, \operatorname{ex}_r(m, \operatorname{Tr}(H)) \le C \cdot r^{h-1-\alpha} \cdot m^\alpha$. Small cases $r=2,3$ and small $m$ are decidable by finite exhaustive search over families of subsets.

### OP-518 · Isometry of the positive fibre for rank-3 chirotopes

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.03808, Sec. 9, open problem 2 — *Computing distances in braid-move graphs, higher Bruhat orders, and oriented-matroid mutation graphs is NP-hard*

For all positive integers m and all signotopes s, v in the higher Bruhat order B(m, 2), is the mutation distance between their positive-fibre embeddings equal to their distance in B(m, 2), that is, does d_tilde(F_3(s), F_3(v)) = d_B(s, v)? Equivalently, can a shortest walk of chirotopes between two rank-3 chirotopes that are positive at infinity ever leave the positive fibre?

> Is $\tilde{d}(F_{3}s,F_{3}v)=d_{B}(s,v)$ for all $s,v\in B(m,2)$ ? In other words, can a walk of chirotopes between two chirotopes positive at $\infty$ be shortened by leaving the chirotopes positive at $\infty$ ?

*Why:* The author proves this equality for the specific gadget instances constructed in the paper (Theorem 7.2), but the question remains open for arbitrary pairs of signotopes.

*In Lean:* Let B(m, 2) denote the flip graph of signotopes of rank 3 on m elements with flip distance d_B. Let F_3 be the map sending a signotope s to a uniform rank-3 chirotope on m+1 elements by adjoining an element at infinity and setting all bases containing infinity to +. Let d_tilde be the shortest walk of rank-3 chirotopes between two chirotopes differing by one basis at each step. In Lean, this is a statement about distances in the graph of chirotopes: for all s, v in B(m, 2), d_tilde(F_3(s), F_3(v)) = d_B(s, v). Small cases are finite and decidable by computing all-pairs shortest paths.

### OP-82 · Explicit polynomial-size robust subspace designs for all dimensions

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.06302, Sec. 1.6 — *Robust subspace designs and the power of a unique small quantum witness*

For positive integers $k \le n$, an operator-norm bounded family of linear maps $Q_1, \ldots, Q_m: \mathbb{C}^n \to \mathbb{C}^k$ (with $\|Q_i\|_{\mathrm{op}} \le 1$) is a $(k, \eta, \Delta)$-weak robust subspace design if for every $k$-dimensional subspace $W \subseteq \mathbb{C}^n$, at most $\Delta$ indices $i \in [m]$ satisfy $\sigma_{\min}(Q_i|_W) \le \eta$, where $\sigma_{\min}(Q_i|_W) = \inf_{w \in W, \|w\|=1} \|Q_i w\|$. Does there exist an explicit (deterministic polynomial-time or logspace-uniform) construction that, given $n$ and $1 \le k \le n$, outputs a $(k, \eta, \Delta)$-weak robust subspace design $\mathcal{Q}_{n,k} = \{Q_1, \ldots, Q_m\}$ with entries in $\mathbb{Q}(i)$ such that the size $m \le n^{c}$ and the robustness $\eta \ge n^{-c}$ for some universal constant $c > 0$, with $\Delta \le m - 1$?

> First and foremost is the question of an explicit (e.g. logspace-uniform) robust subspace design of polynomial size and inverse polynomial robustness.

*Why:* The paper shows that a random family of $O(k(n-k)\log(nk))$ Gaussian matrices achieves inverse-polynomial robustness $\eta = \Theta(1/\sqrt{nk})$ with high probability. However, its explicit deterministic construction based on sketching and coordinate projections has size $O(n^4 k^{O(k)})$, which is polynomial only when $k = O(\log n / \log \log n)$. Derandomizing this to an explicit polynomial-size construction for all $1 \le k \le n$ would derandomize quantum witness isolation from randomized logspace to deterministic logspace.

*In Lean:* In Lean 4 with Mathlib: vector spaces can be formalized as `EuclideanSpace ℂ (Fin n)`, subspaces as `Submodule ℂ (EuclideanSpace ℂ (Fin n))` with `Module.finrank ℂ W = k`. Linear maps are `ContinuousLinearMap ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin k))`. The operator norm is `ContinuousLinearMap.opNorm`. The minimal singular value of the restriction to $W$ is defined by `sInf { ‖Q w‖ | (w : W) (hw : ‖w‖ = 1) }`. The robust design condition is formalized using `Finset.filter` and `Finset.card` on the index set `Fin m`. The question asks for an explicit function producing matrix entries in `ℚ[I]` whose size $m(n, k)$ and inverse robustness $1/\eta(n, k)$ are bounded by polynomials in $n$.

### OP-112 · Asymptotic Edge Density of 3-Uniform Hypergraphs with Bipartite Links Exceeding 0.251

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.11642, Theorem 1.2; the paper does not ask it — *A counterexample to the Erdős--Sós bipartite-link conjecture*

Let π be the supremum of all α ≥ 0 such that for every ε > 0 and all sufficiently large integers n, there exists a 3-uniform hypergraph H on n vertices whose vertex link graphs are all bipartite and whose number of hyperedges satisfies |H| ≥ (α - ε) * (n choose 3). Is π ≥ 0.251?

*Why:* The paper disproves the bipartite-link conjecture by constructing a 3-uniform hypergraph family with asymptotic edge density at least 1/4 + 25/70150556 ≈ 0.250000356, strictly surpassing 1/4. On the other hand, the best known upper bound established via flag algebras (doi:10.1017/S0963548312000508) is 0.258295. The true asymptotic maximum edge density is completely open, and closing the gap to 0.251 remains open.

*In Lean:* In Lean 4, a 3-uniform hypergraph on a finite vertex type V can be formalized using `Finset (Finset V)` with cardinality 3. For each vertex v, its link graph is a `SimpleGraph {x // x ≠ v}` with an edge between x and y whenever `{v, x, y}` is a hyperedge. Bipartiteness of link graphs is expressed via `SimpleGraph.Colorable 2`. The supremum asymptotic edge density is expressed by taking the limsup over n of the maximum density `|H| / (n choose 3)` among bipartite-link 3-graphs.

### OP-128 · Exact Hilton-Milner bound in (j, p)-norm for k ≥ 4 and n > 2k

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.12433, Theorem 6; the paper does not ask it — *The Hilton-Milner theorem in the $\ell_2$-norm*

Let $k \\ge 4$ and $1 \\le j \\le k-1$ be integers, and let $p > 1$ be a real number. For every integer $n > 2k$ and every nontrivial intersecting family $\\mathcal{F} \\subset \\binom{[n]}{k}$, does the inequality $\\sum_{J \\in \\binom{[n]}{j}} d_{\\mathcal{F}}(J)^p \\le \\sum_{J \\in \\binom{[n]}{j}} d_{\\mathcal{H}(n,k)}(J)^p$ hold, with equality if and only if $\\mathcal{F} \\cong \\mathcal{H}(n,k)$? Here $\\mathcal{H}(n,k) = \\{F \\in \\binom{[n]}{k} : 1 \\in F, \\, F \\cap [2, k+1] \\neq \\emptyset\\} \\cup \\{[2, k+1]\\}$.

*Why:* The paper proves an exact Hilton-Milner bound in the ℓ₂-norm for all n > 2k (Theorem 5), and an asymptotic Hilton-Milner bound in the (j, p)-norm for n ≥ n₀(k, p, j) (Theorem 6), as well as an exact bound for k=3 for all n ≥ 7 (Proposition 7). However, for k ≥ 4 and general (j, p), it leaves open whether the exact upper bound cojp(F) ≤ cojp(H(n,k)) holds for all n > 2k.

*In Lean:* Can be stated in Lean 4 using Mathlib's `Finset` library. Let `α = Fin n`, define a hypergraph `F : Finset (Finset α)` of uniform size `k`, with `F.card` predicates for intersecting (`∀ s t ∈ F, (s ∩ t).Nonempty`) and nontrivial (`(⋂ s ∈ F, s) = ∅`). The codegree `d(J)` is `(F.filter (fun s => J ⊆ s)).card`. The `(j, p)`-norm is `∑ J in powersetLen j (Finset.univ), (d J : ℝ) ^ p`. Equality case `H(n,k)` is explicitly constructible. Small cases (e.g. k=4, j=2, p=3, n=9) can be verified by exhaustive computation on maximal intersecting families.

### OP-138 · Bounded-depth minimal unique substring certificates for optimal string attractors in uniformly morphic words

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.10950, Sec. 9.3 — *Smallest String Attractors and Minimal Coverage Certificates of Thue--Morse Words*

Let $\phi \colon \Sigma^* \to \Sigma^*$ be a non-erasing uniform morphism over a finite alphabet $\Sigma$ generating an infinite fixed point $w = \phi(w)$, with finite prefixes $w_n = \phi^n(a)$ for $a \in \Sigma$. Let $\gamma(w_n)$ denote the minimum size of a string attractor of $w_n$. For $d \ge 1$, let $\mathcal{C}_n^{[d]} = \bigcup_{j=0}^{d-1} \operatorname{MUS}(w_{n-j})$ denote the candidate certificate of minimal unique substrings of the $d$ most recent generations, where each factor is evaluated by its coverage in the ambient word $w_n$. Does there exist a constant $d \in \mathbb{N}$, depending only on $\phi$, such that for all sufficiently large $n$, every subset $\Gamma \subseteq [1, |w_n|]$ with $|\Gamma| = \gamma(w_n)$ is a string attractor of $w_n$ if and only if $\Gamma \cap \operatorname{Cov}_{w_n}(x) \neq \varnothing$ for every factor $x \in \mathcal{C}_n^{[d]}$?

> This motivates studying, for other morphic families, the minimum number of consecutive source generations needed to certify smallest attractors and whether such a depth can be controlled by recognizability or occurrence-preservation properties of the underlying morphism.

*Why:* The paper establishes that for the Thue-Morse words $t_n$, three consecutive source generations of minimal unique substrings ($\operatorname{MUS}(t_n) \cup \operatorname{MUS}(t_{n-1}) \cup \operatorname{MUS}(t_{n-2})$) are necessary and sufficient to certify all minimum-cardinality string attractors for all $n \ge 6$. The authors note that the proof template relies on recognizability and occurrence-transport, raising the question whether a uniform bound on the generation depth $d$ exists for other standard morphic word families.

*In Lean:* In Lean, finite words can be represented as `List α` or `Fin n → α` with `α = Fin 2`. Define the coverage of a factor `x` in `w` as `Cov w x = {p | ∃ k, p ∈ Set.Icc k (k + length x - 1) ∧ w.extract k (k + length x) = x}`. A substring `x` is a MUS (minimal unique substring) if it occurs exactly once in `w` and any proper subfactor occurs at least twice. For a sequence of words `w n = iterate morph n [0]`, define `C n d = ⋃ j < d, {Cov (w n) x | x ∈ MUS (w (n - j))}`. The conjecture states: `∃ d : ℕ, ∀ᶠ n in atTop, ∀ Γ : Finset (Fin (length (w n))), Γ.card = γ (w n) → (IsAttractor (w n) Γ ↔ ∀ c ∈ C n d, (Γ ∩ c).Nonempty)`. For fixed `d` and small `n`, this is decidable by exhaustive search on finite subsets.

### OP-139 · Eventual constancy of the count of minimum string attractors for uniform binary morphisms

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.10950, Sec. 9.1; the paper does not ask it — *Smallest String Attractors and Minimal Coverage Certificates of Thue--Morse Words*

Let $\phi \colon \{0,1\}^* \to \{0,1\}^*$ be a non-trivial uniform morphism, and let $w_n = \phi^n(0)$ for $n \ge 1$. Suppose that the minimum string attractor size $\gamma(w_n)$ is eventually constant, i.e., there exist $\gamma_0 \in \mathbb{N}$ and $n_0 \in \mathbb{N}$ such that $\gamma(w_n) = \gamma_0$ for all $n \ge n_0$. Does the number of smallest string attractors $|\mathcal{A}(w_n)| = |\{\Gamma \subseteq [1, |w_n|] : |\Gamma| = \gamma_0 \text{ and } \Gamma \text{ is an attractor of } w_n\}|$ eventually stabilize to a constant value for all sufficiently large $n$?

*Why:* For Thue-Morse words, the minimum attractor size is known to be 4 for all $n \ge 4$, and this paper shows that the number of smallest attractors $|\mathcal{A}(t_n)|$ is 87 for $n=4$, 40 for $n=5$, and exactly 32 for every $n \ge 6$. The geometric explanation in Section 9.1 is that recursive boundary pairs become separated and scale uniformly without creating new combinatorial choices. A similar stabilization occurs for Fibonacci words and period-doubling words. It is open whether this eventual stabilization of the count of optimal attractors is a universal property of words generated by uniform morphisms with constant attractor size.

*In Lean:* Define `gamma (w : List α) : ℕ := sInf {Γ.card | IsAttractor w Γ}`. Define `smallestAttractors (w : List α) := {Γ : Finset (Fin w.length) | IsAttractor w Γ ∧ Γ.card = gamma w}`. The statement asks whether for any sequence of words $w_n = \phi^n(a)$ from a uniform binary morphism with eventually constant `gamma (w_n)`, the cardinality `(smallestAttractors (w_n)).card` is eventually constant as $n \to \infty$. This is a pure combinatorial statement about finite words. Small instances $n \le 6$ are computationally decidable by evaluating all subsets of size $\gamma$.

### OP-147 · Tight Hole Number Exponent in Random Cayley Sum Graphs

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.08629, Theorem 1.5; the paper does not ask it — *Random Cayley sum hypergraphs and $k$-fold sumsets*

Let $\Gamma$ be a finite abelian group of order $n$, let $k \ge 2$ be an integer, and let $p \in (0, 1/2]$. For a $p$-random subset $S \subseteq \Gamma$, let $\alpha_k(\mathrm{Cay}_k^+(\Gamma; S))$ be the $k$-partite hole number of the Cayley sum $k$-hypergraph, defined as the maximum integer $m$ such that there exist subsets $U_1, \dots, U_k \subseteq \Gamma$ each of size $m$ with $(U_1 + \dots + U_k) \cap S = \emptyset$. In particular for $k = 2$, is the bound $\alpha_2(\mathrm{Cay}_2^+(\Gamma; S)) \le \widetilde{O}(p^{-3/2})$ tight, or does there exist an upper bound $\alpha_2(\mathrm{Cay}_2^+(\Gamma; S)) \le \widetilde{O}(p^{-c})$ with high probability for some exponent $c < 3/2$ (such as $c = 1$)?

*Why:* The paper proves in Theorem 1.5 that the k-partite hole number of a random Cayley sum k-hypergraph satisfies $\alpha_k(\mathrm{Cay}_k^+(\Gamma; p)) \le \widetilde{O}(p^{-(2k-1)/(2k-2)})$ with high probability, recovering the bound $\widetilde{O}(p^{-3/2})$ for $k = 2$ from arXiv:2509.02561. However, no matching lower bounds are established for either the independence number or the hole number. Improving the exponent from $(2k-1)/(2k-2)$ toward $1$ is the principal barrier to closing the polynomial gap in the deficit exponent.

*In Lean:* The random Cayley sum k-hypergraph Cay_k^+(G; p) is generated by choosing each vertex s in G independently with probability p into a set S, and taking edges to be k-multisets summing to an element of S. The k-partite hole number is defined as the supremum of m such that there exist subsets U_1, ..., U_k of size m with no edge having one vertex in each U_i. The statement can be formalized as an asymptotic bound on the expected value or a high-probability statement over product Bernoulli measure on the powerset of G.

### OP-149 · Order of Growth of the Turán Coefficient in Uniformity for Trace 4-Cycles

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.08151, Sec. 4 — *Polynomial-in-$r$ bounds for forbidden traces of uniform hypergraphs*

For each integer $r \ge 3$, let $\operatorname{ex}_r(m, \operatorname{Tr}(C_4))$ denote the maximum number of edges in an $r$-uniform hypergraph on $m$ vertices containing no 4-cycle trace, and let $a_r := \limsup_{m \to \infty} \frac{\operatorname{ex}_r(m, \operatorname{Tr}(C_4))}{m^{3/2}}$. What is the asymptotic order of growth of $a_r$ as $r \to \infty$? In particular, does there exist a constant $\beta \in [1/2, 3/2]$ such that $\lim_{r \to \infty} \frac{\log a_r}{\log r} = \beta$, and does $a_r = \Theta(r^{1/2})$?

> then for every $\varepsilon>0$ and all $r\geq 3$ ,   $\frac{(r-1)(r-2)}{12r^{3/2}}\leq a_{r}\leq C_{\varepsilon}r^{3/2+\varepsilon}.$    Determining the order of growth of $a_{r}$ remains open.

*Why:* The paper proves an upper bound of $O_\varepsilon(r^{3/2+\varepsilon} m^{3/2})$ for trace-$C_4$-free $r$-graphs, and constructs a family showing a lower bound of $\Omega(r^{1/2} m^{3/2})$. This leaves a polynomial gap in the uniformity $r$ for the asymptotic coefficient $a_r$.

*In Lean:* In Mathlib, a hypergraph on $m$ vertices is represented as `Finset (Finset (Fin m))` where each edge has cardinality $r$. A trace of hypergraph $\mathcal{H}$ on vertex subset $Y \subseteq \text{Fin } m$ is the set family $\{H \cap Y : H \in \mathcal{H}\}$. A trace contains $C_4$ if there exist 4 distinct vertices in $Y$ and 4 distinct edges whose traces on $Y$ form a 4-cycle graph. The extremal number $\operatorname{ex}_r(m, \operatorname{Tr}(C_4))$ is the maximum cardinality of a trace-$C_4$-free $r$-uniform hypergraph on $m$ vertices, which is decidable by exhaustive search for small $m$ and $r$. The problem asks for the asymptotic exponent $\beta := \lim_{r \to \infty} \log a_r / \log r$ where $a_r = \limsup_{m \to \infty} \operatorname{ex}_r(m, \operatorname{Tr}(C_4)) / m^{3/2}$, specifically whether $\beta = 1/2$.

### OP-155 · Anti-Ramsey Numbers of Spanning Forests of 4-Vertex Paths

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.11441, Theorem 3.3; the paper does not ask it — *Spanning Even Linear Forests with Isolated Edges Share the Anti-Ramsey Numbers of Perfect Matchings*

Let $k \ge 2$ be an integer, and let $n = 4k$. Let $F = k P_4$ be the spanning linear forest on $n$ vertices consisting of $k$ vertex-disjoint paths on 4 vertices (and hence having no isolated edges $P_2$). What is the exact value of the anti-Ramsey number $\mathrm{AR}(4k, k P_4)$? In particular, is $\mathrm{AR}(4k, k P_4) = \binom{4k-2}{2} + 1$, or is it strictly larger? For the base case $k = 2$ on $n = 8$ vertices, what is $\mathrm{AR}(8, 2 P_4)$? (The general coloring with a monochromatic 2-star shows $\mathrm{AR}(8, 2P_4) \ge \binom{6}{2} + 1 = 16 > 14 = \mathrm{AR}(8, 4 P_2)$.)

*Why:* Theorem 3.3 establishes that every spanning even linear forest on $n \ge 6$ vertices with at least one component isomorphic to $P_2$ satisfies $\mathrm{AR}(n, F) = \mathrm{AR}(n, (n/2)P_2)$. The proof relies fundamentally on embedding $F$ as a subgraph of $P_{n-2} \cup P_2$. However, when all path components have length at least 3 (i.e. at least 4 vertices), such as $k P_4$ with $k \ge 2$, $F$ has no $P_2$ component and cannot be embedded in $P_{n-2} \cup P_2$. Moreover, assigning a single color to all edges incident to a fixed pair of vertices $\{x, y\}$ and distinct colors to all other $\binom{n-2}{2}$ edges of $K_n$ yields a coloring with $\binom{n-2}{2} + 1$ colors that contains no rainbow copy of any spanning forest without isolated edges (since every copy must use at least two edges incident to $\{x, y\}$). This demonstrates that $\mathrm{AR}(n, F) \ge \binom{n-2}{2} + 1 > \mathrm{AR}(n, (n/2)P_2)$ whenever $F$ has no isolated edges, so the equality from Theorem 3.3 fails and the exact value of $\mathrm{AR}(4k, k P_4)$ remains undetermined.

*In Lean:* In Lean 4 using Mathlib's `SimpleGraph` library, define edge-colorings on complete graphs as functions $c : \mathrm{Sym2}\, V \to C$, rainbow subgraphs, and the anti-Ramsey number $\mathrm{AR}(n, F)$ as the maximum number of colors among colorings avoiding any rainbow subgraph isomorphic to $F$. The graph $k P_4$ is defined as the disjoint union of $k$ copies of the path graph on 4 vertices. For $k=2$ ($n=8$), the question asks for $\mathrm{AR}(8, 2P_4)$, which is finite and decidable by exhaustive computation over colorings of $K_8$.

### OP-178 · Zero-Sum Multiplicity Invariant for Direct Sums C_p + C_np When p Does Not Divide n

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.13103, Sec. 5, Conjecture — *Additive bases and the zero-sum invariant $\mathsf{N}(G)$ for groups $C_p\oplus C_{np}$*

Let $p \geq 3$ be a prime, and let $n \geq 2$ be an integer such that the smallest prime divisor of $np$ is $p$ and $p \nmid n$. Let $G = (\mathbb{Z}/p\mathbb{Z}) \oplus (\mathbb{Z}/np\mathbb{Z})$. A sequence over $G$ is a finite multiset $S$ of elements of $G$. The sequence $S$ is weak-regular if $\mathsf{v}_g(S) \leq \operatorname{ord}(g)$ for every $g \in G$, where $\mathsf{v}_g(S)$ is the multiplicity of $g$ in $S$. Let $\mathsf{N}(G)$ be the least integer $l$ such that every weak-regular sequence $S$ over $G$ with $|S| \geq l$ contains a nonempty zero-sum subsequence $T$ ($\sum_{t \in T} t = 0$) satisfying $\mathsf{v}_g(T) = \mathsf{v}_g(S)$ for some $g$ appearing in $S$. Is $\mathsf{N}(G) = 2np - 1$?

> We conjecture that $\mathsf{N}(C_{p}\oplus C_{np})=2np-1$ whenever  $n\geq 2$ and $p\geq 3$ is the smallest prime dividing $np$ .

*Why:* Theorem 1.4 establishes N(C_p ⊕ C_{np}) = 2np - 1 when p divides n, and gives upper bounds 5np - 4 (p ≥ 5) and 4np - 3 (p = 3) when p does not divide n. The paper conjectures the exact value 2np - 1 for all n ≥ 2.

*In Lean:* In Lean 4, represent G as `ZMod p × ZMod (n * p)` with `p` prime. A sequence is a `Multiset G`. It is weak-regular if `∀ g : G, S.count g ≤ orderOf g`. A subsequence `T ≤ S` is nonempty zero-sum if `T ≠ 0 ∧ T.sum = 0`. The condition that T contains all copies of some element of S is `∃ g ∈ S, S.count g = T.count g`. The invariant N(G) is the least integer `l` such that every weak-regular sequence S with `S.card ≥ l` contains such a subsequence T. Small instances (e.g. p = 3, n = 5) are finite combinatorial questions decidable by exhaustive search, though computationally challenging due to multiset space size.

### OP-201 · Hilton-Milner Bound for Uniform Hypergraphs with Bounded Matching Number and Cover Number Greater Than s

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16203, Section 9.2.1, before Theorem 9.2 — *A Proof of the Erd\H{o}s Matching Conjecture for Large Matchings via Sharp Tail Probability for Sums of i.i.d. Nonnegative Random Variables*

Let k >= 3, s >= 1, and n >= k*(s+1) be integers. Let HM_k(n,s) = Nat.choose n k - Nat.choose (n-s) k - Nat.choose (n-s-k) (k-1) + 1 and C_k(s) = Nat.choose (k*(s+1)-1) k. Let F be a k-uniform hypergraph on n vertices with matching number nu(F) <= s and vertex cover number tau(F) > s. Is it true that |F| <= max { C_k(s), HM_k(n,s) } for every s >= 1?

> For the full range $n\geq k(s+1)$ , the problem remains open in general.

*Why:* Theorem 9.2 proves the Hilton-Milner bound max{C_k(s), HM_k(n,s)} for k >= 3 throughout n >= k*(s+1) when s is sufficiently large, but leaves open whether this holds for small matching numbers s.

*In Lean:* Can be stated in Lean using Finset (Finset (Fin n)) of sets of size k. The vertex cover condition tau(F) > s means that for every S : Finset (Fin n) with S.card <= s, there exists e in F with e disjoint from S. Small instances are decidable by exhaustive search on finite collections of subsets.

### OP-221 · All-exp property for (2,2,3)-MCA with the flip neighborhood

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16898, Sec. 1.2, paragraph after Theorem 2 — *Exponential Local Search in Bounded-Occurrence MAX-CSP*

Does (2,2,3)-MCA with the single-variable flip neighborhood have the all-exp property? That is, does there exist a constant k >= 1 and an infinite family of (2,2,3)-MCA instances (where every constraint has arity at most 2, every variable appears in at most 2 constraints, and every variable has a 3-element domain) equipped with initial assignments such that every sequence of strictly improving single-variable flips ending at a local optimum has length at least 2^{(|I|)^{1/k}}?

> The is-exp property is known for $r=3$ [ 5 ] , and hence also for $r=4$ ; whether the all-exp property holds is open in both cases.

*Why:* The paper establishes the all-exp property for r >= 5 and proves an O(n^2) bound for r = 2. It notes that while the is-exp property was known for r = 3 (Kaznatcheev, Cohen, Jeavons 2020), whether all maximal improving paths are exponential remains open.

*In Lean:* Define an instance of (2,2,3)-MCA as a collection of variables Fin n with values in Fin 3, and a family of objective terms of arity at most 2 where each variable appears in at most 2 constraints. Define the state graph whose vertices are assignments (Fin n -> Fin 3) with directed edges given by single-coordinate changes that strictly increase the total weight. The all-exp property asks whether there is an infinite family of instances and initial states such that all maximal directed paths have length at least 2^{(n)^{1/k}} for some uniform k.

### OP-226 · Subquadratic Piercing Number for Products of Planar Convex Sets

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16703, Sec. 5, Question 5.1 — *Piercing boxes and products of trees*

For an integer p ≥ 3, let F(p) be the minimal positive integer such that every finite family of convex sets in ℝ² in which every p members contain a triple having a point in common can be pierced by F(p) points. Let G(p) be the minimal positive integer such that every finite family of sets of the form A × B ⊂ ℝ² × ℝ², where A and B are convex sets in ℝ², in which every p members contain a triple having a point in common can be pierced by G(p) points. Is G(p) = o(F(p)²) as p → ∞, that is, lim_{p → ∞} G(p) / F(p)² = 0?

> An obvious bound is $F(p)\leq G(p)\leq(F(p))^{2}$ . The first step toward understanding the intersection pattern of such objects in terms of piercing numbers could be the following:  ### Question 5.1 .    Is $G(p)=o(F(p)^{2})$ as $p\to\infty$ ?

*In Lean:* Convex sets in ℝ² are defined using Mathlib's `Convex ℝ (s : Set (ℝ × ℝ))`. For p ≥ 3, the property that every p members of a finite family contain 3 with nonempty intersection is expressible on `Finset (Set (ℝ × ℝ))`. The piercing number is the minimum cardinality of a hitting set. F(p) is the supremum over all such families of their piercing number. G(p) is defined analogously for families of product sets A ×ˢ B in ℝ² × ℝ² with A, B convex in ℝ². The asymptotic statement is that for every ε > 0, there exists p₀ such that for all p ≥ p₀, G(p) ≤ ε * (F(p))^2.

### OP-243 · Quasipolynomial upper bound on off-diagonal Ramsey numbers for linear 3-graphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.14829, Sec. 5, Problem 5.2 — *New bounds for off-diagonal hypergraph Ramsey numbers*

Let $H$ be a fixed linear $3$-uniform hypergraph (that is, any two distinct hyperedges of $H$ share at most one vertex). Does there exist a constant $C = C(H) > 0$ such that for all integers $n \ge 2$, the off-diagonal Ramsey number $r(H, n)$ satisfies $r(H, n) \le \exp((\log n)^C)$? Here $r(H, n)$ is the minimum integer $N$ such that every $3$-uniform hypergraph on $N$ vertices contains either a copy of $H$ or an independent set of size $n$.

> Is it true that if $H$ is a linear $3$ -graph, then $r(H,n)$ is at most quasipolynomial?

*In Lean:* A 3-uniform hypergraph on a finite vertex set is represented as a collection of 3-element subsets. Linearity means the intersection of any two distinct hyperedges has cardinality at most 1. The off-diagonal Ramsey number r(H, n) is the least N such that every 3-graph on Fin N has a subgraph isomorphic to H or an independent set of size n. The question asks whether ∃ C > 0, ∀ n ≥ 2, r(H, n) ≤ Real.exp ((Real.log n) ^ C).

### OP-244 · Superpolynomial Ramsey growth for the Fano plane minus an edge

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.14829, Sec. 5, Problem 5.1 — *New bounds for off-diagonal hypergraph Ramsey numbers*

Let $F^-$ be the $3$-uniform hypergraph on $7$ vertices with $6$ hyperedges obtained by deleting one edge from the Fano plane (explicitly, $V(F^-) = \{1, 2, 3, 4, 5, 6, 7\}$ and $E(F^-) = \{\{1,2,3\}, \{1,4,5\}, \{1,6,7\}, \{2,4,7\}, \{3,4,6\}, \{3,5,7\}\}$). Is the off-diagonal Ramsey number $r(F^-, n)$ superpolynomial in $n$, that is, does $r(F^-, n) = n^{\omega(1)}$ as $n \to \infty$? Equivalently, does every $3$-uniform hypergraph $H$ with at most $6$ tight components that is not iterated tripartite satisfy $r(H, n) = n^{\omega(1)}$?

> If the Fano plane minus one edge is quasipolynomial, then so are all NIT 3-graphs with six tight components.

*In Lean:* The hypergraph F⁻ is a fixed concrete 3-uniform hypergraph on Fin 7 with 6 hyperedges. The Ramsey number r(F⁻, n) is computable for small n. The superpolynomial property can be formalized as ∀ c : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, (r(F⁻, n) : ℝ) > (n : ℝ) ^ c.

### OP-245 · Off-diagonal Ramsey polynomiality characterization for k-uniform hypergraphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.14829, Sec. 5, after Prop. 5.4 — *New bounds for off-diagonal hypergraph Ramsey numbers*

For an integer $k \ge 3$, a $k$-uniform hypergraph $H$ is iterated $k$-partite if it is a subgraph of an iterated blow-up of a single $k$-hyperedge. Is it true that for every $k$-uniform hypergraph $H$, the off-diagonal Ramsey number $r(H, K_n^{(k)})$ satisfies $r(H, K_n^{(k)}) \le n^C$ for some constant $C = C(H) > 0$ for all $n$ if and only if $H$ is iterated $k$-partite?

> Say a $k$ -graph is iterated $k$ -partite if it lies in the iterated blow-up of a $k$ -edge. If $H$ is iterated $k$ -partite then it is simple to show $r(H,K_{n}^{(k)})=n^{O(1)}$ , and the converse of this is open.

*In Lean:* Define k-uniform hypergraphs on finite sets and the recursive inductive type of iterated blow-ups of an edge. The Ramsey number r(H, K_n^(k)) is the least N such that every k-graph on N vertices contains H or an independent set of size n. The question asks whether polynomial growth r(H, K_n^(k)) = O(n^C) implies H embeds into an iterated blow-up of an edge.

### OP-252 · Exact Glove Number of Complete Bipartite Graphs for Large n

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.17602, Conjecture 1 — *Clean handshake sequences*

Let $K_{n,n}$ denote the complete bipartite graph with partite sets of size $n$, and let $\mathrm{gl}(G)$ denote the glove number of a graph $G$, defined as the minimum number of reversible ambidextrous gloves needed to execute a clean handshake sequence covering all edges of $G$. Does there exist an integer $N_0$ such that for all integers $n \ge N_0$, the glove number satisfies $\mathrm{gl}(K_{n,n}) = \lfloor 3n/2 \rfloor$?

> It is not true in general that $\mathrm{gl}(K_{n,n})=\lfloor 3n/2\rfloor$ as $\mathrm{gl}(K_{2,2})=2$ , although we conjecture this holds for large enough $n$ .

*In Lean:* Can be formalized in Lean using `SimpleGraph` from Mathlib. A handshake sequence is a finite sequence of handshakes specifying player pairs and glove assignments with orientations. Cleanliness is defined via an inductive contamination state tracking the subset of vertices contaminating each glove side. For any fixed small n, determining whether gl(K_{n,n}) <= k is decidable by exhaustive search over valid sequences.

### OP-255 · Complete mappings stabilizing Sylow 2-subgroups in sporadic simple groups

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.17631, Sec. 7 — *Complete mappings stabilizing Sylow $2$-subgroups in central quotients of special linear groups*

Let G be any of the 13 sporadic simple groups in {Ly, Co₂, B, Th, Fi₂₂, Fi₂₃, Fi'₂₄, Ru, O'N, Co₁, Co₃, HN, M}. Does G admit a complete mapping θ : G → G that stabilizes a Sylow 2-subgroup P of G (that is, θ(P) = P)?

> A natural direction for further research is to extend our results to the remaining finite simple groups of Lie type and to the sporadic simple groups appearing in Theorem 1.2 .

*In Lean:* In Lean 4, for a finite group G, a complete mapping is a permutation `θ : Equiv.Perm G` such that `Function.Bijective (fun x => x * θ x)`. Sylow 2-subgroups are given by Mathlib's `Sylow 2 G`. The stabilization condition is `∀ x ∈ (P : Subgroup G), θ x ∈ (P : Subgroup G)`. For small sporadic groups (such as Co₃, Ru, HN), instances are finite and can in principle be examined computationally via permutation group algorithms or SAT encodings.

### OP-257 · Existence of Decay-Ramsey Failure for Superexponentially Decaying Sequences

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.20577, Sec. 1, after Proposition 1.5 — *Decay-Ramsey Sequences*

Let $\mathcal{A}$ be the set of non-increasing sequences $\mathbf{a} = (a_i)_{i \ge 1}$ of positive real numbers such that $\sum_{i=1}^\infty a_i > 1$. For $n, k \in \mathbb{N}$, an edge-colouring $c: E(K_n) \to \mathbb{N}$ of the complete graph $K_n$ is called $\mathbf{a}$-bounded if for all $i \ge 1$, the number of edges of colour $i$ is at most $a_i \binom{n}{2}$. We write $\mathbf{a} \to K_k$ if for all sufficiently large $n$, every $\mathbf{a}$-bounded edge-colouring of $K_n$ contains a monochromatic clique $K_k$. Does there exist a sequence $\mathbf{a} \in \mathcal{A}$ satisfying $a_i \le i^{-c i}$ for some constant $c > 0$ and all sufficiently large $i$, such that $\mathbf{a} \not\to K_3$ (that is, there exist infinitely many $n \in \mathbb{N}$ admitting an $\mathbf{a}$-bounded edge-colouring of $K_n$ without monochromatic triangles)?

> It is also natural to ask: Does there exist a sequence $\mathbf{a}$ with $a_{i}=i^{-\Omega(i)}$ with $\mathbf{a}\not\to K_{3}$ ?

*In Lean:* In Lean 4, an edge-colouring of $K_n$ is a function `c : Sym2 (Fin n) \ diag → ℕ`. A sequence `a : ℕ+ → ℝ` is $\mathbf{a}$-bounded if `∀ i, (Finset.filter (fun e => c e = i) Finset.univ).card ≤ a i * (n.choose 2)`. The condition $\mathbf{a} \to K_3$ is `∀ᶠ n in Filter.atTop, ∀ c, IsBounded a c → ∃ (s : Finset (Fin n)) (col : ℕ), s.card = 3 ∧ IsMonochromatic c col s`. The bound $a_i \le i^{-c i}$ can be stated using `Real.rpow`. Small cases (testing whether a given sequence admits an $\mathbf{a}$-bounded triangle-free colouring on $K_n$) are finite constraint satisfaction problems decidable by `decide` via SAT/SMT encoders.

### OP-267 · Exact Turán numbers and extremal hypergraphs for linear stars of even degree

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.15447, Problem 4.1(a) — *Tur\'an Numbers of Linear Stars and Expanded Trees*

Let r >= 5 and let k >= 4 be an even integer. An r-uniform hypergraph L_k^r is a linear star with k petals if it consists of k edges of size r that pairwise intersect in a unique common vertex. For an r-uniform hypergraph H, let ex_r(n, H) denote the maximum number of edges in an r-uniform hypergraph on n vertices containing no copy of H. What is the exact value of the Turán number ex_r(n, L_k^r) for all sufficiently large n, and what are all extremal r-graphs up to isomorphism? In particular, while for r = 3 the extremal family is known to be isomorphic to L_1(n,3,k,1), Claim 4.1 shows that for r >= 5 and k=4, there exists an L_4^r-free r-graph with |L_1(n,r,4,1)| + \binom{n-7}{r-4} > |L_1(n,r,4,1)| edges.

> For even $k\geq 4$ , determine the exact Turán number $\mbox{ex}_{r}(n,\mathcal{L}_{k}^{r})$ , $\mbox{ex}_{r}\bigl(n,\{\mathcal{L}_{k}^{r},2\mathcal{L}_{k-1}^{r}\}\bigr)$ , $\mbox{ex}_{r}(n,T^{(r)})$ and all extremal families for sufficiently large $n$ .

*Why:* The paper proves the odd-k case for all r >= 5 (Theorem 1.2) and shows by an explicit counterexample (Claim 4.1) for k=4 that the natural candidate construction L_1(n,r,k,1) is suboptimal for even k, leaving the exact Turán numbers and extremal constructions for all even k >= 4 open.

*In Lean:* In Lean 4 using Mathlib, an r-uniform hypergraph on n vertices can be represented as a subset of Finset.powersetCard r (Fin n). The linear star L_k^r is formalized as a family of k subsets of size r with pairwise intersections equal to a fixed singleton {c}. The Turán number is max {|F| : F has no copy of L_k^r}. For small fixed r, k, n (e.g. r=5, k=4, n=8), the maximal size can in principle be computed via SAT solving or finite search (`decide`), but the open problem concerns the exact polynomial in n for sufficiently large n.

### OP-268 · Exact Turán number of expanded trees when minimum degree vertices share neighbors

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.15447, Problem 4.1(b) — *Tur\'an Numbers of Linear Stars and Expanded Trees*

Let r >= 5 be an integer. Let T be a bipartite tree with color classes A and B, where |A| <= |B|. Suppose that k = min_{x in A} d_T(x) >= 3 is odd, and let A_0 = {x in A : d_T(x) = k}. Suppose further that B_0 = {y in B : |N_T(y) \cap A_0| >= 2} is nonempty (that is, some vertex in B is adjacent to at least two vertices of minimum degree in A). The r-uniform expansion T^{(r)} is the r-graph obtained by enlarging each edge of T with r-2 new, pairwise disjoint private vertices. What is the exact value of the Turán number ex_r(n, T^{(r)}) for sufficiently large n, and what are all extremal r-graphs up to isomorphism?

> (b) For odd $k\geq 3$ and $B_{0}\neq\emptyset$ , determine the exact Turán number $\mbox{ex}_{r}(n,T^{(r)})$ and all extremal families.

*Why:* Theorem 1.4 determines the exact Turán number ex_r(n, T^{(r)}) = |L_2(n,r,k,a)| when B_0 is empty, but when B_0 is nonempty (i.e. some vertex in B has at least two neighbors in A of minimum degree k), only upper and lower bounds are established, leaving the exact Turán number open.

*In Lean:* Trees, bipartite graphs, and vertex degrees are readily formalizable using Mathlib's SimpleGraph. The r-uniform expansion T^{(r)} can be defined as an r-uniform hypergraph on V(T) \cup (E(T) \times Fin (r-2)). The Turán number ex_r(n, T^{(r)}) is the maximum cardinality of an n-vertex r-graph without an embedding of T^{(r)}. The lower-bound constructions L_1(n,r,k,a) and L_2(n,r,k,a; R_x) are explicit finite configurations whose edge counts can be evaluated algebraically in Lean.

### OP-276 · Simultaneous avoidance of bounded-frequency arrays by principal isotopes

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.20008, Conjecture 5 — *Avoiding a partial Latin square with an isotope of a given Latin square*

Let $t \ge 1$ be a fixed positive integer. Is it true that for every sufficiently large integer $n$, whenever $L$ is a Latin square of order $n$ and $A = (A_{ij})_{i,j=1}^n$ is an $n \times n$ array of subsets of $\{1, \dots, n\}$ such that $|A_{ij}| \le t$ for all $i, j$, and each symbol $s \in \{1, \dots, n\}$ appears in at most $t$ entries of each row and each column of $A$ (that is, $|\{j : s \in A_{ij}\}| \le t$ for all $i$ and $|\{i : s \in A_{ij}\}| \le t$ for all $j$), there exist permutations $\pi, \rho \in \mathcal{S}_n$ such that $L(\pi(i), \rho(j)) \notin A_{ij}$ for all $i, j \in \{1, \dots, n\}$?

> For any constant $t$  the following is true for every sufficiently large integers $n$ . Suppose that $L$ is a Latin square of order $n$ . Suppose that $A$ is an $n\times n$ array of subsets of $[n]$ , each of size at most $t$ , in which each symbol occurs at most $t$ times among the sets in each row and column. Then there is a principal isotope of $L$ that avoids $A$ .

*In Lean:* Represent A as `Fin n → Fin n → Finset (Fin n)` with conditions `∀ i j, (A i j).card ≤ t` and row/column symbol frequencies `∀ i s, (Finset.filter (fun j => s ∈ A i j) Finset.univ).card ≤ t` and similarly for columns. The condition of avoidance is `∀ i j, L (π i) (ρ j) ∉ A i j` for permutations `π, ρ : Equiv.Perm (Fin n)`. The statement asserts existence for `∀ᶠ n in Filter.atTop`.

### OP-341 · Sharp Hole Budget Bound for Second-Order Augmented Zarankiewicz Numbers

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.22875, Conjecture 13 — *Overtake and the recursive-line equality for second-order Zarankiewicz numbers*

For all integers m, n >= 2, is the second-order augmented Zarankiewicz number bounded by the second-order Zarankiewicz number and the hole deficit according to z_{2A}(m,n) <= z_2(m,n) + floor(H_limited(m,n) / 3), where H_limited(m,n) = mn + z(m,n) - 2*z_2(m,n) is the number of unoccupied cells in a limited extremal configuration on the m x n grid?

> equivalently, every configuration counted by $z_{2A}(m,n)$  satisfies     $H(G)+d(G)\geq H_{\mathrm{limited}}(m,n)-2\left\lfloor\frac{H_{\mathrm{limited}}(m,n)}{3}\right\rfloor,$    which is equivalent, under the parity constraint, to  $H(G)+d(G)\geq\lceil H_{\mathrm{limited}}(m,n)/3\rceil$ .

*Why:* The paper proves that z_{2A} <= z_2 + floor((H_limited - 1)/2) and that every unit move costs 3 holes, conjecturing this sharper bound for all m,n >= 2.

*In Lean:* Can be stated in Lean by defining bipartite graphs, simple configurations G = (E1, E2) on Fin m x Fin n, the associated biquadratic form P_G, SOS rank via positive semidefinite Gram matrices, Zarankiewicz numbers z(m,n), and second-order and augmented second-order Zarankiewicz numbers z_2(m,n) and z_{2A}(m,n) as maxima of displayed lengths R(G). The hole count H_limited(m,n) is mn + z(m,n) - 2*z_2(m,n). Small orders are decidable by finite configuration enumeration and SOS rank certification.

### OP-342 · Overtake Threshold for Second-Order Zarankiewicz Numbers

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.22875, Conjecture 14 — *Overtake and the recursive-line equality for second-order Zarankiewicz numbers*

For integers m, n with min(m,n) >= 3, does an overtake (the strict inequality z_{2A}(m,n) > z_2(m,n) between the second-order augmented Zarankiewicz number and the second-order Zarankiewicz number) occur if and only if H_limited(m,n) >= 5?

> For $\min(m,n)\geq 3$ , an overtake occurs if and only if $H_{\mathrm{limited}}(m,n)\geq 5$ .    As verified in the remaining part of this paper, in the computed range $n\leq 7$ , $(m,n)=(4,4)$ is the unique case with  $H_{\mathrm{limited}}=5$ accompanied with an overtake.

*In Lean:* Stated using definitions of z_2(m,n), z_{2A}(m,n), and H_limited(m,n) = mn + z(m,n) - 2*z_2(m,n). Finite cases for fixed m,n can be checked algorithmically by searching over simple configurations and determining SOS rank.

### OP-350 · Existence of Minimal Mixed Orthogonal Arrays of Strength Two with Six Factors for Nine Parameter Sets

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.22775, Sec. 4, Problem 1 — *On the existence of mixed orthogonal arrays of strength two with six factors*

Let a mixed orthogonal array $\text{MOA}(N; s_1 s_2 \dots s_k, t)$ be an $N \times k$ array with entries in column $i$ from $\{0, 1, \dots, s_i - 1\}$ such that in every $N \times t$ subarray, every possible $t$-tuple of symbols occurs equally often as a row (with frequency $N / \prod_{j \in J} s_j$ for each column index subset $J$ of size $t$). For a 6-tuple of factor levels $(a,b,c,d,e,f)$ with each entry $> 1$, let $M = \operatorname{lcm}\{\alpha\beta : \{\alpha,\beta\} \subset \{a,b,c,d,e,f\}\}$. Let $\mathcal{P}$ denote the set of nine 6-tuples of factor levels: $(10, 10, 10, 10, 10, 10)$ with $M = 100$; $(10, 10, 10, 10, 10, 5)$ with $M = 100$; $(10, 10, 10, 10, 10, 2)$ with $M = 100$; $(10, 10, 10, 10, 5, 5)$ with $M = 100$; $(10, 10, 10, 10, 2, 5)$ with $M = 100$; $(22, 22, 22, 22, 22, 22)$ with $M = 484$; $(22, 22, 22, 22, 22, 11)$ with $M = 484$; $(22, 22, 22, 22, 22, 2)$ with $M = 484$; and $(22, 22, 22, 22, 11, 11)$ with $M = 484$. For each $abcdef \in \mathcal{P}$, does there exist an $\text{MOA}(M; a b c d e f, 2)$?

> Nine MOAs remain undetermined, and the existence of these nine MOAs forms an interesting open problem worthy of further investigation.

*In Lean:* In Lean 4, an MOA with run size N, factor levels s : Fin 6 → ℕ, and strength 2 can be defined as an array A : Fin N → ((i : Fin 6) → Fin (s i)) such that for all distinct column indices i < j, the projection (fun r => (A r i, A r j)) has fibers of constant cardinality N / (s i * s j). Using Mathlib's `Finset`, `Fin`, and `Nat.lcm`, existence of an MOA for any fixed parameter set is a decidable proposition (verifiable by exhaustive search or SAT solvers on finite instances). The problem asks for the truth value of existence for each of the nine specified 6-tuples at N = M.

### OP-351 · Existence Spectrum of Minimal Mixed Orthogonal Arrays of Strength Two with Seven Factors

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.22775, Sec. 4, Problem 2 — *On the existence of mixed orthogonal arrays of strength two with six factors*

Let a mixed orthogonal array $\text{MOA}(N; s_1 s_2 \dots s_7, 2)$ be an $N \times 7$ array where each column $i$ has symbols from $\{0, \dots, s_i - 1\}$ such that in every pair of distinct columns $i, j$, each pair of symbols occurs equally often as a row (namely $N / (s_i s_j)$ times). For integers $a,b,c,d,e,f,g > 1$, define the minimal necessary run size $M^* = \operatorname{lcm}\{\alpha\beta : \{\alpha,\beta\} \subset \{a,b,c,d,e,f,g\}\}$. For which 7-tuples $(a,b,c,d,e,f,g)$ does there exist an $\text{MOA}(M^*; abcdefg, 2)$?

> The existence theory for mixed orthogonal arrays of strength two with seven factors is far from complete and merits further study.

*In Lean:* Formalized in Lean 4 with Mathlib's `Fin`, `Finset`, and `Nat.lcm`: given factor levels s : Fin 7 → ℕ with s i ≥ 2 for all i, define M*(s) as the least common multiple of s i * s j over all distinct i, j. The existence predicate asks whether there exists A : Fin (M*(s)) → ((i : Fin 7) → Fin (s i)) such that for all i < j, every pair in Fin (s i) × Fin (s j) appears exactly M*(s) / (s i * s j) times. Small finite cases are decidable by computation (`decide`).

### OP-366 · Generalized Simonovits-Sos Conjecture on k-AP-Intersecting Families

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.26243, after Conjecture 1.2 — *Families that intersect in an arithmetic progression*

For integers $k \ge 3$ and $n \ge k$, a $k$-term arithmetic progression ($k$-AP) in $\{1, \dots, n\}$ is a set $Q(a,d) = \{a, a+d, \dots, a+(k-1)d\}$ with $a, d \ge 1$ and $a+(k-1)d \le n$. A family $\mathcal{F} \subseteq 2^{[n]}$ is $k$-AP-intersecting if $F_1 \cap F_2$ contains a $k$-AP for all $F_1, F_2 \in \mathcal{F}$. Let $m_{k,n} = \max \{|\mathcal{F}| / 2^n : \mathcal{F} \subseteq 2^{[n]} \text{ is } k\text{-AP-intersecting}\}$ and $m_k = \lim_{n \to \infty} m_{k,n}$. Is $m_k = 2^{-k}$ for all $k \ge 3$?

> A natural generalization of this conjecture is $m_{k}=2^{-k}$ for all $k\geq 3$ .

*In Lean:* Let `is_kAP (k : ℕ) (S : Finset ℕ) : Prop` denote that `S` is an arithmetic progression of length `k` with common difference `d ≥ 1`. A family `F ⊆ Finset (Finset.Iic n)` is `k`-AP-intersecting if every pairwise intersection contains some `k`-AP. Define `m (k, n)` as the supremum of `(F.card : ℝ) / 2^n` over all such families. The question asks whether $\lim_{n \to \infty} m(k, n) = 2^{-k}$ for all $k \ge 3$.

### OP-372 · Existence of a balanced 6-coloring of K_36

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24484, Sec. 8 — *Erd\H{o}s-Gy\'arf\'as Balanced Five-Colorings*

Does the complete graph $K_{36}$ admit a balanced 6-coloring? That is, does there exist a 6-coloring of the edges of $K_{36}$, $c : E(K_{36}) \to \{1, \dots, 6\}$, such that every subset of 7 vertices spans at least one edge of each of the 6 colors (equivalently, such that $E(K_{36})$ can be partitioned into 6 graphs each having independence number at most 6)?

> The next case, $r=6$ , is of independent interest: $6$ is not a prime power, so no affine plane of order $6$ exists, and it is open whether even $K_{36}$ has a balanced $6$ -coloring.

*Why:* For prime powers $r$, an affine plane of order $r$ yields a balanced $r$-coloring of $K_{r^2}$. Because 6 is not a prime power, no affine plane of order 6 exists (Tarry 1901; Bruck-Ryser theorem). It is therefore unknown whether $K_{36}$ admits any balanced 6-coloring at all, or whether non-affine balanced colorings can reach $r^2$ when affine planes fail.

*In Lean:* Let $r = 6$ and $n = 36$. In Lean 4 with Mathlib's `SimpleGraph` and `Sym2`, define `Balanced (c : Sym2 (Fin 36) → Fin 6) : Prop` as `∀ S : Finset (Fin 36), S.card = 7 → ∀ k : Fin 6, ∃ u v ∈ S, u ≠ v ∧ c s(u, v) = k`. The problem asks whether `∃ c : Sym2 (Fin 36) → Fin 6, Balanced c` holds. For $n = 36$, this is a finite combinatorial problem decidable by exhaustive search or SAT encoding modulo symmetries, but computationally challenging.

### OP-393 · Hamiltonicity of middle weight bands in binary necklace graphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24758, Conjecture 3 — *Optimal single-track Gray codes from Gray-ordered necklaces*

Let $n = 2m+1 \ge 5$ be an odd integer, and let $1 \le \ell \le m$ be an integer. Consider the necklace graph on $\{0, 1\}^n / \mathbb{Z}_n$, where vertices are binary necklaces of length $n$, and two necklaces are adjacent if they have representatives at Hamming distance 1. Is the induced subgraph on the set of necklaces whose Hamming weight (the number of ones in any representative) lies in the interval $[m+1-\ell, m+\ell]$ Hamiltonian?

> For every odd $n=2m+1\geq 5$ and every $1\leq\ell\leq m$ , the subgraph of the necklace graph induced by the necklaces of weight in $[m+1-\ell,m+\ell]$ is Hamiltonian.

*In Lean:* Can be formalized using `SimpleGraph` on the quotient type of `Fin n → Bool` by the cyclic shift relation. The weight of a necklace is well-defined as the sum of bits. The induced subgraph is obtained via `SimpleGraph.induce`. Hamiltonicity can be defined as the existence of a cycle containing every vertex of the induced subgraph. For small odd $n$ and $\ell$ (e.g., $n=5, 7$), this is a finite graph Hamiltonicity problem decidable by exhaustive search.

### OP-394 · Extension of rotation-invariant symmetric chain decompositions to Hamilton cycles in necklace graphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24758, Conjecture 2 — *Optimal single-track Gray codes from Gray-ordered necklaces*

For every prime $n$, consider the rotation-invariant symmetric chain decomposition of the Boolean lattice $\{0,1\}^n$ into saturated chains invariant under cyclic shifts (which induces a decomposition of the non-constant necklace graph $Q_n$ into paths). Do these paths extend to a Hamilton cycle of $Q_n$ by joining chain bottoms to bottoms and tops to tops?

> For every prime $n$ the Griggs–Killian–Savage chains (with $0^{n}$ and $1^{n}$ removed) extend to a Hamilton cycle of  $Q_{n}$ .

*In Lean:* Requires formalizing the symmetric chain decomposition of the Boolean hypercube invariant under cyclic shifts of prime length $n$. Each chain maps to a path in the necklace graph $Q_n$. The question asks for an ordering of the chains and joins between their top and bottom endpoints that yields a Hamilton cycle of $Q_n$. For small primes like $n=5, 7$, the chain decomposition and cycle extension can be computed and verified by `decide`.

### OP-398 · Spectrality of 16-element translational tiles in F_2^8

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24022, Remark 7.2 — *Fuglede's conjecture holds in $\mathbb{F}_2^7$*

Let $E$ be a subset of the eight-dimensional binary vector space $\mathbb{F}_2^8$ with $|E| = 16$. Suppose there exists a subset $T \subseteq \mathbb{F}_2^8$ such that $E \oplus T = \mathbb{F}_2^8$ (that is, every element of $\mathbb{F}_2^8$ is uniquely expressible as $e + t$ with $e \in E$ and $t \in T$). Is $E$ necessarily spectral, meaning that there exists a spectrum $B \subseteq \mathbb{F}_2^8$ of size 16 such that for all distinct $b, b' \in B$, $\sum_{e \in E} (-1)^{(b + b') \cdot e} = 0$?

> In $\mathbb{F}_{2}^{8}$ only a few cases remain open after the arguments above. Tiles of size at least $32$ are spectral by Corollary 3.4 , and sets of size at most eight are treated by Lemmas 2.3 and 2.4 , so the tile-to-spectral implication there is open only for tiles of size $16$ .

*In Lean:* In Lean 4, F_2^8 is represented as `Fin 8 → ZMod 2`. A translational tiling pair is a pair of subsets `E, T : Finset (Fin 8 → ZMod 2)` such that every element of the group is uniquely decomposed as `e + t` with `e ∈ E` and `t ∈ T`, which is equivalent to `E + T = Finset.univ` and `#E * #T = 256`. Spectrality is stated by asserting the existence of a set `B : Finset (Fin 8 → ZMod 2)` of cardinality `#E` such that for every distinct `b, b' ∈ B`, the Walsh sum `∑ e in E, (-1 : ℤ)^((LinearMap.dotProd (b + b') e).val) = 0`. Because the group has size 256, whether a specific 16-element tile is spectral is decidable by exhaustive finite computation (`decide`).

### OP-400 · Polynomial-time ranking and unranking of S-avoiding permutations for three or more offsets

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23958, Remark 6.5 — *Unranking $S$-avoiding permutations with two forbidden offsets*

Let n be a positive integer, and let S ⊂ ℤ be a finite subset with |S| ≥ 3. A permutation π of {1, ..., n} is S-avoiding if π(i) - i - s ≢ 0 (mod n) for every i ∈ {1, ..., n} and every s ∈ S. The lexicographic ranking problem asks for the position of a given S-avoiding permutation in the lexicographic order of all S-avoiding permutations of {1, ..., n}, and the unranking problem asks for the permutation at a given index. Does there exist an algorithm that performs lexicographic ranking and unranking of S-avoiding permutations of {1, ..., n} in time polynomial in n for every fixed finite set S ⊂ ℤ with |S| ≥ 3, or in particular for S = {-1, 0, 1}?

> The argument uses the2-regularity of the graph essentially, so|S| ≥3is not covered. For|S|=k, each forbidden square hask−1neighbors in its row andk−1neighbors in its column, giving2(k−1)neighbors, hence fork≥3Lemma 3.2 no longer applies, and [1, Open Question 40] remains open for those sets.

*Why:* Kagey (Discrete Appl. Math. 355, 2024) posed Open Question 40 asking for polynomial-time ranking and unranking algorithms for S-avoiding permutations. Theorem 5.3 settles the question for all sets S with |S| ≤ 2 by showing the forbidden board graph is 2-regular. The paper explicitly remarks that for |S| ≥ 3, the graph has degree 2(|S|-1) ≥ 4, so prefix deletion can leave components of unbounded treewidth, leaving the complexity open.

*In Lean:* In Lean 4, an S-avoiding permutation can be formalized as a subtype of `Equiv.Perm (Fin n)` satisfying `∀ i : Fin n, ∀ s ∈ S, (π i : ℤ) - (i : ℤ) - s ≢ 0 [ZMOD n]`. The set of such permutations is a `Finset (Equiv.Perm (Fin n))`, which inherits the lexicographic order on `Fin n → Fin n`. The ranking function is an injection from the subtype into `Fin (card W)`. Polynomial-time computability would be stated via a standard complexity model or formalized by constructing an explicit algorithm whose number of arithmetic operations is bounded by a polynomial in n. For fixed small n (e.g. n ≤ 7), the set of permutations and prefix counts are decidable by `decide`.

### OP-407 · Asymptotic Fraction of Planar Points Avoiding Both Minimum and Maximum Distances

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24803, Sec. 1.1, item (v) and Conjecture 19 — *Avoiding Distances*

Let X ⊂ ℝ² be a finite set of n points with |X| = n ≥ 2, and let a₁ and a_s denote the minimum and maximum pairwise Euclidean distances among distinct points of X, respectively. Let g(X, {a₁, a_s}) denote the maximum size of a subset Y ⊆ X such that no two points in Y are at distance a₁ or a_s, and let g(n, {a₁, a_s}) = min_{|X|=n} g(X, {a₁, a_s}). Theorem 9 establishes that (8n - 20)/47 ≤ g(n, {a₁, a_s}) ≤ 5n/16. What is the value of the asymptotic ratio lim_{n → ∞} g(n, {a₁, a_s}) / n? In particular, does lim_{n → ∞} g(n, {a₁, a_s}) / n = 5/16?

> There is a subset of $X$ of size $8n/47$ that avoids both the minimum and maximum distance; on the other hand, there exists $X$ such that at most $5n/16$ points can be retained with this property.

*Why:* Theorem 9 establishes (8n - 20)/47 ≤ g(n, {a₁, a_s}) ≤ 5n/16. Conjecture 19 conjectures that the upper bound 5n/16 - O(1) is the true value. Closing this gap is the central open problem highlighted in the paper and screening note.

*In Lean:* Given a finite type X with an embedding f : X → EuclideanSpace ℝ (Fin 2), let A be the set of distances dist (f u) (f v) for u ≠ v. Let a₁ = sInf A and a_s = sSup A. Form the simple graph on X with edges between pairs at distance a₁ or a_s. The independence number α is the size of the largest independent set. The question asks for the limit infimum of α / n as n → ∞. Finite configurations can be tested by computing maximum independent sets using Finset.

### OP-408 · Independence Ratio of Planar Unit Distance Graphs with Minimum Degree at Least Three

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24803, Conjecture 18 — *Avoiding Distances*

Let X ⊂ ℝ² be a finite set of n points in the plane whose unit distance graph G(X, {1}) (the graph with vertex set X and edges between pairs of points at Euclidean distance 1) has minimum degree at least 3. Does there exist an absolute constant c < 1 (independent of n and X) such that the independence number α(G(X, {1})) ≤ c n for every such point set X?

> Let $X$ be a set of $n$ points in the plane, with $1\in A(X)$ , such that the minimum degree in the corresponding unit distance graph is at least $3$ .

*Why:* When the minimum degree is 2, the authors give an explicit construction achieving independence ratio 1 - Θ(n^{-1/2}), showing min degree 2 is insufficient. They conjecture that minimum degree at least 3 is sufficient to bound the independence ratio strictly below 1.

*In Lean:* For a finite point set X : Finset (EuclideanSpace ℝ (Fin 2)) with card X = n, define the unit distance graph G with vertices X and edges {u, v} with dist u v = 1. The condition is that ∀ v ∈ X, G.degree v ≥ 3 implies G.independenceNumber ≤ c * n for some constant c < 1 independent of n and X. Small point sets with min degree ≥ 3 can be checked computationally using Lean's decide on graph models.

### OP-409 · Asymptotic Dependence of Distance Avoidance Fraction on Number of Forbidden Distances

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24803, Sec. 6, item 2(3) — *Avoiding Distances*

For positive integers n and k, let g(n, k) denote the minimum over all n-point sets X ⊂ ℝ² and all k-element distance subsets D ⊆ {dist(u, v) : u, v ∈ X, u ≠ v} of the maximum cardinality of a subset Y ⊆ X avoiding every distance in D. What is the asymptotic behavior of c_k = lim_{n → ∞} g(n, k) / n as k → ∞? Specifically, does there exist a constant C > 0 such that c_k ≥ k^{-C} for all k, or does c_k decrease exponentially in k?

> Find an improved dependence of $g(n,k)$ in terms of $k$ ; note that Theorem 8  leaves an exponential gap.

*Why:* Theorem 8 proves that (0.2293)^k n ≤ g(n, k) ≤ O(n / (k sqrt(log k))), leaving an exponential gap between the upper and lower bounds as functions of k.

*In Lean:* Let g(n, k) be defined as the infimum over all n-element subsets X ⊂ ℝ² and all k-element distance subsets D ⊆ {dist u v | u, v ∈ X, u ≠ v} of the maximum independent set size in the graph forbidding distances in D. Stating bounds on c_k = liminf_{n → ∞} g(n, k)/n uses Filter.atTop and real limits.

### OP-413 · Existence of empty monochromatic pentagons in bichromatic planar point sets

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23920, Question 5.1 — *Almost Empty Monochromatic Polygons in Planar Point Sets*

Does every sufficiently large 2-colored planar point set in general position contain a monochromatic empty simple pentagon (not necessarily convex)? Equivalently, is $\lambda_5^\star(2) = 0$, where $\lambda_r^\star(c)$ denotes the minimum integer $s \ge 0$ such that every sufficiently large $c$-colored planar point set in general position contains a monochromatic simple $r$-gon with at most $s$ interior points?

> Does every sufficiently large $2$ -colored planar point set in general position contain a monochromatic empty $5$ -gon, not necessarily convex?

*Why:* The paper shows that every sufficiently large 2-colored point set in general position contains a monochromatic pentagon with at most 1 interior point (lambda_5^*(2) <= 1), while known results establish that monochromatic empty convex pentagons can be avoided in arbitrarily large 2-colored sets. Whether allowing non-convex simple pentagons yields an empty monochromatic pentagon remains open.

*In Lean:* Requires formalizing planar point sets in general position (no three points collinear), simple polygons spanned by point subsets, the interior of a simple polygon in R^2 (via winding numbers or polygon orientation), and 2-colorings of finite sets. Small finite instances (checking whether every 2-coloring of n points in general position contains an empty monochromatic simple pentagon) can be encoded via chirotopes / order types and evaluated by SAT or exhaustive computation over point set databases.

### OP-414 · Existence of empty monochromatic hexagons in bichromatic planar point sets

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23920, Sec. 1.1, after Thm 1.3 (line 203) — *Almost Empty Monochromatic Polygons in Planar Point Sets*

Does every sufficiently large 2-colored planar point set in general position contain a monochromatic empty simple hexagon (not necessarily convex)? That is, is $\lambda_6^\star(2) = 0$?

> Determining the exact value of $\lambda_{6}^{\star}(2)$ , and more generally of $\lambda_{r}^{\star}(2)$ for $r\geq 5$ , remains open. No positive lower bounds are currently known for these quantities. Indeed, it is possible that $\lambda_{r}^{\star}(2)=0$ for every fixed $r\geq 3$ , that is, every sufficiently large $2$ -colored planar point set in general position contains a monochromatic empty $r$ -gon, not necessarily convex.

*Why:* The paper proves lambda_6^*(2) <= 1, improving the general bound of floor((6-2)/2) = 2. It also proves that sufficiently large 2-colored Horton sets always contain monochromatic empty r-gons for all r >= 3, removing the usual source of counterexamples. However, determining whether lambda_6^*(2) = 0 holds for all point sets remains open.

*In Lean:* Requires defining general position in R^2, simple 6-gons on subsets of points, interior points, and 2-colorings. For fixed n, whether all 2-colorings of an n-point order type contain an empty simple monochromatic hexagon is a finite combinatorial problem amenable to SAT solvers and order type enumeration.

### OP-415 · Asymptotic leading coefficient of minimum interior points in multicolored polygons

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23920, Sec. 5, closing paragraph (line 1084) — *Almost Empty Monochromatic Polygons in Planar Point Sets*

For each fixed integer $r \ge 3$, what is the asymptotic growth rate of $\lambda_r^\star(c)$ as the number of colors $c \to \infty$? In particular, does the limit $\lim_{c \to \infty} \lambda_r^\star(c) / c$ exist, and does it equal $(r - 2)/2$, $r - 2$, or a value strictly between the two bounds?

> Determining the asymptotic behavior of $\lambda_{r}^{\star}(c)$ and, in particular, closing the gap between the leading constants remains an interesting open problem.

*Why:* For fixed r >= 3 and c colors, the paper proves that (r - 2) * floor((c - 1) / 2) <= lambda_r^*(c) <= (r - 2)(c - 2) + floor((r - 2)*delta_c), where delta_c in (0, 1/2]. The leading coefficients of c are (r - 2)/2 and r - 2 respectively, leaving a factor of 2 gap for all r >= 3 (including r = 3).

*In Lean:* Requires defining the function $\lambda_r^\star(c) : \mathbb{N}_{\ge 3} \times \mathbb{N}_{\ge 2} \to \mathbb{N}$, and formalizing the limit as $c \to \infty$ using Mathlib's Filter.Tendsto along Filter.atTop in Real.

### OP-426 · Existence of fourth-root Butson Hadamard matrices at all even orders

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27175, Sec. 5.3, Problem 8 — *Recent progress in the construction of Hadamard matrices*

Does a Butson Hadamard matrix $\mathrm{BH}(n,4)$ exist at every even positive integer order $n$? That is, for every even $n \ge 2$, does there exist an $n \times n$ matrix $H$ with entries in the fourth roots of unity $\{\pm 1, \pm i\}$ such that $H H^* = n I_n$?

> Does a $\mathrm{BH}(n,4)$ exist at every even order $n$ ? This is a conjecture of Seberry [ 97 , Conjecture 1.4.11] , and it implies the Hadamard conjecture.

*In Lean:* In Mathlib, define Butson Hadamard matrices using `Matrix (Fin n) (Fin n) ℂ` with entries in roots of unity `rootsOfUnity 4 ℂ` satisfying `H * Hᴴ = n • 1`. The existence of a $\mathrm{BH}(n, 4)$ is decidable for small even $n$ by constraint satisfaction or integer linear programming.

### OP-427 · Existence of sixth-root Butson Hadamard matrices at twice-prime orders

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27175, Sec. 5.3, Problem 9 — *Recent progress in the construction of Hadamard matrices*

Does a Butson Hadamard matrix $\mathrm{BH}(2p,6)$ exist for every prime number $p$? That is, for every prime $p$, does there exist a $(2p) \times (2p)$ matrix $H$ with entries in the sixth roots of unity such that $H H^* = 2p I_{2p}$?

> Does a $\mathrm{BH}(2p,6)$ exist for every prime $p$ ? This is a conjecture of Szőllősi [ 97 , Conjecture 1.4.47] . According to  [ 25 ] , the undecided even orders below $100$ are  $46$ , $74$ , $86$ and $94$ , all of this form.

*In Lean:* In Mathlib, define Butson Hadamard matrices $\mathrm{BH}(2p, 6)$ as matrices in `Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ` with entries in `rootsOfUnity 6 ℂ` satisfying `H * Hᴴ = (2 * p) • 1`. Small prime cases such as $p = 23, 37, 43, 47$ can be tested computationally.

### OP-428 · Existence of cocyclic Hadamard matrices at all orders divisible by 4

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27175, Sec. 5.6, Problem 16 — *Recent progress in the construction of Hadamard matrices*

Does there exist a cocyclic Hadamard matrix of order $4n$ for every positive integer $n$? That is, for every $n \ge 1$, does there exist a finite group $G$ of order $4n$ and a 2-cocycle $\psi : G \times G \to \{\pm 1\}$ such that the matrix $[\psi(g, h)]_{g, h \in G}$ is a Hadamard matrix of order $4n$?

> Is there a cocyclic Hadamard matrix at every order divisible by $4$ ? This is a conjecture of de Launey and Horadam [ 56 ] .

*In Lean:* Define 2-cocycles $\psi : G \times G \to \{\pm 1\}$ on a finite group $G$ of order $4n$ satisfying $\psi(g, h)\psi(gh, k) = \psi(g, hk)\psi(h, k)$, and form the matrix $M_{g,h} = \psi(g, h)$. The condition that $M$ is Hadamard is $M M^{\mathsf{T}} = 4n I_{4n}$. For small values of $n$, this is decidable by enumerating cohomology classes.

### OP-439 · Absolute minimum size of a matroid counterexample to the multiplicative Merino-Welsh inequality

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.27706, Theorem 5.9(vi); the paper does not ask it — *On minimum-size matroid counterexamples to the multiplicative Merino--Welsh inequality*

Let $M$ be a finite loopless and coloopless matroid whose Tutte polynomial $T_M(x,y)$ satisfies $T_M(2,0)T_M(0,2) < T_M(1,1)^2$. What is the minimum possible number of elements $|E(M)|$? In particular, is the minimum size equal to 62 (achieved by the 2-thickening of the uniform matroid $U_{31,21}$), or does there exist a counterexample with $|E(M)| \le 60$?

*Why:* Theorem 5.9 proves that if $M$ is a minimum-size loopless and coloopless matroid counterexample to the multiplicative Merino-Welsh inequality, then its ground set partitions into 2-element parallel or series classes, and its compressed core $N$ satisfies $|E(M)| = 2|E(N)|$. Theorem 4.1 shows that the smallest counterexample among uniform thickenings is $U_{31,21}^{(2)}$ of size 62. Hence either the absolute minimum size is 62, or there exists a counterexample of size at most 60. Determining whether 62 is minimal among all matroids remains open.

*In Lean:* Using Mathlib's matroid framework (`Mathlib.Combinatorics.Matroid`), define the Tutte polynomial evaluation ratio $R(M) = (T_M(2,0) * T_M(0,2)) / (T_M(1,1)^2)$. The question asks whether $\min \{ |E(M)| : M \text{ loopless, coloopless}, R(M) < 1 \} = 62$. By Theorem 5.9, any such minimal counterexample has even size $2k \le 60$ with compressed core of size $k \le 30$.

### OP-463 · Minimum dimension for a spherical counterexample to Gale's conjecture

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.28828, Sec. 5, Question 3 — *A counterexample to Gale's conjecture in $\mathbb{R}^3$*

For each integer n ≥ 3, let S^{n-1} = { x ∈ ℝⁿ : ‖x‖ = 1 } be the Euclidean unit sphere, and for any subset V ⊆ S^{n-1} of positive diameter, let β_{n+1}(V) = inf { max_{1 ≤ i ≤ n+1} diam(V_i) / diam(V) : ⋃_{i=1}^{n+1} V_i ⊇ V }. Let β_{n+1}(S^{n-1}) be the optimal diameter ratio for (n+1)-partitions of the full sphere. What is the smallest dimension n ≥ 3 for which there exists a subset V ⊆ S^{n-1} satisfying β_{n+1}(V) > β_{n+1}(S^{n-1})?

> What is the smallest $n$ for which there exists a counterexample to Gale’s conjecture that is a subset of $S^{n-1}$ ?

*Why:* The 101-point counterexample in ℝ³ is substantially non-spherical (its radial projection to the sphere is no longer a counterexample). Counterexamples to the Borsuk conjecture consist of vectors of equal length and thus yield spherical counterexamples to Gale's conjecture in sufficiently high dimensions (at least 63), but the minimal dimension for a spherical counterexample is unknown.

*In Lean:* Requires `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, defining β_{n+1}(V) for subsets V, and asserting the existence of V ⊆ S^{n-1} with β_{n+1}(V) > β_{n+1}(S^{n-1}). Finite spherical configurations can be tested computationally.

### OP-464 · Optimality of regular simplex partition of Euclidean balls for n at least 4

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.28828, Sec. 5, Question 4 — *A counterexample to Gale's conjecture in $\mathbb{R}^3$*

For each integer n ≥ 4, let Bⁿ = { x ∈ ℝⁿ : ‖x‖ ≤ 1 } be the Euclidean closed unit ball, and let σ_n = sqrt((n+1)/(n+2)) when n is even, and σ_n = sqrt(1/2 + (1/2) sqrt((n-1)/(n+3))) when n is odd. The partition of S^{n-1} into n+1 congruent regular spherical simplices obtained by central projection of an inscribed regular n-simplex yields a partition of Bⁿ into n+1 parts of diameter ratio σ_n. Is β_{n+1}(Bⁿ) = σ_n for every n ≥ 4, or does there exist an integer n ≥ 4 and a partition of Bⁿ into n+1 sets each having diameter strictly less than σ_n diam(Bⁿ)?

> Is the partition of $S^{n-1}$ into $n+1$ regular spherical simplices optimal for every $n\geq 4$ , i.e., is $\beta_{n+1}(B^{n})=\sigma_{n}$ ?

*Why:* The regular spherical simplex partition of S^{n-1} is known to achieve the optimal diameter ratio σ_n only for n = 2 and n = 3. For n ≥ 4, it is unknown whether the ball Bⁿ admits an (n+1)-partition with strictly smaller maximum diameter.

*In Lean:* Stated using `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`, the definition of β_{n+1}(Bⁿ), and the explicit algebraic constant σ_n : ℝ. The question asks whether every (n+1)-partition of Bⁿ has at least one part with diameter at least σ_n diam(Bⁿ).

### OP-478 · Maximum Size of Minor-Minimal Matroids Containing a k-Connected Set for k at Least 4

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.29979, Sec. 1, after Prop. 1.2 — *On $k$-connected Sets in Matroids*

Let $k \ge 4$ be an integer. For a finite matroid $M$ with ground set $E(M)$ and connectivity function $\lambda_M(A) = r(A) + r(E(M) \setminus A) - r(M)$, a subset $Z \subseteq E(M)$ is called $k$-connected if $\lambda_M(A) \ge \min(|Z \cap A|, |Z \setminus A|, k-1)$ for all $A \subseteq E(M)$. Suppose $M$ is minor-minimal with respect to having $Z$ as a $k$-connected set, that is, for every element $x \in E(M) \setminus Z$, the set $Z$ is not $k$-connected in the deletion $M \setminus x$ and not $k$-connected in the contraction $M / x$. What is the maximum size $|E(M)|$ as a function of $k$ and $|Z|$, and what are the extremal matroids that achieve this bound?

> Find a sharp bound on the size of a matroid $M$ that contains a $k$ -connected set $Z$ such that there is no element $x$ of $E(M)-Z$ for which $Z$ is $k$ -connected in $M\backslash x$ or in $M/x$ . He also sought a description of the extremal examples.

*In Lean:* Can be formalized using Mathlib's `Matroid` structure on a finite ground set. The connectivity function λ_M(A) is defined as `M.r A + M.r (M.E \ A) - M.r M.E`. Minor-minimality is defined as a predicate on a matroid M and a subset Z ⊆ M.E requiring that for all x ∈ M.E \ Z, Z is neither k-connected in `M ＼ {x}` nor in `M ／ {x}`. Small cases such as k = 4 and small |Z| can be checked by computational enumeration of small matroids.

### OP-505 · Infimum of Upper Growth Rates of Classes Without Proper Growth Rates

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.30369, Sec. 2, under "What remains open" — *Permutation classes need not have proper growth rates*

What is the infimum of the upper growth rates $\overline{\mathrm{gr}}(\mathcal{C}) = \limsup_{n \to \infty} |\mathcal{C}_n|^{1/n}$ over all proper permutation classes $\mathcal{C}$ that do not have a proper growth rate (classes for which $\liminf_{n \to \infty} |\mathcal{C}_n|^{1/n} < \limsup_{n \to \infty} |\mathcal{C}_n|^{1/n}$)? In particular, is this infimum strictly greater than $\xi \approx 2.30522$, and does there exist any such class with upper growth rate less than $\lambda_B \approx 2.35698$?

> Theorem 1.1 also raises the question of how small the upper growth rate of such a class can be. The results above show that its upper growth rate must be at least $\xi$ , or at least $\varphi^{2}$ if it is finitely based.

*In Lean:* Define the upper growth rate of a permutation class as the limit superior of `(card (C n)) ^ (1 / n)` and lower growth rate as the limit inferior. State the problem as determining the infimum over all proper permutation classes `C` where `liminf < limsup` of the value `limsup`. The known lower bound is `\xi \approx 2.30522`.

### OP-531 · Computational complexity of deciding existence of a sharp cyclic labeling

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.31807, Question 12.2 — *Additive energy and Fourier complexity of graphs*

Given a finite simple undirected unweighted graph $G = (V, E)$, what is the computational complexity of the decision problem of determining whether $G$ admits a sharp cyclic labeling $\pi : \mathbb{Z}_{|V|} \to V$ (that is, a bijection under which the Fourier transform of the adjacency matrix has at most one nonzero entry per row and column)? In particular, is this decision problem NP-complete?

> For simple unweighted graphs, what is the computational complexity of deciding whether a sharp cyclic labeling exists, and what is the complexity of approximating $\operatorname{FR}_{\min}(G)$ or $E_{\mathrm{edge}}^{\max}(G)$ to prescribed accuracy?

*Why:* The paper raises the decision problem for simple unweighted graphs following an NP-hardness result for weighted graphs by prior authors.

*In Lean:* In Lean's computability theory, formulated as the language of encodings of finite simple graphs that admit a sharp cyclic labeling. NP-membership follows because a candidate permutation can be certified in polynomial time by discrete Fourier transform of the adjacency matrix.

### OP-532 · Asymptotic order of maximum triangle-free sets in Hamming graphs at fixed even distances

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.32789, Conjecture 1.7 — *Triangle-Free Sets in Exact-Distance Hamming Graphs*

Let q ≥ 2 and h ≥ 1 be fixed integers. For integers n ≥ 2h, let H_q(n, 2h) be the graph on [q]^n with edges between vertices at Hamming distance 2h, and let T_q(n, 2h) denote the maximum size of a vertex subset A ⊆ [q]^n inducing a triangle-free subgraph. Does there exist a constant c = c(q, h) > 0 such that T_q(n, 2h) ≥ c · q^n / n^h for all sufficiently large n, establishing T_q(n, 2h) = Θ_{q,h}(q^n / n^h)?

> First, can the lower bounds of Theorem 2.5 and Proposition 3.1 be improved to match the binary-subcube upper bound at every fixed even distance, as proposed in Conjecture 1.7 ?

*Why:* Proposition 1.2 proves T_q(n, 2h) = O_{q,h}(q^n / n^h). Theorem 1.3 matches this at h=1 for all q, and Theorem 1.6 matches it at q=3, h=2. Conjecture 1.7 asserts that this upper bound is tight in order of magnitude for all q ≥ 2 and all h ≥ 1.

*In Lean:* For fixed q ≥ 2 and h ≥ 1, define the graph on (Fin n → Fin q) with edge relation hammingDist x y = 2 * h. A finset A is triangle-free if no three distinct points are pairwise adjacent. State the conjecture as: ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (Fin n → Fin q), IsTriangleFree A ∧ c * (q^n / n^h : ℝ) ≤ A.card. Small cases (e.g. q=3, h=2, small n) are decidable by SAT/MIP or clique computation.

### OP-533 · Vanishing density of triangle-free sets in ternary distance-three Hamming graphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.32789, Sec. 6, open question 2 — *Triangle-Free Sets in Exact-Distance Hamming Graphs*

Let T_3(n, 3) denote the maximum size of a subset of {0, 1, 2}^n that contains no triangle in the graph whose edges connect words at Hamming distance 3. Does the density T_3(n, 3) / 3^n tend to 0 as n → ∞; that is, is T_3(n, 3) = o(3^n)?

> Second, can the constant-density upper bound of Proposition 2.6 be replaced by a vanishing-density bound? In particular, is  $T_{3}(n,3)=o(3^{n})$ , improving the current estimate

*Why:* The paper proves T_3(n,3) = Ω(3^n log log n / log n) and T_3(n,3) ≤ (5/27 + O(1/n)) 3^n, establishing that T_3(n,3) is much larger than the polynomial bounds seen at even distances, but leaving open whether the density tends to zero.

*In Lean:* Using Mathlib's Filter.Tendsto and hammingDist on Fin n → Fin 3: define T_3(n,3) as the maximum cardinality of a finset A ⊆ (Fin n → Fin 3) containing no three vertices at mutual Hamming distance 3. The open problem is stated as: Filter.Tendsto (fun n : ℕ => ((T_3 n 3 : ℝ) / (3 : ℝ)^n)) Filter.atTop (nhds 0). Finite cases n = 3, 4, 5 can be computed exactly by integer programming.

### OP-120 · Sublinear Minimum Edge Completion for Consecutive Cycle Sums

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.08889, Sec. 5, after Proposition 1 — *Consecutive Cycle Sums*

Let $n \in \mathbb{N}$ with $n \ge 3$. Let $C_n$ denote the standard cycle graph on vertices $\{1, \ldots, n\}$ with edges $(i, i+1)$ for $1 \le i < n$ and $(n, 1)$. For a graph $G$ on $\{1, \ldots, n\}$ containing $C_n$ as a subgraph, a subset $S \subseteq \{1, \ldots, n\}$ is called connected if the induced subgraph $G[S]$ is connected. Define the sum of $S$ by $S^* = \sum_{v \in S} v$. The graph $G$ is called complete if every integer $k \in \{1, \ldots, n(n+1)/2\}$ can be written as $S^*$ for some connected subset $S$ of $G$. Let $\text{mEC}(n)$ denote the minimum number of additional edges $|E(G) \setminus E(C_n)|$ such that $G$ is complete. For every integer $a \ge 1$, does there exist an integer $N_a$ such that for all $n \ge N_a$, $\text{mEC}(n) \le n / a$? (Equivalently, does $\text{mEC}(n) = o(n)$ as $n \to \infty$?)

> The induction step of proposition 1 seems like it can be extended to $\text{mEC}(n)\leq\frac{n}{a}$ for any $a\in\mathbb{N}$ when $n$ is large enough. However, it is unclear how to prove a base case.

*Why:* The paper proves mEC(n) <= n/2 - 1 for n >= 8 via Proposition 1 and notes that the inductive argument appears extendable to n/a for any integer a >= 1 given an appropriate base case, but leaves open whether mEC(n) is indeed sublinear (o(n)) in n.

*In Lean:* In Lean 4, formalize a graph on vertex set `Fin n` containing the cycle `C_n` using `SimpleGraph (Fin n)`. A set `s : Finset (Fin n)` is connected if `(G.induce (s : Set (Fin n))).Connected`. The arc sum is `s.sum (fun v => v.val + 1)`. Define `mEC n` as the minimum over graphs `G` containing `C_n` of `G.edgeFinset.card - n` such that for every `k ∈ Finset.Icc 1 (n*(n+1)/2)`, there exists a connected vertex set `s` in `G` with sum `k`. The conjecture asserts `∀ a : ℕ, a ≥ 1 → ∃ N : ℕ, ∀ n ≥ N, mEC n ≤ n / a`. Small cases such as `mEC 8 = 1` are decidable by finite computation.

### OP-122 · Asymptotic Density of Missing Consecutive Cycle Sums

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.08889, Sec. 3, before Lemma 2; the paper does not ask it — *Consecutive Cycle Sums*

Let $C_n$ be the cycle graph with vertices labeled $1, \ldots, n$ in consecutive clockwise order, and let $T_n = n(n+1)/2$. An arc sum is the sum of vertex labels on a contiguous path in $C_n$. Let $\mathcal{M}_n = \{1, \ldots, T_n\} \setminus \{A^* : A \text{ is an arc of } C_n\}$ be the set of missing sums on the $n$-cycle. Does the asymptotic density of missing sums $\lim_{n \to \infty} \frac{|\mathcal{M}_n|}{T_n}$ exist, and if so, what is its value?

*Why:* The paper proves that the set of missing sums on the standard n-cycle is nonempty for n = 6 and all n >= 8. Lemma 3 establishes an asymptotic lower bound of order (ln 2) T_n on standard-sum non-achievable numbers, showing that missing sums constitute a positive fraction of [1, T_n]. However, the paper leaves open the exact characterization of which sums are missing and the exact asymptotic proportion of missing values.

*In Lean:* Define the set of arc sums for the standard n-cycle: `arcSums (n : ℕ) : Finset ℕ` containing all standard sums `∑ x ∈ Finset.Icc i j, x` and wrap sums `(∑ x ∈ Finset.Icc j n, x) + (∑ x ∈ Finset.Icc 1 i, x)`. The set of missing sums is `missing (n : ℕ) = (Finset.Icc 1 (n*(n+1)/2)) \ arcSums n`. The question asks for the existence and value of the limit of `(missing n).card / (n*(n+1)/2 : ℝ)` as `n → ∞`. Values of `(missing n).card` are computable for any concrete `n` by `decide`.

### OP-143 · Leading asymptotic constant for minimal sets with no unique sums

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.09349, Theorem 1.2; the paper does not ask it — *A near-quadratic lower bound for sets with no unique sums*

Let $m(p)$ denote the minimum size of a subset $A \subseteq \mathbb{F}_p$ with $|A| \ge 2$ such that every element of $A + A$ has at least two representations as an unordered pair of elements of $A$. Does the limit $\lim_{p \to \infty} \frac{m(p)}{(\log p)^2}$ exist along the primes, and if so, is it equal to $\frac{1}{2 (\log 3)^2}$?

*Why:* Theorem 1.2 establishes the upper bound $m(p) \le \frac{1}{2(\log 3)^2} (\log p)^2 + O\left(\frac{(\log p)^2}{\log \log p}\right)$ via weakly ternary-balanced seeds, while Theorem 1.1 provides the lower bound $\Omega((\log p / \log \log p)^2)$. Even if the quadratic lower bound $\Theta((\log p)^2)$ in Question 5.1 holds, the paper leaves untouched whether the base-3 radix construction achieves the optimal asymptotic constant or whether another radix or non-radix construction can achieve a strictly smaller leading constant.

*In Lean:* Using `Filter.Tendsto` along `Filter.atTop` on the subtype of prime numbers in `ℕ`. With `m(p)` defined as the minimum size of a NUS subset of `ZMod p`, the question asks whether `Filter.Tendsto (fun p : Nat.Primes => (m p.val : ℝ) / (Real.log p.val)^2) Filter.atTop (nhds (1 / (2 * (Real.log 3)^2)))`.

### OP-254 · Asymptotic Glove Ratio for 3-Regular Graphs

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.17602, Sec. 4, Problem 2 — *Clean handshake sequences*

For an integer $d \ge 1$, let $\mathrm{Mgl}(d, n) = \max \{ \mathrm{gl}(G) : |V(G)| = n, G \text{ is } d\text{-regular} \}$ and define $\mathrm{Mgl}(d) = \limsup_{n \to \infty} \frac{\mathrm{Mgl}(d, n)}{n}$. Determine the exact value of $\mathrm{Mgl}(3)$, which is currently known only to lie in the range $[1/2, 4/5]$.

> It would be interesting to improve either the lower or upper bound on $\mathrm{Mgl}(d)$ for $d\geq 3$ . Although expander families or random $d$ -regular graphs may provide examples where $\mathrm{moc}(G)$ exceeds $n/2$ by a linear term, it appears to us that a better understanding of glove numbers in general would be required to obtain nontrivial estimates of $\mathrm{gl}(G)$ for these graphs. We conclude with the following open problem.

*In Lean:* Formalized using d-regular graphs in Mathlib (`SimpleGraph.IsRegularOfDegree`), taking the maximum over all d-regular graphs of size n of `gl G`, and computing the `Filter.limsup` of `Mgl(d, n) / n` as $n \to \infty$ along the natural numbers.

### OP-373 · Erdos-Gyarfas balanced coloring conjecture for r at least 6

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.24484, Sec. 1, Conjecture — *Erd\H{o}s-Gy\'arf\'as Balanced Five-Colorings*

For every integer $r \ge 6$, does there exist no balanced $r$-coloring of the complete graph $K_{r^2 + 1}$? That is, is it true that for every $r \ge 6$, every edge coloring $c : E(K_{r^2 + 1}) \to \{1, \dots, r\}$ contains a subset of $r+1$ vertices that misses at least one color?

> Conjecture (Erdős–Gyárfás). For every $r\geq 3$ there is no balanced $r$ -coloring of  $K_{r^{2}+1}$ .

*Why:* The conjecture was posed by Erdős and Gyárfás in 1999 and proved for $r = 3$ and $r = 4$. This paper proves the $r = 5$ case ($K_{26}$ has no balanced 5-coloring). All cases $r \ge 6$ remain open.

*In Lean:* Using Mathlib's `SimpleGraph` and `Sym2`, for each $r \ge 3$, define `Balanced {n : ℕ} (c : Sym2 (Fin n) → Fin r) : Prop := ∀ S : Finset (Fin n), S.card = r + 1 → ∀ k : Fin r, ∃ u v ∈ S, u ≠ v ∧ c s(u, v) = k`. The conjecture is `∀ r ≥ 6, ¬ ∃ c : Sym2 (Fin (r^2 + 1)) → Fin r, Balanced c`. For any fixed $r$, the statement is finite and in principle decidable, though SAT/SMT encodings are required in practice.

### OP-376 · Boundedness of finite Heesch numbers in the Euclidean plane

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.24281, Sec. 1, paragraph 1 — *The Heesch number in $\mathbb{E}^3$ is unbounded*

Does there exist an upper bound M in ℕ such that every planar shape T in ℝ² (a compact set equal to the closure of its interior) with a finite Heesch number satisfies H(T) ≤ M? Equivalently, are finite Heesch numbers in the Euclidean plane bounded above, or do there exist planar figures with arbitrarily large finite Heesch numbers?

> The (still open) question of whether the set of finite Heesch numbers is bounded above is referred to as Heesch’s problem.

*Why:* Heesch's problem in dimension 2 is the seminal problem left open; this paper resolves the question in all dimensions d >= 3 by establishing that Heesch numbers are unbounded there.

*In Lean:* In Mathlib, formalize in `EuclideanSpace ℝ (Fin 2)`. A shape is a compact subset `T : Set (EuclideanSpace ℝ (Fin 2))` with `closure (interior T) = T`. A copy of `T` is its image under an isometry `EuclideanGeometry.Isometry`. A k-corona configuration is a sequence of finite sets of copies with pairwise disjoint interiors satisfying boundary-contact with the previous layer and topological interior containment of earlier layers. The Heesch number is the supremum of valid corona counts. The problem asks whether there exists a uniform integer bound M such that every shape with finite Heesch number has Heesch number at most M. Small polyomino cases can be verified computationally via SAT encodings.

### OP-420 · Erdős-Rado Sunflower Conjecture for Bounded Set Sizes

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.26686, Sec. 5 — *Proof of the Erd\H{o}s-Szemer\'edi sunflower conjecture*

Let $k \ge 3$ be an integer. Does there exist a real constant $c_k > 1$ such that for every positive integer $r$, every family $\mathcal{F}$ of sets of size at most $r$ that does not contain a $k$-sunflower (that is, $k$ distinct sets whose pairwise intersections are all identical) satisfies $|\mathcal{F}| \le c_k^r$?

> More precisely, they conjectured that for any fixed $k$ , any collection of sets of size at most $r$ that does not contain a $k$ -sunflower has size at most $c_{k}^{r}$ for some constant $c_{k}>1$ .

*Why:* The Erdős-Rado sunflower conjecture is the premier open problem in the area; while the paper proves the Erdős-Szemerédi conjecture, it notes that the Erdős-Rado conjecture remains wide open, with the current record at $O(k \log r)^r$.

*In Lean:* In Lean 4 with Mathlib's `Finset`, using `IsSunflower F C` (which already exists in the KB): state that for any fixed integer $k \ge 3$, there exists a real constant $c > 1$ such that for all integers $r \ge 1$ and every finite family $\mathcal{F}$ of finite sets each of cardinality at most $r$, if $\mathcal{F}$ contains no subfamily of cardinality $k$ that is a sunflower with some core, then $\mathcal{F}.\mathrm{card} \le c^r$.

### OP-425 · Existence of skew Hadamard matrices at all orders divisible by 4

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.27175, Sec. 5.1, Problem 4 — *Recent progress in the construction of Hadamard matrices*

Does a skew Hadamard matrix exist at every order $4n$ for all positive integers $n$? That is, for every $n \ge 1$, does there exist a matrix $H \in \{\pm 1\}^{4n \times 4n}$ such that $H H^{\mathsf{T}} = 4n I_{4n}$ and $H + H^{\mathsf{T}} = 2 I_{4n}$?

> Paley’s matrices of order $q+1$ with $q\equiv 3\bmod 4$ are skew, and Seberry conjectured that skew Hadamard matrices exist at every order divisible by $4$ ; see [ 61 ] .

*In Lean:* Represent skew Hadamard matrices in Mathlib using `Matrix.IsHadamard (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ)` together with `H + Hᵀ = 2 • 1`. Small orders (e.g. n=1, n=2) are decidable by finite search (`decide`).

### OP-473 · Wide Partition Conjecture on Free Matroids

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.29291, Conjecture 1.2 — *Counting and constructing Latin tableaux*

Let $\lambda = (\lambda_1, \ldots, \lambda_\ell)$ be an integer partition. A subpartition of $\lambda$ is a partition $\mu \subseteq \lambda$ obtained by deleting rows of $\lambda$ (its parts are a sub-multiset of $\lambda$'s; not the containment $\mu_i \le \lambda_i$, which the source calls a lower subpartition). Dominance order $\mu \succeq \nu$ means $\sum_{j=1}^k \mu_j \ge \sum_{j=1}^k \nu_j$ for all $k \ge 1$, with $|\mu| = |\nu|$. A partition $\lambda$ is wide if every subpartition $\mu \subseteq \lambda$ dominates its conjugate $\mu'$, that is, $\mu \succeq \mu'$. A Latin tableau of shape $\lambda$ and type $\lambda'$ is a filling of the Young diagram of $\lambda$ with positive integers such that the $i$-th row contains each element of $\{1, 2, \ldots, \lambda_i\}$ exactly once and no column contains repeated elements. A partition is Latin if it admits a Latin tableau of shape $\lambda$ and type $\lambda'$. Is every wide partition Latin (so that a partition is Latin if and only if it is wide)?

> The wide partition conjecture for free matroids (Conjecture 1.2 ) states that a partition $\lambda$ is Latin if and only if it is wide.

*In Lean:* In Lean 4, a partition is represented as a Young diagram (`Mathlib.Combinatorics.Young.YoungDiagram`) or as a weakly decreasing list of positive integers. Conjugation is given by `YoungDiagram.transpose`, and dominance order by prefix sums of row lengths. A subpartition (the source's, for wideness) deletes rows: `ν.rowLens.Sublist μ.rowLens`, as in the knowledge base's `is_wide_partition`; the subdiagram `ν ≤ μ` is the source's lower subpartition, a different notion. A Latin tableau on `μ` is a filling `μ.cells → ℕ` where each row `i` is a permutation of `{1, ..., μ.rowLen i}` and each column has pairwise distinct entries. The predicate `IsWide (μ : YoungDiagram) : Prop` states that every subdiagram `ν ≤ μ` satisfies `ν ⪰ ν.transpose`. The conjecture is `∀ μ : YoungDiagram, IsWide μ ↔ ∃ T : LatinTableau μ, True`. For any concrete diagram, existence is decidable by `decide`.

### OP-477 · Finiteness of sporadic simplicial line arrangements in the real projective plane

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.28874, Sec. 3, after Corollary 3.2 — *A sporadic simplicial arrangement of $51$ lines*

Let a line arrangement in the real projective plane ℝP² be a finite collection A of distinct projective lines. An arrangement A is called simplicial if every connected component of the complement ℝP² \ ⋃_{L ∈ A} L is an open triangle (homeomorphic to an open disk with boundary formed by segments of three lines in A). An arrangement is irreducible if no single point is incident with all or all but one of its lines. Two infinite families of irreducible simplicial arrangements are classically known: R(1), formed by the 2m lines consisting of the m side lines and m symmetry axes of a regular m-gon in ℝ² (m ≥ 3); and R(2), formed by adjoining the line at infinity to an arrangement of R(1) for an even polygon (m = 2k, yielding 4k + 1 lines). An irreducible simplicial arrangement is called sporadic if it does not belong to R(1) ∪ R(2). Are there only finitely many sporadic irreducible simplicial arrangements of lines in ℝP², up to projective equivalence?

> The example does not settle whether there are only finitely many sporadic simplicial arrangements, or whether some larger uniform bound on their numbers of lines exists.

*Why:* A 1974 conjecture, reaffirmed in a 2019 paper on supersolvable simplicial arrangements, conjectured that every irreducible simplicial arrangement with more than 37 lines belongs to R(1) ∪ R(2), which would imply that sporadic simplicial arrangements are finite in number. The paper disproves the 37-line bound by constructing a sporadic simplicial arrangement with 51 lines possessing icosahedral symmetry. However, this construction leaves open whether the total number of sporadic simplicial line arrangements is finite, or whether an infinite family of sporadic arrangements exists.

*In Lean:* In Lean 4, a line arrangement in the real projective plane can be formalized as a `Finset (Projectivization ℝ (Fin 3 → ℝ))`. Simplicity can be captured combinatorially via Melchior's equality Δ(A) = 0, where Δ(A) = t₂ - 3 - ∑_{r ≥ 4} (r - 3)t_r and t_r is the count of points incident with exactly r lines of A, together with irreducibility (no point incident with at least |A| - 1 lines). The infinite families R(1) and R(2) can be defined by explicit linear equations. The finiteness question asks whether the set of projective equivalence classes of sporadic irreducible simplicial arrangements is finite.

### OP-146 · Asymptotic Deficit of k-Fold Sumsets in Finite Abelian Groups

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:2610.08629, Conjecture 5.1 — *Random Cayley sum hypergraphs and $k$-fold sumsets*

Let $k \ge 2$ be an integer. For a finite abelian group $\Gamma$ of order $n$, define the deficit $f_k(\Gamma)$ to be the maximum integer $m \ge 0$ such that every subset $B \subseteq \Gamma$ of size at least $n - m$ can be expressed as a $k$-fold sumset $kA = \{a_1 + \dots + a_k : a_i \in A\}$ for some subset $A \subseteq \Gamma$. If $\Gamma$ contains no non-trivial element whose order divides $k$, does there exist a constant $c_k > 0$ such that $f_k(\Gamma) = \widetilde{\Theta}(n^{1/k})$ as $n \to \infty$?

> For all integer $k\geq 2$ and a finite abelian group $\Gamma$ of size $n$ without a nontrivial element of order dividing $k$ , it holds that    $f_{k}(\Gamma)=\widetilde{\Theta}(n^{1/k}).$

*Why:* The paper proves that the maximum deficit satisfies $f_k(\Gamma) \le \widetilde{O}(n^{(2k-1)/(4k-3)})$ for all finite abelian groups, and $f_k(\Gamma) \ge \widetilde{\Omega}(n^{1/k})$ when $\Gamma$ has no non-trivial element of order dividing $k$. Because the number of representations of an element as a k-fold sum grows with $k$, the deficit exponent is conjectured to match the lower bound $1/k$.

*In Lean:* Let `G` be a `Fintype` with `AddCommGroup G`, and `k ≥ 2` a natural number. A subset `B : Finset G` is a k-fold sumset if there exists `A : Finset G` such that `B = k • A` in the sumset sense (the iterated sumset `A + ... + A` of k copies of `A`). The deficit `f_k(G)` is the maximum `m : ℕ` such that for every `B : Finset G` with `#B ≥ #G - m`, `B` is a k-fold sumset. The group condition that `G` has no non-trivial element of order dividing `k` can be phrased as `Function.Injective (fun x : G ↦ k • x)`. For any fixed finite abelian group `G` and fixed `k`, `f_k(G)` is computable by finite exhaustive search on sub-finsets.

### OP-288 · Infinite log-concavity of the longest increasing subsequence distribution

- **topic** combinatorics · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:2610.18235, Sec. 4, para. 3 — *On Chen's conjecture for the log-concavity of the longest increasing subsequence distribution*

Let $\mathfrak{S}_n$ be the symmetric group on $\{1, \dots, n\}$, and for $1 \le k \le n$, let $P_{n,k}$ count the number of permutations in $\mathfrak{S}_n$ whose longest increasing subsequence has length $k$, with $P_{n,k} = 0$ for $k \le 0$ and $k > n$. For a sequence $a = (a_k)_{k \in \mathbb{Z}}$, define the log-concavity operator $\mathcal{L}$ by $(\mathcal{L}a)_k = a_k^2 - a_{k-1} a_{k+1}$. The sequence $a$ is called infinitely log-concave if for every positive integer $m$, the $m$-th iterate $\mathcal{L}^m(a)$ is entrywise nonnegative. For every positive integer $n$, is the sequence $(P_{n,k})_{k=1}^n$ infinitely log-concave?

> To the best of our knowledge, these three conjectures remain open in general. Partial evidence is available: Bóna, Lackner and Sagan [ 6 , §§6.3–6.4] established infinite log-concavity for $n\leq 50$ and verified ordinary $q$ -log-convexity through that range.

*Why:* The paper establishes first-order log-concavity for large n, but leaves higher-order and infinite log-concavity completely open. The property is known to hold only for n <= 50.

*In Lean:* Define the non-linear operator on sequences `L (a : ℤ → ℝ) (k : ℤ) : ℝ := a k ^ 2 - a (k - 1) * a (k + 1)`. A sequence is infinitely log-concave if `∀ (m : ℕ) (k : ℤ), 0 ≤ (L^[m] a) k`. For any fixed n and any finite iteration depth m, the condition can be verified computationally via exact integer arithmetic using `decide`.

### OP-354 · Exact Communication Complexity of OR in Multiparty Private Simultaneous Messages

- **topic** communication · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21216, Section 1.1, below Theorem 1 — *On the Complexity of Symmetric Boolean Functions in Multiparty Private Simultaneous Messages*

What is the asymptotic communication complexity of the n-party OR function OR_n(x_1, ..., x_n) = ⋁_{i=1}^n x_i (where each party holds one input bit x_i) in a perfectly correct, support-private (or perfectly private) Private Simultaneous Messages protocol? Specifically, is C(OR_n) = Θ(n log n), or does there exist a protocol with communication complexity o(n log n)?

> For comparison, the known upper bound for $\mathsf{OR}/\and$ is $O(n\log n)$ [ 22 ] . Thus, settling the exact cost of securely computing $\mathsf{OR}$ remains open.

*In Lean:* In Lean 4, an n-party PSM protocol for a Boolean function f : (Fin n → Bool) → Bool consists of message alphabets M i, a finite randomness type R with a probability measure, encoding functions E i : Bool → R → M i, and a decoding function D : (Π i, M i) → Bool. Perfect correctness requires D(E(x, r)) = f(x) for all x and r. Support privacy requires that for all x, x' with f(x) = f(x'), the set of transcripts {E(x, r) : r ∈ R} equals {E(x', r) : r ∈ R}. Communication complexity C(f) is the minimum over valid protocols of max_{x, r} ∑_i ceil(log2 |M i|). The problem asks to determine whether C(OR_n) = Θ(n log n) or o(n log n). For small fixed n (e.g. n = 3, 4), minimal alphabet sizes can be decided via SAT encoding.

### OP-524 · Three-Round Communication Complexity of Bit Pointer Chasing on Thirteen Layers

- **topic** communication · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.32346, Sec. 2, p. 6 — *Settling Nondeterministic Communication Complexity of Graph Connectivity*

In the bit pointer chasing problem on permutations with $k$ layers, $\mathrm{bPC\text{-}Perm}_{n,k}$, Alice and Bob are given permutations $f_1, \dots, f_k : [n] \to [n]$ where Alice holds $f_i$ for odd $i$ and Bob holds $f_i$ for even $i$, together with a fixed starting vertex $v_0 \in [n]$. The parties must compute the parity of the final vertex $v_k = f_k(f_{k-1}(\cdots f_1(v_0)\cdots))$. For $k = 13$, does every 3-round randomized communication protocol solving $\mathrm{bPC\text{-}Perm}_{n,13}$ with error probability at most $1/3$ require $\Omega(n \log n)$ communication?

> The smallest hard instance that has not been ruled out is thus bPC-Permn,13. For more rounds and general k, to the best of our knowledge, it is unknown if Ω( n log n) communication lower bounds can be proved for any variant of pointer chasing, even for protocols with far fewer than √ k rounds.

*In Lean:* Define the bit pointer chasing function bPC-Perm on k layers of permutations of Fin n, where Alice and Bob alternate holding permutations and must output the parity of the k-th target vertex starting from v_0. Define 3-round two-party randomized protocols with error at most 1/3. The question asks whether the communication complexity for k = 13 layers in 3 rounds is Omega(n log n) or O(n log log n).

### OP-523 · Randomized Communication Complexity of Undirected Graph Connectivity

- **topic** communication · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.32346, Sec. 1, p. 1 — *Settling Nondeterministic Communication Complexity of Graph Connectivity*

In the two-party randomized communication model with public randomness, Alice and Bob receive edge sets $E_A, E_B \subseteq \binom{V}{2}$ of an undirected graph $G = (V, E_A \cup E_B)$ on $N$ vertices. For a fixed constant error probability $\varepsilon \in (0, 1/2)$ (such as $\varepsilon = 1/3$), does every randomized protocol deciding whether $G$ is connected require $\Omega(N \log N)$ communication, or does there exist a protocol with communication $o(N \log N)$ (or even $O(N)$)?

> Closing the gap between lower and upper bounds remains a major open problem for nondeterministic and randomized protocols, which has been highlighted for decades; see for example [BFS86, RS95, IKL +12, AEG+22, RR V26].

*In Lean:* Define two-player randomized communication protocols with shared randomness and error probability at most 1/3 for Boolean functions f : P(E) x P(E) -> {0, 1}. The graph connectivity predicate Conn_N(E_A, E_B) tests whether the undirected graph (Fin N, E_A ∪ E_B) is connected. The question asks whether there exists a constant c > 0 such that any randomized protocol deciding Conn_N with error at most 1/3 requires at least c * N * log N bits of communication for large N.

### OP-377 · Decidability of the planar monotile tiling problem

- **topic** computability · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.24281, Sec. 1, paragraph 4 — *The Heesch number in $\mathbb{E}^3$ is unbounded*

Is the tiling problem for a single prototile in the Euclidean plane algorithmically decidable? That is, does there exist an algorithm that, given any planar polygon with rational coordinates, decides whether congruent copies of the polygon can tile the Euclidean plane without gaps or overlaps?

> It is not known whether the tiling problem for a single figure in the plane is decidable.

*Why:* The paper highlights the connection between bounds on Heesch numbers and the algorithmic decidability of tiling for a single prototile.

*In Lean:* In Mathlib, planar polygons with rational vertices can be encoded as finite lists of pairs in `ℚ × ℚ`. The property that an encoded polygon tiles `ℝ²` by isometric copies is a predicate on polygons. The question asks whether this predicate is algorithmically decidable, i.e., computable in the sense of computability theory (`Computability.Partrec`).

### OP-219 · Dobbertin Recursion Conjecture for Maximum Balanced Nonlinearity

- **topic** cryptography · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.17897, Sec. 1, after (1) — *The Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116*

For each integer $m \ge 1$, let $NLB_m$ denote the maximum nonlinearity among all balanced Boolean functions from $\mathbb{F}_2^m$ to $\mathbb{F}_2$. Does the recursion $NLB_{2n} = 2^{2n-1} - 2^n + NLB_n$ hold for every integer $n \ge 5$?

> It has been conjectured by Dobbertin [ 8 ] that   $NLB_{2n}=2^{2n-1}-2^{n}+NLB_{n},$    which is still unsettled for $n\geq 4$ [ 17 ] .

*Why:* The paper proves the n=4 instance NLB_8 = 116, leaving the conjecture open for all n >= 5 (i.e., 2n >= 10).

*In Lean:* Define NLB(n) as the maximum of nl(f) over all balanced f : (Fin n -> ZMod 2) -> ZMod 2. State that for every integer n >= 4, NLB(2 * n) = 2^(2 * n - 1) - 2^n + NLB(n). The cases n = 1, 2, 3 were settled historically and n = 4 is settled by this paper (arXiv:2610.17897), leaving n >= 5 open. Small cases beyond n=4 are too large for brute force `decide` on the full function space 2^(2^10).

### OP-516 · Validity of Derivative Conjecture for Dimension Eight

- **topic** cryptography · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.32239, Thm 4.7; the paper does not ask it — *A counterexample to Tokareva's conjecture on sums of two bent functions*

Let n = 8. Is every balanced Boolean function f : F₂⁸ → F₂ of algebraic degree at most 3 with a nonzero period (that is, there exists a non-zero vector a ∈ F₂⁸ such that f(x + a) = f(x) for all x ∈ F₂⁸) expressible as the directional derivative D_v g(x) = g(x) + g(x + v) of some bent function g : F₂⁸ → F₂ along some nonzero direction v ∈ F₂⁸?

*Why:* Tokareva (2016, Conjecture 4.5) conjectured that every balanced Boolean function on F₂ⁿ (n even) of degree at most n/2 - 1 with a nonzero period is a derivative of a bent function. Theorem 4.7 disproves this for all even n ≥ 10 by using Shaporenko's reduction to lift counterexamples from dimension n - 2. For n = 8, however, n - 2 = 6, and on F₂⁶ Tokareva's bent-sum conjecture holds, so Shaporenko's reduction cannot yield counterexamples in dimension 8. The validity of Conjecture 4.5 for balanced cubics on F₂⁸ remains open.

*In Lean:* Represented on `(Fin 8 → ZMod 2) → ZMod 2`. A function `f` is balanced if `Finset.card (Finset.filter (fun x => f x = 1) Finset.univ) = 128`. It has a nonzero period if `∃ a ≠ 0, ∀ x, f (x + a) = f x`. Bentness of `g` is defined via its Walsh transform `∀ ω, |W_g(ω)| = 16`. Since all cubic Boolean functions in 8 variables are classified into finitely many affine equivalence classes, whether all balanced cubics with a nonzero period are derivatives of bent functions is a finite decidable problem.

### OP-218 · Nonlinearity Upper Bound for Balanced Even-Variable Boolean Functions

- **topic** cryptography · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.17897, Sec. 4, Open problem 4 — *The Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116*

Let $n \ge 4$ be an integer. Does every balanced Boolean function $f : \mathbb{F}_2^{2n} \to \mathbb{F}_2$ satisfy $nl(f) \le 2^{2n-1} - 2^{n-1} - 4$?

> Let $f\in B_{2n}$ be balanced. Do we have $nl(f)\leq 2^{2n-1}-2^{n-1}-4$ for any $n\geq 4$ ?

*Why:* The paper proves this bound for n = 4 (giving nl(f) <= 116), where it is tight. It poses the general bound for all n >= 4 as an explicit open problem.

*In Lean:* State as a universal property over natural numbers: for any n >= 4 and any balanced f : (Fin (2 * n) -> ZMod 2) -> ZMod 2, the nonlinearity nl(f) <= 2^(2*n - 1) - 2^(n - 1) - 4. Here balanced f means the preimage of 1 has cardinality 2^(2*n - 1), and nl(f) is the minimum over all affine functions g of the Hamming distance between f and g. Mathlib has `ZMod 2`, `Fin n -> ZMod 2`, and finite sets; affine functions can be defined as linear forms plus a constant.

### OP-497 · Hash function independence required for quadratic and fixed-offset probing

- **topic** data_structures · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.31363, Sec. 6 — *A Sharp Analysis of Fixed Offset Hash Tables*

Let $n$ be an integer table size and let $(r_0, \dots, r_{n-1})$ be a fixed offset permutation of $\mathbb{Z}/n\mathbb{Z}$ (such as quadratic probing offsets $r_i \equiv i^2 \pmod n$ or $r_i \equiv c_1 i + c_2 i^2 \pmod n$). What is the minimal independence degree $k \in \mathbb{N}$ required of a hash family $\mathcal{H} \subseteq \{h : U \to \mathbb{Z}/n\mathbb{Z}\}$ such that for every sequence of insertions at load factor $1-\epsilon$, the expected insertion time is $O(\epsilon^{-2})$ (or $O(\epsilon^{-1})$ for quadratic probing)? In particular, does 5-wise independence suffice for quadratic probing, or does there exist a 4-wise (or 5-wise) independent hash distribution under which the expected insertion time exceeds this bound?

> An interesting open problem is to determine the independence necessary to implement fixed offset or quadratic hashing that preserves the guarantees of this paper or [ 3 , 9 , 2 ] . It is known that 5-wise independence suffices for linear probing [ 12 ] , but 4-wise independence is in general not enough [ 13 ] .

*Why:* For linear probing, 5-wise independence is both necessary and sufficient for O(1) expected operation time (Pagh, Pagh, Ruzic 2009; Patrascu and Thorup 2016). Whether 5-wise independence (or any constant degree of independence) suffices to guarantee O(ε⁻²) insertion time for general fixed offset sequences or quadratic probing remains open.

*In Lean:* In Lean 4, a hash family is a probability distribution `μ : Measure (U → Fin n)` on hash functions. $k$-wise independence states that for any distinct $x_1, \ldots, x_k \in U$ and targets $y_1, \ldots, y_k \in \text{Fin } n$, the joint distribution of $(h(x_1), \ldots, h(x_k))$ is uniform on $(\text{Fin } n)^k$. The table state can be formalized as an array `Fin n → Option U` updated by probing $(h(x) + r_i) \pmod n$. The expected insertion time is the expectation under $\mu$ of the number of probes to insert the next key at load factor $1-\epsilon$. For small values of $n$ and finite key universes, whether 4-wise or 5-wise independence guarantees an expected probe bound can be verified computationally via `decide` on explicit small families.

### OP-198 · Exact Davenport Constant and Minimal Support for Three-Dimensional Boxes

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16562, Section 2, after Corollary 4 — *The Davenport constant of low-dimensional boxes*

Let $m \ge 2$ be an integer. Let $B_m = \llbracket-m,m\rrbracket^3 = \{ (x, y, z) \in \mathbb{Z}^3 : -m \le x, y, z \le m \}$. The Davenport constant $\mathsf{D}(B_m)$ is the maximum length of a minimal zero-sum sequence over $B_m$, and $\mathsf{D}^{(4)}(B_m)$ is the maximum length of a minimal zero-sum sequence over $B_m$ with support of size 4. Is it true that for every integer $m \ge 2$, $\mathsf{D}(B_m) = \mathsf{D}^{(4)}(B_m) = 16m^3 - 16m^2 + 10m - 2$ when $m$ is odd, and $\mathsf{D}(B_m) = \mathsf{D}^{(4)}(B_m) = 16m^3 - 16m^2 + 8m - 1$ when $m$ is even, and that the extremal minimal zero-sum sequences are essentially unique up to the symmetries of the cube $[-m, m]^3$?

> As in the two-dimensional case, we conjecture that these constructions are the longest possible ones (i.e. their length is equal to $\mathsf{D}(\llbracket-m,m\rrbracket^{3})$ ), and that they are essentially unique up to symmetries and reordering of terms.

*In Lean:* In Lean 4, define minimal zero-sum sequences over `Fin 3 → ℤ` and restricted Davenport constants `davenportConstSupport X k` for support size `k`. Define the candidate sequences $T(m)$ explicitly: for odd $m$, $T(m)$ has distinct elements $(-m, -m, -m)$, $(-m, m-1, m)$, $(m, -m, m-2)$, and $(m-1, m, -m)$ with multiplicities $4m^3-8m^2+5m-2$, $4m^3-2m^2+2m$, $4m^3-2m^2+m$, and $4m^3-4m^2+2m$. For even $m$, $T(m)$ uses $(-m, -m, -m)$, $(-m, m-1, m)$, $(m, 1-m, m-1)$, and $(m-1, m, -m)$ with multiplicities $4m^3-6m^2+4m-1$, $4m^3-4m^2+2m$, $4m^3-2m^2+m$, and $4m^3-4m^2+m$. For small values $m = 2, 3$, the claim is decidable by bounded exhaustive computation.

### OP-263 · Comparison of Nonnegative and Mixed Extremal Postage Stamp Bases for Higher Cardinality

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.19470, Sec. 1, lines 183-189 — *Positivity and negativity for $h$-bases for $n$*

Let $h, k$ be positive integers with $k \ge 3$. Let $n_h(A) = \max \{n \in \mathbb{N} : [0, n] \subseteq hA\}$ for any finite set $A \subset \mathbb{Z}$ containing 0 in its $h$-fold sumset $hA$. Let $n_h(k) = \max \{n_h(A) : A \subset \mathbb{N}_0, |A| = k+1\}$ and $n^\flat_h(k) = \max \{n_h(A) : A \subset \mathbb{Z}, |A| = k+1, \min(A) < 0\}$. How does $n^\flat_h(k)$ compare to $n_h(k)$ for $k \ge 3$; in particular, is $n^\flat_h(k) \le n_h(k)$ for all $h \ge 1$ and $k \ge 3$, and for which pairs $(h, k)$ does equality hold?

> Nathanson [ 2 ] asked how the extremal problem changes if we consider sets that include at least one negative integer, that is, how does the extremal function   $n^{\flat}_{h}(k)=\max\left\{n_{h}(A):A\in\binom{\mathbf{Z}}{k+1}\setminus\binom{\mathbf{N}_{0}}{k+1}\right\}$    compare with the extremal function $n_{h}(k)$ ?

*In Lean:* Define `sumset (h : ℕ) (A : Finset ℤ) : Finset ℤ` as the image under sum of `Sym A h`. Define `n_h (h : ℕ) (A : Finset ℤ) : ℕ` as the maximum `n` such that `Finset.Icc 0 n ⊆ sumset h A`. Define `n_h_pos (h k : ℕ)` as the supremum over subsets of `ℕ` of cardinality `k+1`, and `n_h_flat (h k : ℕ)` as the supremum over subsets of `ℤ` of cardinality `k+1` containing at least one negative integer. Small cases (such as k=3, h=2,3) can be checked computationally using bounded search.

### OP-328 · Generalized Erdős–Ginzburg–Ziv Constant for Prime-Power Abelian Groups of Rank at Least Four

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21577, Conjecture 1.1 — *Generalized Erd\H{o}s--Ginzburg--Ziv Constants for finite abelian groups of rank three*

Let $r \ge 4$ be an integer and let $q$ be a prime power. For every integer $k \ge r$, does the generalized Erdős–Ginzburg–Ziv constant $s_{kq}(C_q^r)$ of the elementary abelian group $C_q^r = (\mathbb{Z}/q\mathbb{Z})^r$ satisfy $s_{kq}(C_q^r) = (k + r)q - r$? That is, does every sequence over $(\mathbb{Z}/q\mathbb{Z})^r$ of length $(k + r)q - r$ contain a zero-sum subsequence of length $kq$?

> Conjecture 1.1. Let q be a prime power, then skq(Cr q ) = ( k + r)q − r holds for k ≥ r.

*Why:* While settled for rank r = 1, 2, and now r = 3 (by the paper under review), the conjecture remains open for all ranks r ≥ 4.

*In Lean:* Define for a finite abelian group `G` the constant `s_{k * exp G}(G)` as the minimal `ℓ : ℕ` such that every multiset of elements of `G` of size `ℓ` has a submultiset of size `k * exp G` summing to zero. In Lean 4, this uses `AddCommGroup`, `Fintype`, and `Multiset`. State the conjecture for `G = (Fin r → ZMod q)` where `q = p^m` with `p` prime, asserting `s (k * q) (Fin r → ZMod q) = (k + r) * q - r` for all `k ≥ r`. For fixed small parameters (e.g., r = 4, q = 2, k = 4), the statement is decidable by exhaustive finite search or SAT encodings.

### OP-329 · Critical Multiplier for the Generalized Erdős–Ginzburg–Ziv Constant

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21577, Sec. 1, lines 60-63 — *Generalized Erd\H{o}s--Ginzburg--Ziv Constants for finite abelian groups of rank three*

Let $G$ be a finite abelian group with exponent $\exp(G) = n$, and let $\mathsf{D}(G)$ be the Davenport constant of $G$. Let $\ell(G)$ be the smallest integer $t$ such that $s_{kn}(G) = kn + \mathsf{D}(G) - 1$ holds for every integer $k \ge t$. Is it true that $\ell(G) = \lceil \mathsf{D}(G) / n \rceil$ for every finite abelian group $G$?

> Recently, Gao, Han, Peng and Sun ([ 6], Conjecture 4.7) conjectured that ℓ(G) = ⌈ D(G) n ⌉, for any finite abelian group G with exp(G) = n.

*Why:* It is known that D(G)/n ≤ ℓ(G) ≤ |G|/n. Determining whether the lower ceiling bound always holds is a major open problem in zero-sum theory cited in the paper.

*In Lean:* In Lean 4, define the Davenport constant `D(G)` as the least length `t` such that every multiset over `G` of size `t` has a nonempty zero-sum submultiset. Define `ℓ(G)` as the minimal integer `t` such that `∀ k ≥ t, s_{k * exp G}(G) = k * exp G + D(G) - 1`. The statement is `ℓ(G) = Nat.ceil (D(G) / exp G)`. All quantities are defined for any finite abelian group in Mathlib, and finite instances can be checked by finite search.

### OP-348 · Minimality of g-adic Asymptotic Bases for Partitions with g at Most h

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23152, Problem 2 — *Minimal asymptotic \(g\)-adic bases from arbitrary partitions*

Let $g, h$ be integers with $2 \leq g \leq h$. For any nonempty subset $W \subseteq \mathbb{N}$, define $A_g(W) = \{\sum_{f \in F} a_f g^f : F \subseteq W \text{ finite nonempty}, 1 \leq a_f \leq g - 1\}$. Given a partition $\mathbb{N} = W_1 \sqcup \cdots \sqcup W_h$ into $h$ infinite pairwise disjoint sets, let $A = \bigcup_{i=1}^h A_g(W_i)$. Under the product probability measure on partitions $\mathbb{N} \to \{1, \dots, h\}$ where each natural number is assigned independently and uniformly at random to one of the $h$ parts with probability $1/h$, is $A$ almost surely a minimal asymptotic basis of order $h$?

> Characterize the partition $\mathbb{N}=W_{1}\sqcup\cdots\sqcup W_{h}$ such that $A=\bigcup_{i=1}^{h}A_{g}(W_{i})$ is a minimal asymptotic basis of order $h$ . Is $A$ minimal for “almost all" partitions?

*Why:* Theorem 1.1 settles Problem 2 affirmatively for all infinite partitions when g > h. The question remains open when 2 ≤ g ≤ h, where counterexamples exist for specific partitions and the almost-sure behavior is unknown.

*In Lean:* Can be formalized in Lean using Mathlib's `ProbabilityTheory` and discrete product probability measure spaces on `ℕ → Fin h`. The set `A_g(W)` can be defined via `Finset.sum` of digits. Minimality requires showing that for almost every partition, the sumset `h • A` contains all large integers while removing any element creates an infinite defect.

### OP-199 · Existence of Asymptotic Davenport Ratio for High-Dimensional Boxes

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.16562, Section 2, after Theorem 5 — *The Davenport constant of low-dimensional boxes*

For integers $d \ge 1$ and $m \ge 1$, let $B_{m,d} = \llbracket-m,m\rrbracket^d = \{ x \in \mathbb{Z}^d : \forall i, |x_i| \le m \}$, and let $\mathsf{D}^{(d+1)}(B_{m,d})$ denote the maximum length of a minimal zero-sum sequence over $B_{m,d}$ having a support of size $d+1$. For every integer $d \ge 4$, does the sequence of ratios $\frac{\mathsf{D}^{(d+1)}(B_{m,d})}{m^d}$ converge to a finite real limit as $m \to \infty$?

> It appears tempting to conjecture that for every integer $d\geq 1$ , the ratio $\mathsf{D}^{(d+1)}(\llbracket-m,m\rrbracket^{d})/m^{d}$ has a limit when $m$ tends to infinity. This is clear when $d=1$ , and it follows from Theorems 1 and 5 when $d\in\{2,3\}$ . However, this problem remains open when $d\geq 4$ .

*In Lean:* Can be stated in Lean using `Filter.Tendsto (fun m : ℕ => (davenportConstSupport (box m d) (d + 1) : ℝ) / (m : ℝ)^d) Filter.atTop (nhds L)` for some `L : ℝ`. Requires defining $\mathsf{D}^{(k)}$ over `Fin d → ℤ` as the supremum of `Multiset.card s` over minimal zero-sum multisets `s` with `s.toFinset.card = k`. This is an asymptotic statement, not decidable by finite computation.

### OP-152 · Polynomial upper bound for square-difference-free sets

- **topic** elementary_number_theory · **origin** proposed · **tractability** 1/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.07765, Theorem 1.3; the paper does not ask it — *A new bound for the Furstenberg--Sárközy theorem using the van der Corput property*

Does there exist an absolute constant $\epsilon > 0$ and a constant $C > 0$ such that for every positive integer $N$, every subset $A \subseteq \{1, \dots, N\}$ satisfying $(A - A) \cap \{n^2 : n \in \mathbb{N}_{\ge 1}\} = \emptyset$ has cardinality $|A| \le C N^{1 - \epsilon}$?

*Why:* The paper proves the upper bound $|A| \ll N \exp(-c \sqrt{\log N \log \log N})$ for sets without square differences using a quantitative van der Corput method with signed coefficients. It also proves in Theorem 1.3 that any van der Corput witness trigonometric polynomial $P(\theta) = a_0 + \sum_{n \le \sqrt{N}} a_n \cos(2\pi n^2 \theta)$ with $P \ge 0$ and $P(0) = 1$ must have constant coefficient $a_0 \ge \exp(-C \sqrt{\log N \log \log N})$, demonstrating that this method cannot yield a polynomial power-saving bound $N^{1-\epsilon}$. Meanwhile, the best known lower-bound constructions give subsets of size $\gg N^{0.752796...}$. Whether square-difference-free sets satisfy a polynomial upper bound $|A| \ll N^{1-\epsilon}$ remains wide open and is beyond the reach of both the van der Corput method and existing density-increment techniques.

*In Lean:* In Lean 4, this question can be formalized using Mathlib's `Finset ℕ`. A set $A \subseteq \{1, \dots, N\}$ is square-difference-free if `∀ x y ∈ A, x ≠ y → ¬ ∃ n : ℕ, n > 0 ∧ x - y = n ^ 2`. The question asks: `∃ ε > 0, ∃ C > 0, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, SquareDifferenceFree A → (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 - ε)`. All concepts (finsets, integer squares, real exponents) exist in Mathlib. For small fixed $N$, the maximum size of a square-difference-free subset is computable via `decide`.

### OP-271 · Three-Colour Partition Regularity of Pythagorean Triples

- **topic** elementary_number_theory · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.20311, Sec. 1.1, paragraph 2 — *Quantitative lower bound for Pythagorean pairs in boxes of prime powers*

Does every 3-colouring of the positive integers contain a monochromatic Pythagorean triple, that is, three positive integers x, y, z of the same colour satisfying x^2 + y^2 = z^2? Equivalently, does there exist an integer M such that every 3-colouring of {1, 2, ..., M} contains a monochromatic Pythagorean triple?

> Thus the two-colour question for finite initial intervals has been resolved; the analogous problem for three or more colours is still open.

*In Lean:* Stated in Lean 4 as `∀ (c : ℕ → Fin 3), ∃ x y z : ℕ, x > 0 ∧ y > 0 ∧ z > 0 ∧ c x = c y ∧ c y = c z ∧ x^2 + y^2 = z^2`. The finite version for a given upper bound M can be framed as `∀ (c : Fin M → Fin 3), ∃ x y z : Fin M, c x = c y ∧ c y = c z ∧ (x.val + 1)^2 + (y.val + 1)^2 = (z.val + 1)^2`, which is decidable by computation (`decide`) for small M.

### OP-335 · The Lonely Runner Conjecture

- **topic** elementary_number_theory · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.23790, Sec. 1, line 135 — *Near optimal gap in the Lonely Runner Conjecture*

Let $n \ge 1$ be an integer, and let $V \subset \mathbb{N}$ be a set of $n$ distinct positive integers. Is it true that $\mathrm{ML}(V) = \max_{t \in \mathbb{R}/\mathbb{Z}} \min_{v \in V} \|v t\| \ge \frac{1}{n+1}$, where $\|x\| = \mathrm{dist}(x, \mathbb{Z})$ denotes the distance from $x$ to the nearest integer?

> Its name Lonely Runner Conjecture comes from a reformulation by Goddyn [ BGG+98 ] as follows: $n+1$ runners move around a circle of unit length at distinct constant speeds, starting at the same point. The conjecture asserts that each runner is, at some time, at distance at least $1/(n+1)$ from every other runner.

*In Lean:* In Lean 4, can be formulated using real numbers or `UnitAddCircle` (`AddCircle (1 : ℝ)`): for any finite set `V : Finset ℕ` with `∀ v ∈ V, 0 < v`, there exists `t : ℝ` such that `∀ v ∈ V, (1 : ℝ) / (V.card + 1) ≤ |v * t - round (v * t)|`. Equivalently, using the distance on `UnitAddCircle`. Small cases n ≤ 6 are known theorems; n = 7 is open.

### OP-521 · Erdős Distinct Subset Sums Conjecture

- **topic** elementary_number_theory · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.32580, Sec. 1, lines 90-92 — *New approaches to the Erd\H{o}s Distinct Subset Sums Problem*

Does there exist an absolute constant $c > 0$ such that for every positive integer $n$ and every set $A \subset \mathbb{Z}^+$ of $n$ positive integers with distinct subset sums, the maximum element satisfies $\max A \ge c \cdot 2^n$?

> In particular, Erdős asked whether there exists an absolute constant $c>0$ such that  $a_{n}\geq c2^{n}$ and offered $500\$$ for proving or disproving [ 6 ] , which was claimed to be disproved by GPT-6 Astra in $2026$ .

*In Lean:* In Lean 4, a finite set `A : Finset ℕ` has distinct subset sums if `∀ s t : Finset ℕ, s ⊆ A → t ⊆ A → s.sum id = t.sum id → s = t`. The conjecture is stated as: `∃ c : ℝ, c > 0 ∧ ∀ n : ℕ, ∀ A : Finset ℕ, A.card = n → (∀ x ∈ A, 0 < x) → (∀ s t : Finset ℕ, s ⊆ A → t ⊆ A → s.sum id = t.sum id → s = t) → (c * (2 : ℝ)^n ≤ (A.max.getD 0 : ℝ))`. Small cases can be checked by computational search.

### OP-35 · Query Complexity of Tarski Fixed Points on the Grid

- **topic** equilibria · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:1909.03210 — *Tarski's Theorem, Supermodular Games, and the Complexity of Equilibria*

For $n,k\ge1$, let $L=[n]^k$ with the componentwise partial order, where $[n]=\{1,\dots,n\}$. TARSKI$(n,k)$ is the problem: given oracle access to a monotone map $f:L\to L$ ($x\le y\Rightarrow f(x)\le f(y)$), find some $x$ with $f(x)=x$. One exists by Tarski's theorem. Let $Q(n,k)$ be the deterministic query complexity (worst-case number of oracle calls). Questions: (a) is $Q(n,k)=O(\log^2 n)$ for every fixed $k$? In particular, is $Q(n,5)=O(\log^2 n)$? (b) Is $Q(n,k)\le \mathrm{poly}(k,\log n)$, i.e., with an exponent of $\log n$ independent of $k$? (c) In the white-box model, where $f$ is given by a Boolean circuit, can a fixed point be found in polynomial time?

*Why:* Tarski fixed points capture equilibria of supermodular games and several stochastic game problems, and lie in PLS ∩ PPAD. Known bounds: $Q(n,k)=\Theta(\log^2 n)$ for $k=2,3,4$. The $k=4$ case and the bound $O(\log^{\lceil (k-1)/3\rceil+1} n)$ for general $k$ are from 'The Mystery Deepens: On the Query Complexity of Tarski Fixed Points' (arXiv:2604.00268). The earlier $O(\log^{\lceil (k+1)/2\rceil}n)$ is from 'A faster algorithm for finding Tarski fixed points' (arXiv:2010.02618) and successors. The best lower bound is $\Omega(k\log^2 n/\log k)$, even for randomized algorithms ('Tarski Lower Bounds from Multi-Dimensional Herringbones', arXiv:2502.16679). Whether the complexity grows with dimension at all beyond the $k$ factor is open; the field calls this a mystery.

*In Lean:* Mathlib has `Monotone`, `Fin n`, the pi order on `Fin k → Fin n`, and `OrderHom.lfp` for complete lattices, so existence is free. Query complexity needs adaptive decision trees whose nodes query f at a point and branch on the answer (in `Fin k → Fin n`). Define `Q n k = min depth` of a tree that is correct for all monotone f. Lower bounds are adversary arguments, and upper bounds are explicit trees. A concrete Lean target is a small instance, e.g. an exact value of Q for tiny n,k by exhaustive search, or a formal proof of the k=2 Θ(log² n) bound.

### OP-76 · Polynomial-Time Approximate Nash Equilibria in Bimatrix Games with Error Below 0.3

- **topic** equilibria · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.05317, Sec. 6, paragraph 3 — *A Simple Algorithm Breaking the 1/3 Barrier for Approximate Nash Equilibria in Bimatrix Games*

Let A, B ∈ [0, 1]^{m × n} be rational payoff matrices for a two-player normal-form game. A mixed strategy profile (x, y) ∈ Δ_m × Δ_n is an ε-approximate Nash equilibrium if for all pure strategies i ∈ {1, ..., m}, e_iᵀ A y - xᵀ A y ≤ ε, and for all pure strategies j ∈ {1, ..., n}, xᵀ B e_j - xᵀ B y ≤ ε. Does there exist an absolute constant c < 0.3 and a deterministic or randomized algorithm that, given any such game and any rational δ > 0, outputs a (c + δ)-approximate Nash equilibrium in time polynomial in the game's bit length and 1/δ?

> An open problem is a polynomial-time $(c+\delta)$ -approximation algorithm for bimatrix games with a constant $c 0$ . We explored this target with Codex, but prolonged work did not produce a certified bound: the growing complexity of the proof became the main obstacle.

*Why:* The paper achieves an approximation guarantee of ~0.30954 + δ, breaking the longstanding 1/3 barrier. In Section 6, the authors explicitly identify breaking 0.3 (a constant c < 0.3, typeset as 'c 0' in the text conversion) as the immediate open frontier where proof complexity became the main barrier.

*In Lean:* Mixed strategies are points in the standard simplex `StdSimplex ℝ (Fin m)` and `StdSimplex ℝ (Fin n)`. A bimatrix game is given by payoff matrices `A B : Matrix (Fin m) (Fin n) ℝ` with entries in `[0, 1]`. The regret for player 1 is `(⨆ i, (A *ᵥ y) i) - x ⬝ᵥ (A *ᵥ y)` and similarly for player 2. An ε-NE requires both regrets to be at most ε. Polynomial-time solvability can be formalized via computability on Turing machines or arithmetic circuits over ℚ.

### OP-92 · Linear Dimension Dependence of Fictitious Play Convergence Rates Without Ties

- **topic** equilibria · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.08768, Remark 1.4; the paper does not ask it — *Arbitrarily Slow Polynomial Convergence of Fictitious Play*

Let n ≥ 2 be an integer. For an n x n payoff matrix A of a two-player zero-sum game, consider simultaneous fictitious play where after an initial move, every subsequent best response for each player is unique. Does there exist a constant c > 0 such that for arbitrarily large n, there exists an n x n matrix A and an initial action with unique subsequent best responses along the trajectory such that the duality gap satisfies Gap_A(x_t/t, y_t/t) = Ω(t^{-c/n}) as t → ∞?

*Why:* The paper constructs games of dimension n_k = (k+1)^2 - 5 with convergence rate Theta(t^{-1/k}), which gives an exponent of order Theta(1/sqrt(n)) in terms of the number of actions n. On the other hand, the classic upper bound of Shapiro (1958) establishes that the duality gap on any n x n matrix decays as O(t^{-1/(2n-2)}), i.e., with rate exponent at least 1/(2n-2). While an adversarial tie-breaking rule can achieve rate Theta(t^{-1/n}) on the n x n identity matrix (as shown in 2014), it remains open whether this linear dimension dependence Theta(1/n) in the rate exponent can be achieved with unique best responses (or any fixed tie-breaking rule), or whether the Theta(1/sqrt(n)) scaling achieved by the recursive clock construction is optimal.

*In Lean:* Can be formalized in Lean using Mathlib's linear algebra and real analysis. A two-player zero-sum game is given by a matrix A : Matrix (Fin n) (Fin n) ℝ. Simultaneous fictitious play is defined as sequences x, y : ℕ → Fin n → ℕ of action counts where x(t+1) = x(t) + e_{i_t} and y(t+1) = y(t) + e_{j_t} with i_t ∈ argmax (A y(t)) and j_t ∈ argmin (Aᵀ x(t)). Uniqueness of best responses means these argmax/argmin sets are singletons for all t ≥ 1. The duality gap is max_i (A (y_t/t))_i - min_j (Aᵀ (x_t/t))_j. Asymptotic bounds can be stated using Lean's Asymptotics.IsBigO or explicit quantifier formulation. Small finite horizons are decidable by exact rational arithmetic.

### OP-386 · Optimal polynomial-time approximation threshold for symmetric bimatrix games

- **topic** equilibria · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.25524, Sec. 8 — *Breaking the 1/3 Barrier for Approximate Nash Equilibria in Symmetric Bimatrix Games*

Let ε_sym* be the infimum of all ε ∈ (0, 1) such that there exists a polynomial-time algorithm that, given any symmetric bimatrix game (A, Aᵀ) with payoff matrix A ∈ [0, 1]^{n × n}, computes a mixed strategy p ∈ Δ_n satisfying Reg(p) = max_{i ∈ [n]} e_iᵀ A p - pᵀ A p ≤ ε. What is the value of ε_sym*? Specifically, does ε_sym* = 0 (admitting a PTAS), or is ε_sym* strictly positive, and does it match 1 - 1/√2?

> Understanding the hardness of computing approximate symmetric Nash equilibria and determining the optimal polynomial-time approximation threshold for this class also remain important open problems.

*Why:* The paper achieves a limiting factor 1 - 1/√2 ≈ 0.29289 for symmetric bimatrix games, breaking the 1/3 barrier, but leaves open what the best possible polynomial-time approximation guarantee is and whether there is a matching PPAD-hardness threshold.

*In Lean:* Let A : Matrix (Fin n) (Fin n) ℝ with entries in [0, 1]. For p in StdSimplex ℝ (Fin n), Reg(p) = (Finset.univ.sup (fun i => (A *ᵥ p) i)) - p ⬝ᵥ (A *ᵥ p). The question is whether there exists a polynomial-time algorithm computing p with Reg(p) < 1 - 1/Real.sqrt 2, or if computing an ε-approximate symmetric Nash equilibrium is PPAD-hard for some ε > 0.

### OP-36 · Are Simple Stochastic Games Solvable in Polynomial Time?

- **topic** equilibria · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** The Complexity of Stochastic Games (Information and Computation 96(2), 1992) — *The Complexity of Stochastic Games*

A simple stochastic game (SSG) is a finite directed graph whose vertices are partitioned into MAX, MIN and AVERAGE vertices, plus two sink vertices, $0$-sink and $1$-sink. Every non-sink vertex has two out-edges. A token moves from a start vertex. MAX (resp. MIN) chooses the successor at MAX (resp. MIN) vertices, and at AVERAGE vertices the successor is chosen uniformly at random. MAX wins if the token reaches the $1$-sink. The value $v(u)$ is the probability that MAX wins from $u$ under optimal play. It exists, and positional (memoryless deterministic) optimal strategies exist. Question: is there a polynomial-time algorithm that, given an SSG and a vertex $u$, decides whether $v(u)>1/2$ (equivalently, computes all values exactly as rationals)?

*Why:* This is a famous problem in NP ∩ coNP that is not known to be in P. Parity, mean-payoff and discounted games all reduce to it in polynomial time. The best algorithms are randomized subexponential ($2^{O(\sqrt n)}$) or fixed-parameter in the number of AVERAGE vertices. Strategy-improvement methods have exponential lower bounds. Stopping SSGs lie in UEOPL ('Unique End of Potential Line', arXiv:1811.03841). 'Reducing Stochastic Games to Semidefinite Programming' (arXiv:2411.09646) gives a polynomial reduction to SDP feasibility, but SDP feasibility is not known to be in P.

*In Lean:* Define the game graph as a structure with `Fin N` vertices, a type tag, and two successors. Values can be defined as the least fixed point of the Bellman operator on `Fin N → ℝ` (using `OrderHom.lfp` on the unit cube), avoiding probability spaces. Stating 'in P' needs Mathlib's `Turing.TM2ComputableInPolyTime` on an encoding. Realistic Lean work is supporting lemmas, e.g. positional determinacy, values being rationals of polynomial bit size, or NP ∩ coNP membership.

### OP-37 · Are Parity Games Solvable in Polynomial Time?

- **topic** equilibria · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** Deciding Parity Games in Quasipolynomial Time (STOC 2017) — *Deciding Parity Games in Quasipolynomial Time*

A parity game is a finite directed graph $G=(V,E)$ where every vertex has at least one successor. $V=V_0\sqcup V_1$ is partitioned between players Even and Odd, and there is a priority function $p:V\to\{0,\dots,d\}$. From a start vertex, the owner of the current vertex picks a successor, forever. The resulting infinite play is won by Even iff $\max\{p(v): v \text{ occurs infinitely often}\}$ is even. Parity games are positionally determined. Question: is there an algorithm that, given $(G,p)$ and a vertex $v$, decides which player has a winning strategy from $v$ in time polynomial in $|V|+|E|$ (with $d\le|V|$)?

*Why:* This is the central open problem of infinite-duration games and the algorithmic core of μ-calculus model checking and LTL synthesis. It is in NP ∩ coNP and UP ∩ coUP. Since 2017 there have been quasi-polynomial algorithms ($n^{O(\log d)}$), e.g. 'An Ordered Approach to Solving Parity Games in Quasi Polynomial Time and Quasi Linear Space' (arXiv:1703.01296). 'Universal trees grow inside separating automata: Quasi-polynomial lower bounds for parity games' (arXiv:1807.10546) shows that every separating-automaton approach is inherently quasi-polynomial. A November 2025 preprint (arXiv:2511.03752) claims a polynomial algorithm, but it has not been validated by the community.

*In Lean:* Define the arena as `Fin N` vertices with `owner : Fin N → Bool`, a successor relation with nonemptiness, and `prio : Fin N → ℕ`. Use positional strategies as functions, and define the winning condition on plays (`ℕ → Fin N`) via the max priority seen infinitely often (`Filter.atTop`/`Nat.frequently`). Positional determinacy is a substantial but feasible Lean project. 'In P' again needs `Turing.TM2ComputableInPolyTime`. A useful sanity target is a Lean-checked counterexample family for a specific claimed algorithm (e.g. checking the claim in arXiv:2511.03752 on small games).

### OP-77 · Existence of a Polynomial-Time Approximation Scheme for Bimatrix Games

- **topic** equilibria · **origin** proposed · **tractability** 1/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.05317, Sec. 1, paragraph 2; the paper does not ask it — *A Simple Algorithm Breaking the 1/3 Barrier for Approximate Nash Equilibria in Bimatrix Games*

Does there exist a polynomial-time approximation scheme (PTAS) for Nash equilibria in bimatrix games? That is, for every fixed rational constant ε > 0, does there exist an algorithm that, given any two-player game with payoff matrices A, B ∈ [0, 1]^{m × n} with rational entries, computes an ε-approximate Nash equilibrium (x, y) ∈ Δ_m × Δ_n in time polynomial in the encoding size of (A, B)?

*Why:* The paper improves the best known polynomial-time approximation guarantee from 1/3 to 0.30954. A fundamental open question in algorithmic game theory mentioned in Section 1 is determining the infimum error achievable in polynomial time: does there exist a polynomial-time approximation scheme (PTAS) for approximate Nash equilibria in bimatrix games, or is there an absolute inapproximability lower bound ε₀ > 0 for polynomial-time algorithms?

*In Lean:* In Lean, define the two-player normal form game with payoff matrices in `Matrix (Fin m) (Fin n) ℚ` with values in `[0, 1]`. State the existence of a family of algorithms parameterized by rational `ε > 0`, each running in time bounded by a polynomial in the bit size of the input matrices, that outputs an ε-approximate Nash equilibrium in `StdSimplex ℚ (Fin m) × StdSimplex ℚ (Fin n)`.

### OP-238 · Universal approximation factor for weighted maximin share of chores

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.15520, Sec. 6 — *Improving the Bounds on Approximating Weighted Maximin Share for Chores*

Consider the fair allocation of indivisible chores among agents with arbitrary positive weights and additive nonnegative costs. Let $\mathcal{N} = \{1, \dots, n\}$ be the set of agents with weights $w_i > 0$ satisfying $\sum_{i \in \mathcal{N}} w_i = 1$, and let $\mathcal{M} = \{1, \dots, m\}$ be a set of indivisible chores with additive cost functions $v_i : 2^\mathcal{M} \to \mathbb{R}_{\geq 0}$. The weighted maximin share of agent $i$ is defined by $\mu_i = w_i \min_{(A_1,\dots,A_n)} \max_{j \in \mathcal{N}} \frac{v_i(A_j)}{w_j}$, where the minimum is over all partitions of $\mathcal{M}$ into $n$ bundles. An allocation $A = (A_1, \dots, A_n)$ is $\alpha$-WMMS if $v_i(A_i) \leq \alpha \mu_i$ for all $i \in \mathcal{N}$. Let $\Gamma = \sup_I \min_A \max_{i \in \mathcal{N}} \frac{v_i(A_i)}{\mu_i}$ be the optimal universal WMMS approximation factor. What is the exact value of $\Gamma$, and can the gap $[e, 4.124234528]$ be narrowed?

> Closing the remaining gap is the main open problem, and our analysis indicates where progress might come from.

*In Lean:* In Lean 4, define an instance using a finite type of agents `α` with `[Fintype α]`, a finite type of chores `β` with `[Fintype β]`, positive weights `w : α → ℝ` with `∑ i, w i = 1`, and additive costs `v : α → β → ℝ` with `0 ≤ v i h`. A complete allocation is a function `A : β → α`. Agent `i`'s WMMS is `μ i = w i * ⨅ (P : β → α), ⨆ j, (∑ h, if P h = j then v i h else 0) / w j`. An allocation is α-WMMS if `∀ i, ∑ h, if A h = i then v i h else 0 ≤ α * μ i`. The question asks for the supremum over instances of the minimum α achieved by an allocation, currently known to lie in `[e, 4.124235]`.

### OP-436 · Sufficiency of k - 1 straight-line cuts for planar two-color necklace splitting

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.27956, Sec. 7 — *Splitting Planar Necklaces with Few Straight Cuts*

Let k ≥ 2 be an integer. Let P ⊂ ℝ² be a finite set of m points in the plane with a 2-coloring c : P → {0, 1}. Suppose that the number of points of each color is divisible by k. Do there always exist at most k - 1 straight lines in ℝ² and an assignment of each point of P to one of k agents—with each point in an open cell of the line arrangement assigned to the agent receiving that cell, and each boundary point assigned to an agent receiving an incident cell—such that every agent receives an equal share of points of each color?

> The central open question is the gap between our $k-1$ lower bound and $k+\log_{2}(k+1)-2$ upper bound; we conjecture that $k-1$ cuts suffice in the worst case.

*In Lean:* A line in ℝ² is determined by an affine equation ax + by + c = 0. A set of k - 1 lines partitions ℝ² into open convex cells indexed by signs in {-1, 1}^(k-1). An allocation maps each cell to an agent in {1, ..., k}, with points on boundaries assigned to an adjacent cell. In Lean, this would be formulated with point sets P : Finset (ℝ × ℝ), a coloring c : P → Fin 2, lines given as affine functionals, and an assignment of points to agents satisfying the per-color cardinality constraints. Small finite cases for fixed k and small m can be searched over the finite set of combinatorial arrangements.

### OP-8 · EFX for three agents with additive chores

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2606.08872, Sec. 1 (introduction) and Sec. 6 (open problems); the n=3 gap is also the explicit frontier in arXiv:2609.10585 — *EFX for Additive Chores: Nonexistence, Pareto Incompatibility, and Bi-Valued Existence*

There are $3$ agents and a finite set $M$ of $m$ indivisible chores. Agent $i$ has an additive cost function $c_i(S)=\sum_{e\in S}c_i(e)$ with $c_i(e)\ge 0$. An allocation is a partition $A=(A_1,A_2,A_3)$ of $M$ (all chores assigned). It is EFX for chores if for all agents $i\ne j$ and every chore $e\in A_i$, $c_i(A_i\setminus\{e\})\le c_i(A_j)$. Question: does every such 3-agent instance admit an EFX allocation? (Variant quantifying only over $e$ with $c_i(e)>0$ is equally open; with strictly positive costs they coincide.)

*Why:* After the 2026 counterexample for every $n\ge 4$ (tri-valued costs, two agent types, three chore types; arXiv:2606.08872), three agents is the only remaining number of agents for which EFX existence under additive costs is undecided (two agents is easy by cut-and-choose). Known for $n=3$: all instances with $m\le 8$ chores (arXiv:2609.10585, SMT-verified); personalized bi-valued instances; EFX together with fractional Pareto optimality for bi-valued costs; instances with $m\le 2n$; two chore types. Approximate EFX results exist (e.g. arXiv:2410.18655). A small-$n$ question with a finite search frontier ($m=9$ next), so it is a natural target for computer-assisted search and Lean-checked certificates.

*In Lean:* Agents `Fin 3`, chores `Fin m`, costs `c : Fin 3 → Fin m → ℝ` with `0 ≤ c i e`; allocation `own : Fin m → Fin 3`. `def EFXChores c own : Prop := ∀ i j, i ≠ j → ∀ e ∈ A i, (∑ x ∈ (A i).erase e, c i x) ≤ ∑ x ∈ A j, c i x`. Conjecture: `∀ m (c : Fin 3 → Fin m → ℝ), (∀ i e, 0 ≤ c i e) → ∃ own, EFXChores c own`. Fixed-`m` cases reduce to finitely many linear-arithmetic case splits.

### OP-11 · Maximin share approximation for three agents with additive goods

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2205.05363 — *Improved maximin fair allocation of indivisible items to three agents*

Same model as the general MMS problem (see OP-9) with exactly $n=3$ agents: finite goods set $M$, additive $v_i\ge 0$, $\mu_i=\max$ over partitions of $M$ into 3 bundles of the minimum bundle value, and an allocation is $\alpha$-MMS if $v_i(A_i)\ge\alpha\mu_i$ for $i=1,2,3$. Let $\alpha_3^*$ be the largest $\alpha$ such that every 3-agent instance admits an $\alpha$-MMS allocation. Question: determine $\alpha_3^*$; currently $11/12\le\alpha_3^*\le 39/40$.

*Why:* The smallest case where exact MMS can fail. The $11/12$ guarantee (arXiv:2205.05363) is shown best possible for a restricted kind of allocation (one prespecified agent gets her full proportional share), so improving it needs new ideas. The $39/40$ example (three agents, nine goods; arXiv:2104.04977) is proven to be the worst possible among instances with fewer than six more items than agents, so any better impossibility needs at least ten goods. With three agents the problem is small enough for computer-assisted search on the impossibility side.

*In Lean:* Specialize OP-9 to `Fin 3`: `∀ m (v : Fin 3 → Fin m → ℝ), (∀ i g, 0 ≤ v i g) → ∃ own : Fin m → Fin 3, ∀ i, ∑ g ∈ A i, v i g ≥ α * mms v i`. Known for `α = 11/12`; false for `α > 39/40` (9-good certificate). An improved impossibility would be a concrete rational table with `m ≥ 10` checked by `decide`/`norm_num` over all $3^m$ allocations.

### OP-13 · EF1 and Pareto optimality for mixed goods and chores

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:1807.10684 — *Fair allocation of combinations of indivisible goods and chores*

There are $n$ agents and a finite set $M$ of indivisible items. Agent $i$ has an additive valuation $v_i(S)=\sum_{o\in S}v_i(o)$ with $v_i(o)\in\mathbb{R}$ of arbitrary sign (an item may be a good for one agent and a chore for another). An allocation is a partition $(A_1,\dots,A_n)$ of $M$. It is EF1 if for all $i\ne j$, either $v_i(A_i)\ge v_i(A_j)$ or there is an item $o\in A_i\cup A_j$ with $v_i(A_i\setminus\{o\})\ge v_i(A_j\setminus\{o\})$. It is Pareto optimal if no allocation $B$ has $v_i(B_i)\ge v_i(A_i)$ for all $i$ with strict inequality for some $i$. Question: does every such instance (for every $n\ge 3$) admit an allocation that is both EF1 and Pareto optimal?

*Why:* For goods, maximum Nash welfare gives EF1+PO; for chores, existence was proven only in 2025 by a fixed-point argument (arXiv:2507.09544). For mixed manna, EF1 alone is easy (a double round-robin) and EF1+PO is known for two agents (arXiv:1807.10684), but the general case is open, even for three agents. Partial progress: PO with introspective EF1 (arXiv:2509.18673) and PO with envy-freeness up to $n-1$ reallocations (arXiv:2507.03946). A positive answer would unify the goods and chores theories.

*In Lean:* Agents `Fin n`, items `Fin m`, `v : Fin n → Fin m → ℝ` (no sign constraint), `own : Fin m → Fin n`. `EF1mixed v own := ∀ i j, i ≠ j → val i (A i) ≥ val i (A j) ∨ ∃ o ∈ A i ∪ A j, val i ((A i).erase o) ≥ val i ((A j).erase o)`; `PO` as in OP-12. Conjecture: `∀ n m v, ∃ own, EF1mixed v own ∧ PO v own`. The $n=3$ case is a self-contained target; a counterexample would be a finite table checked by `decide`.

### OP-78 · Complexity of maximizing Nash social welfare with two item types

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.04417, Sec. 7, paragraph 4 — *Maximizing $p$-Mean Social Welfare in the High-Multiplicity Setting: Few Agent Types and Few Item Types*

In the high-multiplicity fair division setting with additive nonnegative utilities and multiplicities encoded in binary, consider instances with q = 2 item types and an arbitrary number of agent types. Is the problem of computing an allocation of indivisible goods that maximizes the Nash social welfare NSW(x) = (∏_{i=1}^n u_i(x_i))^{1/n} solvable in polynomial time, or is the rational-threshold decision problem NP-hard?

> Our work leaves several important problems open for future research. The first is to complete the picture of approximability by settling the complexity of maximizing Nash welfare with two item types.

*Why:* For all finite rational p < 1 with p ≠ 0, the authors prove that computing an optimal allocation is NP-hard with two item types (Theorem 1). For p = -∞ (egalitarian welfare), two item types is solvable in polynomial time (Theorem 8). For Nash welfare (p = 0), NP-hardness is proved for three item types (Theorem 2) and polynomial time for one item type (Theorem 7), leaving the case of two item types open.

*In Lean:* In Lean, an instance is specified by item capacities m : Fin 2 → ℕ and agent types k : Fin K with count n_k : ℕ and additive values u_k : Fin 2 → ℚ≥0. An allocation assigns each agent i a bundle x_i : Fin 2 → ℕ summing to m. The Nash welfare is (∏_i ∑_j u_{i,j} x_{i,j})^(1/n). The question asks whether computing an allocation maximizing Nash welfare (or deciding OPT_0 ≥ τ for τ ∈ ℚ) admits a polynomial-time algorithm in the compact input size (log m_j, log n_k, size of u_{k,j}), or is NP-hard. Small instances with small unary counts can be solved by exhaustive search via `decide`.

### OP-274 · Cut complexity of equal-length envy-free cake cutting for arbitrary n

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.19733, Sec. 8 — *Exact Cut Complexity of Equal-Length Proportional Cake Cutting*

Let $n \ge 1$ be an integer. Let $v_1, \dots, v_n$ be $n$ nonatomic Borel probability measures on $[0,1]$, representing the private valuations of $n$ agents, and let $\lambda$ denote Lebesgue measure on $[0,1]$. Does there always exist an equal-length envy-free allocation $(C_1, \dots, C_n)$ of $[0,1]$ using at most $2n-2$ cuts? That is, there exist at most $2n-2$ interior cut points partitioning $[0,1]$ into subintervals whose unions form sets $C_1, \dots, C_n$ such that $\lambda(C_i) = 1/n$ for all $i \in \{1, \dots, n\}$ and $v_i(C_i) \ge v_i(C_j)$ for all $i, j \in \{1, \dots, n\}$.

> Two questions remain open: whether equal-length envy-freeness always admits $2n-2$ cuts, and whether a protocol in this augmented model attains $2n-2$ cuts for every $n$ .

*Why:* The paper establishes that 2n - 2 cuts are necessary and sufficient for equal-length proportional cake cutting for all n, and sufficient for equal-length envy-free cake cutting when n is a prime power. For general n, it proves an O(n^1.525) upper bound using a prime-gap peeling argument based on the Stromquist-Woodall theorem. Whether 2n - 2 cuts always suffice for all n (with n = 6 being the first open case) remains open.

*In Lean:* In Lean 4, cake cutting can be formalized on `Set.Icc (0:ℝ) 1`. The valuation of each agent is a probability measure `μ : MeasureTheory.Measure ℝ` supported on `Set.Icc 0 1` satisfying `MeasureTheory.Measure.isNoAtoms μ` and `μ (Set.Icc 0 1) = 1`, with Lebesgue measure `λ = MeasureTheory.volume`. A cut configuration of size $q$ is an ordered sequence of real cut points $0 = t_0 \le t_1 \le \dots \le t_q \le t_{q+1} = 1$, generating $q+1$ intervals. An allocation is a partition map from these intervals to agents $\{1,\dots,n\}$. The statement asserts the existence of an allocation $(C_1,\dots,C_n)$ formed by at most $2n-2$ interior cut points such that for all $i, j$, $\lambda(C_i) = 1/n$ and $v_i(C_i) \ge v_i(C_j)$. Finite discrete instances (piecewise-uniform valuations) can be encoded over rationals and investigated computationally.

### OP-294 · Exact maximin share allocations for three types of chores

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.19099, Section 6 — *Maximin share allocations for two types of items*

Let $N = \{1, \dots, n\}$ be a set of $n \ge 3$ agents and let $M$ be a finite set of indivisible chores partitioned into three types $M = C_1 \cup C_2 \cup C_3$. Each agent $i \in N$ has an additive cost function $c_i : 2^M \to \mathbb{R}_{\ge 0}$ such that chores of the same type have identical cost for agent $i$: for each $k \in \{1, 2, 3\}$ and each $o \in C_k$, $c_i(\{o\}) = d_{i,k} \ge 0$. For any partition $P = (X_1, \dots, X_n)$ of $M$, agent $i$'s worst-bundle cost is $\max_{j \in N} c_i(X_j)$, and agent $i$'s maximin share is $\mathrm{MMS}_i(M) = \min_{P = (X_1, \dots, X_n)} \max_{j \in N} c_i(X_j)$. Does there always exist an allocation (a partition of $M$ into $n$ bundles $A = (A_1, \dots, A_n)$) such that every agent receives a bundle of cost at most their maximin share, i.e., $c_i(A_i) \le \mathrm{MMS}_i(M)$ for all $i \in N$?

> However, our technique does not extend easily when the number of types of items is $>2,$ as the feasibility point $P_{\mathcal{I}}$ may not necessarily lie within some unimodular lattice simplex under the hyperplane $L_{i}$ ( McCormick et al., 1997 ) .

*Why:* The paper proves that exact MMS allocations always exist and can be computed in polynomial time when items are partitioned into at most two types of chores (Theorem 1). However, the proof relies fundamentally on 2D unimodular triangulations of lattice polygons (via Pick's theorem), which fails in dimension d ≥ 3. While general additive instances with many chore types can fail to admit exact MMS allocations, it remains open whether three chore types always guarantee existence.

*In Lean:* In Lean 4, this can be stated using Mathlib's finite types and sets. An instance is given by chore counts `m : Fin 3 → ℕ` and agent cost vectors `d : Fin n → Fin 3 → ℝ≥0`. A chore allocation is a function `σ : Fin 3 → Fin n → ℕ` with `∑ i, σ k i = m k` for all `k`. Agent `i` incurs cost `∑ k, (σ k i : ℝ) * d i k`. The MMS value is defined by `sInf` (or minimum over finite partitions) of the maximum bundle cost. The statement is `∀ (n : ℕ) (hn : 3 ≤ n) (m : Fin 3 → ℕ) (d : Fin n → Fin 3 → ℝ≥0), ∃ σ : Fin 3 → Fin n → ℕ, (∀ k, ∑ i, σ k i = m k) ∧ ∀ i, cost i σ ≤ MMS i`. Small finite instances with small agent and chore counts can be settled computationally via `decide` by exhaustive search over all partitions.

### OP-344 · Tight universal EF1 approximation factor for Round-Robin pure Nash equilibria

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23686, Sec. 6, first paragraph — *Revisiting the Fairness of Pure Nash Equilibria of Round-Robin*

Let alpha_RR be the supremum of all constants alpha in [0, 1] such that for every instance with n agents and m indivisible goods with nonnegative additive valuations, every pure Nash equilibrium of the Round-Robin mechanism induces an alpha-EF1 allocation with respect to the agents' true valuations. What is the exact value of alpha_RR, which is currently known only to satisfy 1/2 <= alpha_RR <= 2/3?

> Our results leave a gap between the guaranteed factor of $1/2$ and the upper bound of $2/3$ established here with respect to EF1.

*Why:* The paper proves every pure Nash equilibrium of Round-Robin is 1/2-EF1 (Theorem 1) and provides a family of equilibria showing no factor strictly greater than 2/3 is guaranteed (Theorem 2). The exact value of alpha_RR in [1/2, 2/3] remains unknown.

*In Lean:* Defined by quantifying over all finite sets of goods M and agents N with additive valuations v_i : M -> Real (nonnegative). A Round-Robin game has strategy space given by linear orderings (permutations) of M. For any pure Nash equilibrium profile, consider the maximum alpha in [0, 1] such that for all i != j with A_j nonempty, v_i(A_i) >= alpha * v_i(A_j \ {g}) for some g in A_j. alpha_RR is the infimum over all additive instances and all pure Nash equilibria of this maximum alpha.

### OP-406 · Sufficiency of a single chore disposal for MMS allocations

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.25320, Sec. 5 — *MMS Allocation for Chores with Item Disposals*

Let $N = \{1, \dots, n\}$ be a set of $n \ge 4$ agents and let $M$ be a finite set of indivisible chores. Each agent $i \in N$ has a nonnegative additive cost function $c_i : 2^M \to \mathbb{R}_{\ge 0}$ with maximin share benchmark $\mu_i = \min_{X \in \Pi_n(M)} \max_{j \in [n]} c_i(X_j)$. Does there always exist a partial allocation $(X_1, \dots, X_n)$ of $M$ (with pairwise disjoint bundles $X_i \subseteq M$) leaving at most one chore unallocated (that is, $|M \setminus \bigcup_{i=1}^n X_i| \le 1$) such that $c_i(X_i) \le \mu_i$ for all $i \in N$?

> The strongest goal is to prove that, for any number of agents with nonnegative additive chore costs, discarding at most one chore always suffices to guarantee every agent her original MMS.

*In Lean:* Can be stated in Lean by defining an additive chore allocation instance with agents `Fin n`, chores `Fin m`, and cost vectors `Fin n -> Fin m -> Real`. The MMS value is defined via `Finset.inf` over partitions into `n` parts of the maximum bundle cost. The theorem would assert the existence of a pairwise disjoint family of subsets `X : Fin n -> Finset (Fin m)` with `(Finset.univ \ Finset.biUnion Finset.univ X).card <= 1` such that for all `i`, `sum_{e in X i} c i e <= MMS c i n`.

### OP-7 · EFX existence for four or more agents with additive goods

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2208.08782, Sec. 4.1, Open Problem 2 (EFX itself first proposed in 'The Unreasonable Fairness of Maximum Nash Welfare', ACM TEAC 2019, DOI:10.1145/3355902, which left existence open) — *Fair Division of Indivisible Goods: Recent Progress and Open Questions*

There are $n$ agents $N=\{1,\dots,n\}$ and a finite set $M$ of $m$ indivisible goods. Agent $i$ has an additive valuation $v_i(S)=\sum_{g\in S} v_i(g)$ with $v_i(g)\ge 0$. An allocation is an ordered partition $A=(A_1,\dots,A_n)$ of $M$ (every good is allocated; bundles may be empty). The allocation is EFX (envy-free up to any good) if for all agents $i\ne j$ and every good $g\in A_j$ we have $v_i(A_i)\ge v_i(A_j\setminus\{g\})$. Question: for every $n\ge 4$, every $m$ and every additive valuation profile, does an EFX allocation exist? (Some papers quantify only over $g$ with $v_i(g)>0$; for strictly positive values the two versions coincide, and both are open. The smallest open case is $n=4$.)

*Why:* Widely called the central open problem of discrete fair division. Known: $n=2$ (cut-and-choose, arXiv:1707.04769); $n=3$ with additive valuations ('EFX Exists for Three Agents', arXiv:2002.05119), extended to three agents when at least one valuation is additive/MMS-feasible (arXiv:2205.07638); EFX with at most one unallocated good for $n=4$ (arXiv:2102.10654); EFX with at most $n-2$ unallocated goods in general (arXiv:2102.10654, arXiv:2107.09901); complete EFX when $m\le n+3$ and, for $n=4$, when $m\le 9$ (arXiv:2608.08590, computer-assisted); EFX for up to three valuation types ('EFX Exists for Three Types of Agents', EC 2025); EF2X for four agents (arXiv:2412.00254); EFX on multigraph instances (arXiv:2606.18665). On the negative side, EFX fails for three agents with monotone submodular valuations (arXiv:2604.18216, arXiv:2605.06451) and for $n\ge 4$ additive chores (arXiv:2606.08872), but no additive-goods counterexample is known.

*In Lean:* Agents `Fin n`, goods `Fin m`; valuations `v : Fin n → Fin m → ℝ` with `0 ≤ v i g`; bundle value `∑ g ∈ S, v i g` for `S : Finset (Fin m)`; an allocation is `own : Fin m → Fin n` (complete by construction), bundle `A j = Finset.univ.filter (fun g => own g = j)`. `def EFX (v) (own) : Prop := ∀ i j, i ≠ j → ∀ g ∈ A j, (∑ x ∈ A i, v i x) ≥ ∑ x ∈ (A j).erase g, v i x`. Conjecture: `∀ (n m : ℕ), 4 ≤ n → ∀ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) → ∃ own : Fin m → Fin n, EFX v own`. A counterexample would be a concrete `n = 4`, small `m`, rational `v`, with `decide`/certificate checking all $4^m$ allocations.

### OP-9 · Best universal approximation ratio for maximin share with additive goods

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2208.08782, Sec. 5, Open Problem 5 — *Fair Division of Indivisible Goods: Recent Progress and Open Questions*

There are $n$ agents $N=\{1,\dots,n\}$ and a finite set $M$ of $m$ indivisible goods. Agent $i$ has an additive valuation $v_i(S)=\sum_{g\in S} v_i(g)$ with $v_i(g)\ge 0$. An allocation is an ordered partition $A=(A_1,\dots,A_n)$ of $M$ (every good is allocated; bundles may be empty). The maximin share of agent $i$ is $\mu_i=\max_{(P_1,\dots,P_n)}\min_k v_i(P_k)$, the maximum over all partitions of $M$ into $n$ bundles. For $\alpha\in(0,1]$ an allocation is $\alpha$-MMS if $v_i(A_i)\ge\alpha\,\mu_i$ for every $i$. Let $\alpha^*$ be the supremum of $\alpha$ such that every instance (any $n$, $m$, additive $v$) admits an $\alpha$-MMS allocation. Question: determine $\alpha^*$; currently $7/9\le\alpha^*\le 20/21$.

*Why:* Exact MMS allocations need not exist for $n\ge 3$, so the right constant is a central question. Lower bounds: $3/4+3/3836$ (arXiv:2307.07304), $10/13$ (arXiv:2510.10423), and $7/9$ with an FPTAS for $7/9-\varepsilon$ (arXiv:2511.13056). Upper bounds: $39/40$ for three agents (arXiv:2104.04977), improved to $20/21$ with four agents and eleven goods, together with an asymptotic bound $1-\Omega((\log n)^{-2})$ (arXiv:2609.15085). The gap $[0.778, 0.952]$ remains wide.

*In Lean:* Agents `Fin n`, goods `Fin m`; valuations `v : Fin n → Fin m → ℝ` with `0 ≤ v i g`; bundle value `∑ g ∈ S, v i g` for `S : Finset (Fin m)`; an allocation is `own : Fin m → Fin n` (complete by construction), bundle `A j = Finset.univ.filter (fun g => own g = j)`. `mms v i = sup over own' : Fin m → Fin n of inf_k ∑ g ∈ bundle own' k, v i g` (a finite max/min, computable with `Finset.sup'`/`Finset.inf'`). `def AlphaMMSExists (α : ℝ) : Prop := ∀ n m (v : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ v i g) → ∃ own, ∀ i, ∑ g ∈ A i, v i g ≥ α * mms v i`. Known: `AlphaMMSExists (7/9)` and `¬ AlphaMMSExists (20/21 + ε)`; open: the threshold. The impossibility side is finite and checkable (a 4-agent, 11-good certificate).

### OP-424 · Deterministic envy-free cake cutting with polynomial Robertson-Webb queries

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.28535, Section 8 — *Exact Envy-Free Cake Cutting with Polynomial Expected Queries*

Let the cake be the interval [0, 1]. Consider n agents where each agent i ∈ {1, ..., n} has a private valuation v_i given by a finite, nonnegative, nonatomic Borel measure on [0, 1] with v_i([0, 1]) = 1 and v_i([a, b]) > 0 whenever a < b. In the Robertson–Webb query model, a protocol interacts with the agents only through Eval queries (asking for v_i([x, y]) for given x ≤ y) and Cut queries (asking for the point y such that v_i([x, y]) = α for given x and α). An allocation is a partition of [0, 1] into n Borel sets X_1, ..., X_n (each a finite union of intervals), where bundle X_i is given to agent i. The allocation is envy-free if v_i(X_i) ≥ v_i(X_j) for all i, j ∈ {1, ..., n}. Does there exist a deterministic protocol that, for every n ≥ 1 and every such valuation profile, finds a complete and exactly envy-free allocation using a number of Robertson–Webb queries bounded by a polynomial in n?

> Two questions remain open: can a deterministic protocol achieve a polynomial query bound for every instance, and can fair coins replace the uniform-real draws with an expected number of bits bounded by a polynomial in the number of agents alone?

*Why:* The paper achieves an expected O(n^30) query bound using a randomised protocol with uniform real draws, leaving open whether a deterministic protocol can achieve any polynomial query bound.

*In Lean:* In Lean 4, formalize the cake as the unit interval Set.Icc (0:ℝ) 1, and agent valuations as finite, nonnegative, nonatomic Borel measures (e.g., using Mathlib's MeasureTheory.Measure with [NoAtoms μ]). The Robertson–Webb query model can be formalized as an interactive decision tree where each node issues either an Eval(i, x, y) or Cut(i, x, α) query, branches on the real-valued response, and leaves specify an allocation of the cake into n finite unions of intervals. Envy-freeness is expressed as ∀ i j : Fin n, μ i (X i) ≥ μ i (X j). The problem asks whether there exists a family of such deterministic query trees with depth bounded by a polynomial in n that outputs an envy-free allocation for every valuation profile.

### OP-457 · Existence of Pareto optimal alpha-EFX allocations for some positive constant

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.29201, Open Problem 1 — *Pareto Inefficiency of EFX*

Does there exist an absolute constant $\alpha > 0$ such that for every finite set $N$ of agents and finite set $M$ of indivisible goods, where each agent $i \in N$ has an additive valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$ with $v_i(g) > 0$ for all $g \in M$, there exists an allocation $A = (A_1, \dots, A_n)$ partitioning $M$ that is both $\alpha$-EFX (satisfying $v_i(A_i) \ge \alpha \cdot v_i(A_j \setminus \{g\})$ for all $i \neq j$ and all $g \in A_j$) and Pareto optimal (no allocation $B$ satisfies $v_i(B_i) \ge v_i(A_i)$ for all $i \in N$ with at least one strict inequality)?

> Is there an absolute constant $\alpha>0$ such that every instance with positive additive valuations admits an allocation that is both $\alpha$ -EFX and Pareto optimal?

*In Lean:* Defined using finite types N and M, additive valuations N → M → ℝ_{>0}, allocations as functions M → N, and predicates IsAlphaEFX and IsParetoOptimal. The statement is an existential over positive constants α > 0 quantified over all instances.

### OP-10 · Best universal approximation ratio for maximin share with additive chores

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:1604.01435 — *Approximation Algorithms for Max-Min Share Allocations of Indivisible Chores and Goods*

There are $n$ agents and a finite set $M$ of indivisible chores; agent $i$ has an additive cost $c_i(S)=\sum_{e\in S}c_i(e)$ with $c_i(e)\ge 0$. An allocation partitions $M$ into $(A_1,\dots,A_n)$. The maximin share (for chores) is $\mu_i=\min_{(P_1,\dots,P_n)}\max_k c_i(P_k)$ over all partitions of $M$ into $n$ bundles. For $\beta\ge 1$ an allocation is $\beta$-MMS if $c_i(A_i)\le\beta\,\mu_i$ for all $i$. Let $\beta^*$ be the infimum of $\beta$ such that every instance admits a $\beta$-MMS allocation. Question: determine $\beta^*$; currently $31/30\le\beta^*\le 13/11$.

*Why:* The chores counterpart of OP-9, introduced in arXiv:1604.01435 (which showed exact MMS can fail for chores and gave a 2-approximation). Existence bound $13/11$ through a reduction to the MultiFit job-scheduling algorithm (arXiv:2302.04581), with better bounds for small $n$ ($15/13$ for $n=3$ there; $19/18$ for three agents in arXiv:2205.05363). Impossibility $44/43$ with three agents (arXiv:2104.04977), improved to $31/30$ with four agents and eleven chores, plus asymptotic $1+\Omega((\log n)^{-2})$ (arXiv:2609.15085).

*In Lean:* As in OP-9 with costs `c : Fin n → Fin m → ℝ`, `mmsChore c i = inf over own' of sup_k ∑ e ∈ bundle own' k, c i e`, and `BetaMMSExists β := ∀ n m c, (∀ i e, 0 ≤ c i e) → ∃ own, ∀ i, ∑ e ∈ A i, c i e ≤ β * mmsChore c i`. Known `BetaMMSExists (13/11)`; `¬ BetaMMSExists β` for `β < 31/30` via a finite certificate.

### OP-12 · Polynomial-time computation of EF1 and Pareto-optimal allocations of goods

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:2208.08782, Sec. 3, Open Problem 1 — *Fair Division of Indivisible Goods: Recent Progress and Open Questions*

There are $n$ agents $N=\{1,\dots,n\}$ and a finite set $M$ of $m$ indivisible goods. Agent $i$ has an additive valuation $v_i(S)=\sum_{g\in S} v_i(g)$ with $v_i(g)\ge 0$. An allocation is an ordered partition $A=(A_1,\dots,A_n)$ of $M$ (every good is allocated; bundles may be empty). Values are given as nonnegative integers (or rationals) in binary. An allocation is EF1 if for all $i\ne j$ with $A_j\ne\emptyset$ there is $g\in A_j$ with $v_i(A_i)\ge v_i(A_j\setminus\{g\})$, and Pareto optimal (PO) if no allocation $B$ has $v_i(B_i)\ge v_i(A_i)$ for all $i$ with strict inequality for some $i$. An EF1+PO allocation always exists (e.g. a maximum Nash welfare allocation). Question: is there an algorithm that outputs an EF1+PO allocation in time polynomial in $n$, $m$ and the bit length of the values?

*Why:* Existence follows from maximum Nash welfare ('The Unreasonable Fairness of Maximum Nash Welfare'), but computing that allocation is APX-hard. A market-based pseudo-polynomial algorithm finds EF1+PO (arXiv:1707.04731); polynomial time is known for a fixed number of agents (arXiv:2411.01810), for binary and other few-valued instances, and for EF1+fPO under extra structure. For chores, EF1+PO existence was settled in 2025 (arXiv:2507.09544), but only with polynomial time for constant $n$. A general polynomial algorithm, or evidence of hardness (e.g. PLS/PPAD), is open.

*In Lean:* Hard to state natively: Mathlib has no standard polynomial-time model. One could fix a cost model (e.g. a `Turing.TM2` encoding, or a cost-annotated monad) and state `∃ alg, ∃ k, ∀ instance, (alg instance).time ≤ (size instance)^k ∧ EF1 ∧ PO (alg instance).output`. The predicates themselves are easy: `EF1 v own := ∀ i j, (A j).Nonempty → ∃ g ∈ A j, ∑ x ∈ A i, v i x ≥ ∑ x ∈ (A j).erase g, v i x` and `PO v own := ¬ ∃ own', (∀ i, val own i ≤ val own' i) ∧ ∃ i, val own i < val own' i`. Best suited as a 'statement only' entry.

### OP-14 · Query complexity of envy-free cake cutting

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:1604.03655 — *A Discrete and Bounded Envy-Free Cake Cutting Protocol for Any Number of Agents*

The cake is $[0,1]$. Each of $n$ agents has a valuation $v_i$: a nonatomic probability measure on $[0,1]$ (additive, $v_i([0,1])=1$, single points have measure 0). In the Robertson–Webb query model a protocol may ask $\mathrm{Eval}_i(x,y)=v_i([x,y])$ and $\mathrm{Cut}_i(x,\alpha)=$ some $y$ with $v_i([x,y])=\alpha$. It must output an allocation: disjoint pieces $A_1,\dots,A_n$, each a finite union of intervals, covering $[0,1]$, that is envy-free ($v_i(A_i)\ge v_i(A_j)$ for all $i,j$). Let $T(n)$ be the minimum, over protocols, of the worst-case number of queries. Question: is $T(n)$ bounded by a polynomial in $n$? More generally, determine the growth of $T(n)$.

*Why:* Bounded protocols were found only in 2015-16: four agents (arXiv:1508.05143, improved to about 171 queries in arXiv:1807.00317) and any $n$ with a tower of exponentials (arXiv:1604.03655). A later sharper analysis gave $n^{O(n^2)}$, and a September 2026 preprint claims $n^{O(1)}2^n$ (arXiv:2609.05191; not yet peer-reviewed). The only lower bound is $\Omega(n^2)$ ('Thou Shalt Covet Thy Neighbor's Cake'). Even for $n=4$ the exact query complexity is unknown. With connected pieces, exact envy-freeness cannot be reached by any finite protocol, and the connected approximate version is a separate open question (see OP-18).

*In Lean:* Needs a query-protocol model: an inductive `Protocol` type (decision tree whose internal nodes are `eval i x y` / `cut i x α` queries with real-valued answers, leaves output finite interval-unions per agent). Valuations as `MeasureTheory.ProbabilityMeasure (Set.Icc (0:ℝ) 1)` with `NoAtoms`. Statement: `∃ k, ∀ n, ∃ P : Protocol n, depth P ≤ n^k ∧ ∀ v, EnvyFree v (P.run v)`. Mostly a 'statement only' entry; the $\Omega(n^2)$ lower bound would be a realistic first formalization.

### OP-15 · Best approximation factor for EFX with additive goods

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:2208.08782, Sec. 4.2, Open Problem 3 — *Fair Division of Indivisible Goods: Recent Progress and Open Questions*

There are $n$ agents $N=\{1,\dots,n\}$ and a finite set $M$ of $m$ indivisible goods. Agent $i$ has an additive valuation $v_i(S)=\sum_{g\in S} v_i(g)$ with $v_i(g)\ge 0$. An allocation is an ordered partition $A=(A_1,\dots,A_n)$ of $M$ (every good is allocated; bundles may be empty). For $\alpha\in(0,1]$ an allocation is $\alpha$-EFX if for all $i\ne j$ and all $g\in A_j$, $v_i(A_i)\ge\alpha\,v_i(A_j\setminus\{g\})$. Let $\alpha^*$ be the supremum of $\alpha$ such that every instance (any $n$, $m$) admits an $\alpha$-EFX allocation. Currently $\varphi-1=(\sqrt5-1)/2\approx0.618\le\alpha^*\le 1$. Question: determine $\alpha^*$; in particular, does a $2/3$-EFX allocation (or any $\alpha>\varphi-1$) always exist for every $n$?

*Why:* Envy-cycle elimination gives $1/2$-EFX, and the golden-ratio bound $\varphi-1$ comes from combining round-robin with envy-cycle elimination ('Multiple Birds with One Stone: Beating 1/2 for EFX and GMMS via Envy Cycle Elimination', arXiv:1909.07650). $2/3$-EFX is known for at most seven agents, for valuations with at most three distinct values, and for multigraph instances (arXiv:2406.12413), and $(1-\varepsilon)$-EFX holds if a sublinear number of goods may stay unallocated (arXiv:2205.07638). If OP-7 were refuted, this question would become the main open problem about EFX.

*In Lean:* Agents `Fin n`, goods `Fin m`; valuations `v : Fin n → Fin m → ℝ` with `0 ≤ v i g`; bundle value `∑ g ∈ S, v i g` for `S : Finset (Fin m)`; an allocation is `own : Fin m → Fin n` (complete by construction), bundle `A j = Finset.univ.filter (fun g => own g = j)`. `AlphaEFX α v own := ∀ i j, i ≠ j → ∀ g ∈ A j, ∑ x ∈ A i, v i x ≥ α * ∑ x ∈ (A j).erase g, v i x`. Open target: `∀ n m (v : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ v i g) → ∃ own, AlphaEFX (2/3) v own`. The known `φ - 1` result is itself a reasonable (nontrivial) formalization project.

### OP-17 · Exact EFX with a sublinear number of unallocated goods

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 3/5
- **source** arXiv:2208.08782, Sec. 4.2, Open Problem 4 — *Fair Division of Indivisible Goods: Recent Progress and Open Questions*

There are $n$ agents $N=\{1,\dots,n\}$ and a finite set $M$ of $m$ indivisible goods. Agent $i$ has an additive valuation $v_i(S)=\sum_{g\in S} v_i(g)$ with $v_i(g)\ge 0$. A partial allocation is a tuple of pairwise disjoint bundles $X_1,\dots,X_n\subseteq M$; the unallocated goods form $P=M\setminus\bigcup_i X_i$. $X$ is EFX if $v_i(X_i)\ge v_i(X_j\setminus\{g\})$ for all $i\ne j$, $g\in X_j$, and no agent envies the pool if $v_i(X_i)\ge v_i(P)$ for all $i$. It is known that some EFX partial allocation with no envy toward the pool always has $|P|\le n-2$ (for $n\ge 2$). Question: is there a function $f(n)=o(n)$ such that every additive instance admits an EFX partial allocation with $|P|\le f(n)$ and no agent envying the pool?

*Why:* EFX with charity was introduced in arXiv:1902.04319, with the bound of $n-1$ unallocated goods in arXiv:1907.04596, improved to $n-2$ (arXiv:2102.10654; arXiv:2107.09901 for general monotone valuations). Through the rainbow-cycle-number connection, $(1-\varepsilon)$-EFX holds with sublinearly many unallocated goods ($\tilde O((n/\varepsilon)^{1/2})$, arXiv:2205.07638), but for exact EFX nothing sublinear is known. A positive answer to OP-7 would give $f\equiv0$, so this is a weaker stepping stone toward OP-7.

*In Lean:* Agents `Fin n`, goods `Fin m`, partial allocation `own : Fin m → Option (Fin n)`; `pool = univ.filter (own · = none)`. `EFXCharity v own := (∀ i j, i ≠ j → ∀ g ∈ X j, val i (X i) ≥ val i ((X j).erase g)) ∧ ∀ i, val i (X i) ≥ val i pool`. Open: `∃ f : ℕ → ℕ, (f =o[atTop] id) ∧ ∀ n m v, (∀ i g, 0 ≤ v i g) → ∃ own, EFXCharity v own ∧ pool.card ≤ f n` (using `Asymptotics.IsLittleO`).

### OP-18 · Connected approximately envy-free cake cutting for five monotone agents

- **topic** fair_division · **origin** stated · **tractability** 1/5 · **interest** 3/5
- **source** arXiv:2311.02075, Sec. 'Open problems and future directions' — *Envy-Free Cake-Cutting for Four Agents*

The cake is $[0,1]$. Each of $n=5$ agents has a valuation $v_i$ assigning a value in $[0,1]$ to every interval $I\subseteq[0,1]$. It is monotone ($I\subseteq J\Rightarrow v_i(I)\le v_i(J)$), Lipschitz-continuous in the endpoints, and accessible only through value queries $v_i([a,b])$. A connected allocation is given by cut points $0\le x_1\le\dots\le x_4\le 1$, which form 5 consecutive intervals, together with a bijection assigning them to agents. It is $\varepsilon$-envy-free if $v_i(I_{\sigma(i)})\ge v_i(I_{\sigma(j)})-\varepsilon$ for all $i,j$. Such allocations always exist. Question: can one be found with $\mathrm{poly}(\log(1/\varepsilon))$ value queries, or is $\mathrm{poly}(1/\varepsilon)$ queries necessary?

*Why:* For monotone valuations an efficient algorithm ($\mathrm{poly}(\log 1/\varepsilon)$ queries) was known for three agents ('Algorithmic Solutions for Envy-Free Cake Cutting', Operations Research 2012, which posed four or more agents as open), and arXiv:2311.02075 solved four agents. Without monotonicity the problem becomes PPAD-hard with $\mathrm{poly}(1/\varepsilon)$ query lower bounds for four agents (arXiv:2311.02075), and in 2026 also for three agents (arXiv:2606.13980). Five monotone agents is the next frontier, and it decides whether monotonicity keeps the problem tractable for every $n$.

*In Lean:* Model valuations as `v : Fin 5 → ℝ → ℝ → ℝ` (value of `[a,b]`), with monotonicity and Lipschitz hypotheses. Existence (`∃ x σ, εEF`) is formalizable via topological arguments; the open part is query complexity, which needs an adaptive query-tree type (`QueryTree` with `query i a b` nodes) and a statement like `∃ c, ∀ ε, ∃ T, depth T ≤ (Real.log (1/ε))^c ∧ ∀ v monotone Lipschitz, εEF v (T.run v)`. A 'statement only' entry.

### OP-27 · Core of simple symmetric fractional hedonic games on bipartite graphs

- **topic** general_equilibrium · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:1705.10116, Sec. 5.5 (Bipartite graphs) — *Fractional Hedonic Games*

Let $G=(N,E)$ be a finite simple undirected graph. In the associated simple symmetric fractional hedonic game, a partition $\pi$ of $N$ gives each player $i$ utility $u_i(\pi(i)) = |\{j\in \pi(i): \{i,j\}\in E\}| / |\pi(i)|$, where $\pi(i)$ is $i$'s block. A nonempty coalition $S\subseteq N$ blocks $\pi$ if $u_i(S) > u_i(\pi(i))$ for every $i\in S$; $\pi$ is in the core if no coalition blocks it. Question: if $G$ is bipartite, is the core always nonempty?

*Why:* For general simple symmetric fractional hedonic games the core can be empty (a 40-player example in arXiv:1705.10116) and deciding non-emptiness is computationally hard. Non-emptiness is known for graphs of maximum degree at most 2, forests, complete multipartite graphs, graphs of girth at least 5, bipartite graphs with a perfect matching, and regular bipartite graphs; the K_{4,10} example shows star-packing methods that work for girth >= 5 fail for bipartite graphs. Bipartite graphs (girth >= 4) are the natural boundary case. A counterexample would be a finite graph, so computer search plus Lean verification is plausible; a positive proof needs a new idea.

*In Lean:* `G : SimpleGraph (Fin n)` with `[DecidableRel G.Adj]` and `G.Colorable 2` for bipartiteness. Partition as `π : Fin n → Fin n` (block labels) or `Finpartition (Finset.univ)`. `u G S i : ℚ := ((S.filter (G.Adj i)).card : ℚ) / S.card`. `Blocks G π S := S.Nonempty ∧ ∀ i ∈ S, u G (block π i) i < u G S i`. Conjecture: `∀ n (G : SimpleGraph (Fin n)), G.Colorable 2 → ∃ π, ∀ S, ¬ Blocks G π S`. Small cases decidable; a counterexample would be checkable by `native_decide`.

### OP-469 · Exact nucleon computation for b-matching games with capacity at most two

- **topic** general_equilibrium · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.29731, Sec. 6, first paragraph — *Computing the Nucleon of Matching Games*

Let G = (V, E) be a finite simple undirected graph with edge weights w : E → ℚ_{≥0} and vertex capacities b : V → {1, 2}. A b-matching is a subset of edges M ⊆ E such that each vertex v ∈ V is incident to at most b(v) edges in M. The cooperative b-matching game has player set V and value function v(S) = max {w(M) : M is a b-matching in G[S]} for every coalition S ⊆ V. An imputation is a vector x ∈ ℝ_{≥0}^V satisfying ∑_{v ∈ V} x_v = v(V). For an imputation x, let θ(x) be the tuple of payoff ratios x(S)/v(S) over all proper coalitions ∅ ≠ S ⊊ V with v(S) > 0, arranged in nondecreasing order. The nucleon is the set of imputations x that lexicographically maximize θ(x). Can an exact nucleon allocation be computed in polynomial time for every b-matching game with capacities b ≤ 2, or is the problem NP-hard (even in the unit-weight case where w ≡ 1)?

> The complexity of exact nucleon computation for $b$ -matching games with $b_{i}\leq 2$ remains open.

*In Lean:* In Lean 4, formalize using `SimpleGraph` and degree-bounded subgraphs for b-matchings. Define the coalition value function v(S) via `Finset.sup`, the imputation simplex in `V → ℝ`, excess ratios x(S)/v(S), and lexicographic maximization over sorted vectors. Decidability on small finite graphs with rational weights can be evaluated via exact linear optimization.

### OP-470 · Exact nucleon computation for partitioned matching games of width at most two

- **topic** general_equilibrium · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.29731, Sec. 7, first paragraph — *Computing the Nucleon of Matching Games*

Let H = (V, E) be a finite simple undirected graph with edge weights w : E → ℚ_{≥0}, and let (V_p)_{p ∈ N} be a partition of V into subsets owned by players N such that |V_p| ≤ 2 for all p ∈ N (width at most 2). The partitioned matching game on N assigns each coalition S ⊆ N the value v(S) = max {w(M) : M is a matching in H[⋃_{p ∈ S} V_p]}. An imputation is a vector x ∈ ℝ_{≥0}^N such that ∑_{p ∈ N} x_p = v(N). The nucleon is the set of imputations lexicographically maximizing the sorted vector of ratios x(S)/v(S) over all proper non-empty coalitions with v(S) > 0. Can an exact nucleon allocation of a partitioned matching game of width at most two be computed in polynomial time, or is it NP-hard (even for unit edge weights)?

> What is the complexity of nucleon computation when every capacity is at most two, or when every player owns at most two vertices? In both cases core nonemptiness can be decided in polynomial time  [ Benedek et al., 2025 ] , so our first-stage reduction does not apply.

*In Lean:* Formalize in Lean 4 via `SimpleGraph` on vertex type V with an ownership map f : V → N satisfying `∀ p, (Finset.filter (f · = p) Finset.univ).card ≤ 2`. Define the induced subgraphs, maximum-weight matchings, imputation space, sorted ratio vectors, and nucleon. Small instances with rational weights can be computed by exact finite optimization.

### OP-26 · Is computing an exact Hylland–Zeckhauser equilibrium FIXP-hard?

- **topic** general_equilibrium · **origin** stated · **tractability** 1/5 · **interest** 3/5
- **source** arXiv:2004.01348, Abstract and Sec. 1 ('We leave open the problem of determining if HZ is FIXP-hard') — *Computational Complexity of the Hylland-Zeckhauser Scheme for One-Sided Matching Markets*

A Hylland–Zeckhauser (HZ) market has $n$ agents and $n$ goods, each good with unit supply, and nonnegative utilities $u_{ij}$; every agent has budget 1. An HZ equilibrium is a price vector $p\in\mathbb{R}_{\ge0}^n$ and a fractional allocation $x\in[0,1]^{n\times n}$ with $\sum_j x_{ij}=1$ for each agent and $\sum_i x_{ij}=1$ for each good, such that each row $x_i$ maximizes $\sum_j u_{ij}y_j$ over $\{y\ge0: \sum_j y_j=1, \sum_j p_j y_j\le 1\}$ and, among maximizers, minimizes cost $\sum_j p_j y_j$. Equilibria always exist (by a fixed-point argument) but may be irrational. Question: is the problem of computing an exact HZ equilibrium FIXP-hard (hence FIXP-complete, since membership in FIXP is known)?

*Why:* The HZ scheme is the canonical pricing-based mechanism for one-sided matching with cardinal utilities. arXiv:2004.01348 shows equilibria can be irrational and puts the problem in FIXP; 'Computational Hardness of the Hylland-Zeckhauser Scheme' (arXiv:2107.05746) proves PPAD-hardness of computing approximate equilibria (even with 4-valued utilities), settling the approximate case, but leaves exact FIXP-completeness and the 3-valued-utility case open. 'Hardness of approximate Hylland-Zeckhauser equilibria' (arXiv:2606.00951, 2026) extends approximate hardness conditionally. The exact case remains open; few natural market problems are known to be FIXP-complete.

*In Lean:* The complexity claim (FIXP-hardness) has no Mathlib infrastructure and would stay informal. Formalizable companions: definition of HZ equilibrium over ℝ for `Fin n` agents/goods; existence theorem (via Brouwer/Kakutani, not yet in Mathlib in usable form); the explicit 4-agent instance whose equilibria are all irrational (verifiable algebraically).

### OP-114 · Hamilton cycle threshold for digraph connectivity in terms of two-cycle independence number

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.10292, Sec. 1, paragraph 7 — *A near-linear Chvátal--Erdős condition for Hamilton cycles in digraphs*

Let D be a finite simple digraph without loops. Let alpha_2(D) be the maximum size of a vertex set containing no directed 2-cycle in D, and let kappa(D) be the vertex strong-connectivity of D. If kappa(D) >= alpha_2(D) + 1, does D necessarily contain a directed Hamilton cycle? Equivalently, is f_2(a) <= a + 1 for all integers a >= 1, where f_2(a) is the minimum k such that every k-strongly connected digraph with alpha_2(D) <= a has a Hamilton cycle?

> Jackson and Ordaz [ 19 ] conjectured that $\kappa(D)\geq\alpha_{2}(D)+1$ guarantees a Hamilton cycle, which would imply $f_{2}(a)\leq a+1$ .

*Why:* The classical Chvátal--Erdős theorem states that an undirected graph with vertex-connectivity at least its independence number is Hamiltonian. The directed analogue remains open; this paper provides the first near-linear bound but does not settle the linear bound f_2(a) <= a + 1.

*In Lean:* In Lean 4, represent a finite digraph without loops or parallel arcs as `D : SimpleDirectedGraph V` on `[Fintype V] [DecidableEq V]`. Define `alpha2 (D)` as the maximum size of a subset of `V` inducing no pair of opposite arcs (i.e. independence number of the undirected graph of 2-cycles). Define strong vertex-connectivity `kappa(D)` as the least size of a vertex set whose removal leaves a digraph that is not strongly connected (or |V| - 1). A Hamilton cycle is a directed cycle visiting every vertex of `V`. The conjecture states: `∀ (D : SimpleDirectedGraph V), kappa D ≥ alpha2 D + 1 → HasHamiltonCycle D`. For small finite graphs, Hamiltonicity and connectivity are decidable by `decide`.

### OP-118 · Exact value of the maximum oriented diameter for graphs of diameter d

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.09648, Theorem 1.1; the paper does not ask it — *An asymptotically tight bound on oriented diameter*

For each integer d >= 2, let f(d) denote the smallest integer such that every finite connected bridgeless simple graph of diameter d admits a strong orientation of directed diameter at most f(d). Is f(d) = ceil(d^2 / 2) + d for all integers d >= 2?

*Why:* The paper proves that ceil(d^2/2) + d <= f(d) <= ceil(d^2/2) + d + 18 for every d >= 2, establishing the exact quadratic coefficient (1/2) and linear coefficient (1). However, it leaves untouched the exact additive constant, leaving a gap of at most 18 between the known lower bound ceil(d^2/2) + d and the new upper bound ceil(d^2/2) + d + 18. Determining whether the lower bound is always tight or finding the exact additive term is the ultimate question left open by this line of work.

*In Lean:* In Lean 4, an undirected graph is modeled as `G : SimpleGraph V` on a finite vertex type `[Fintype V] [DecidableEq V]`. A graph is bridgeless if no edge deletion increases the number of connected components. An orientation can be represented by choosing for each edge `e` an oriented dart, yielding a directed graph `D`. A strong orientation requires `∀ u v : V, D.Reachable u v`. The directed distance `dist_D(u, v)` is the minimum length of a directed path from `u` to `v`, and the directed diameter is `⨆ u v, dist_D(u, v)`. The oriented diameter of `G` is the minimum directed diameter over all strong orientations. Then `f(d)` is the maximum oriented diameter over finite connected bridgeless simple graphs of diameter `d`. For finite `d`, evaluating `f(d)` is decidable for any bounded family of small graphs by finite search.

### OP-192 · Sufficiency of structural characterization for k-tight graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.17884, Conjecture 1.3 — *The chromatic number of $G$-stable Kneser graphs*

Let $k \ge 2$ be an integer. For a simple graph $G$ on $n \ge 2k$ vertices, the $G$-stable Kneser graph $\operatorname{KG}(G, k)$ is the graph whose vertices are the independent sets of size $k$ in $G$, with two vertices adjacent when they are disjoint. A graph $G$ on $n$ vertices is $k$-tight if the chromatic number $\chi(\operatorname{KG}(G, k)) = n - 2k + 2$. Is it true that for all $k \ge 2$, a graph $G$ on $n \ge 2k + 1$ vertices is $k$-tight if and only if either $G$ is a cycle $C_n$, or every connected component of $G$ is a path or a cycle of length at least $4k - 3$?

> For any $k\geq 2$ , a graph $G$ on at least $2k+1$ vertices is $k$ -tight if and only if either $G$ is a cycle, or every component of $G$ is a path or a cycle of length at least $4k-3$ .

*In Lean:* Can be stated in Lean using `SimpleGraph`, `SimpleGraph.IsIndepSet`, and `SimpleGraph.chromaticNumber`. The $G$-stable Kneser graph is defined as `GStableKneser (G : SimpleGraph V) (k : ℕ) : SimpleGraph {s : Finset V // s.card = k ∧ G.IsIndepSet (s : Set V)}` where vertices are disjoint. $k$-tightness means `(GStableKneser G k).chromaticNumber = Fintype.card V - 2 * k + 2`. Small cases (e.g., $k=3$ on 7 to 10 vertices) are finite and decidable by `decide`.

### OP-261 · Existence of internal partitions in all but finitely many regular graphs of fixed degree

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.19014, Problem 1.1 — *Internal partitions of $5$-regular and $8$-regular graphs*

For every fixed positive integer $r$, do all but finitely many $r$-regular graphs have an internal partition? That is, does there exist an integer $n_0(r)$ such that every $r$-regular simple graph on at least $n_0(r)$ vertices admits a partition of its vertex set into two nonempty sets $A$ and $B$ where every vertex has at least $\lceil r/2 \rceil$ neighbors in its own part?

> For every fixed positive integer $r$ , do all but finitely many  $r$ -regular graphs have an internal partition?

*Why:* DeVos's conjecture asks whether all but finitely many r-regular graphs admit an internal partition. Prior work settled r in {3, 4, 6}, and this paper resolves r in {5, 8}. The question remains open for r = 7 and all r ≥ 9.

*In Lean:* Represent the graph as `G : SimpleGraph V` with `[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`. The condition that G is r-regular is `∀ v, G.degree v = r`. An internal partition is `∃ (A B : Finset V), A ∩ B = ∅ ∧ A ∪ B = Finset.univ ∧ A.Nonempty ∧ B.Nonempty ∧ (∀ v ∈ A, (r + 1) / 2 ≤ (G.neighborFinset v ∩ A).card) ∧ (∀ v ∈ B, (r + 1) / 2 ≤ (G.neighborFinset v ∩ B).card)`. The problem asks: `∀ r : ℕ, ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v = r) → n₀ ≤ Fintype.card V → HasInternalPartition G`. For any fixed r and n, existence of an internal partition is decidable by exhaustive search over non-trivial bipartitions.

### OP-295 · Finiteness of asymptotic orders of magnitude for oriented graph saturation

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.18600, Question 4.3 — *Saturation and semisaturation of oriented graphs*

Let sat(n, G) denote the oriented saturation function of a fixed finite oriented graph G, defined as the minimum number of edges in an oriented graph on n vertices that does not contain G as a subgraph, but such that adding any missing directed edge creates a copy of G. Are there only finitely many distinct asymptotic orders of magnitude attained by sat(n, G) across all finite oriented graphs G as n → ∞?

> Are there finitely many different orders of magnitude for the saturation functions of oriented graphs?

*Why:* The paper establishes four distinct orders of magnitude: O(1), Theta(n), Theta(n sqrt(log n)), and Theta(n log n), contrasting with the unordered and vertex-ordered settings where only O(1) and Theta(n) occur. Whether intermediate or higher growth rates exist remains completely open.

*In Lean:* Define an oriented graph as a SimpleGraph with an asymmetric orientation, or a Digraph with irreflexive and asymmetric Adj. A host graph H on n vertices is G-saturated if H has no subgraph isomorphic to G, but for any u ≠ v with neither (u,v) nor (v,u) in E(H), adding either directed edge creates an isomorphic copy of G. The saturation number sat(n, G) is the minimum edge count over all such H. The question asks whether the set of asymptotic equivalence classes {f : ℕ → ℝ | ∃ G, sat(n, G) = Θ(f(n))} is finite.

### OP-326 · The Elphick-Wocjan conjecture bounding clique number by positive eigenvalues

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.21388, Sec. 1, eq. (3) — *Stronger Spectral Bound for Clique Number*

Let $G = (V, E)$ be a finite simple graph on $n \ge 1$ vertices with clique number $\omega(G)$. Let $A$ be the adjacency matrix of $G$, and let $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ be its eigenvalues. Let $s^+(G) = \sum_{\lambda_i > 0} \lambda_i^2$ be the sum of squares of all positive eigenvalues of $G$ (counted with multiplicity). Does the inequality $\sqrt{s^+(G)} \le n \left(1 - \frac{1}{\omega(G)}\right)$ (or equivalently, $\omega(G) \ge \frac{n}{n - \sqrt{s^+(G)}}$) hold for every finite simple graph $G$?

> Motivated by this “ $\lambda_{1}\to\sqrt{s^{+}}$ ” philosophy, Elphick and Wocjan [ 4 ] proposed the following strengthening of Wilf’s bound, which we refer to as the Elphick–Wocjan conjecture :

*Why:* Wilf's 1967 bound states that $\lambda_1 \le n(1 - 1/\omega)$. The 2018 conjecture replaces $\lambda_1$ by the root sum of squares of all positive eigenvalues $\sqrt{s^+}$. The paper proves it for graph families $B_3$ and $B_4$, but it remains open for general graphs.

*In Lean:* In Lean 4 with Mathlib: `SimpleGraph α` with `[Fintype α] [DecidableEq α] [DecidableRel G.Adj]`. The clique number is `SimpleGraph.cliqueNum G` in `Mathlib.Combinatorics.SimpleGraph.Clique`. The adjacency matrix is `G.adjMatrix ℝ` in `Mathlib.Combinatorics.SimpleGraph.AdjMatrix`. Its eigenvalues are obtained from `Matrix.IsHermitian.eigenvalues` since the adjacency matrix is real symmetric. Positive eigenvalues are filtered by `0 < λ`, and $s^+$ is the sum of their squares. For small finite graphs, the condition can be checked computationally by bounding positive eigenvalues via characteristic polynomials.

### OP-418 · Extension of small minimum degree subgraph bounds to odd target degrees

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.26763, Sec. 5, paragraph 1 — *Small subgraphs of large minimum degree*

Let $s \ge 3$ be an odd integer. Is it true that there exists a constant $C = C(s) > 0$ such that every finite simple graph on $n$ vertices with minimum degree $d \ge s$ contains a subgraph with minimum degree at least $s$ on at most $O_s(\max\{ n d^{-s/(s-2)} (\log n)^C, \log n \})$ vertices? Equivalently, does the minimum order $u(n, d, s)$ of a subgraph of minimum degree at least $s$ guaranteed in every $n$ -vertex graph of average degree at least $d$ satisfy $u(n, d, s) \le O_s(n d^{-s/(s-2)} (\log n)^C)$ for odd $s$?

> The main remaining problem is to extend Theorem 1.1 to odd values of $s$ . An even stronger direction is to ask for a small $s$ -regular subgraph.

*Why:* Theorem 1.1 resolves the problem of finding small subgraphs of minimum degree s for even s >= 4 up to polylogarithmic factors, leaving the odd case open.

*In Lean:* Can be stated in Lean using Mathlib's `SimpleGraph`. For a graph `G : SimpleGraph V` on a finite vertex type `V` with `Fintype.card V = n`, the minimum degree condition is `\forall v, d \le G.degree v`. The statement asks for the existence of an induced subgraph on a vertex subset `U : Finset V` with `U.card \le f(n, d, s)` such that `\forall u \in U, s \le (G.induce (U : Set V)).degree u`. For small fixed parameters such as s = 3, explicit bounds on finite graphs can be tested by exhaustive search or decide.

### OP-443 · Extremal graph minimizing the average order of connected induced subgraphs with prescribed minimum degree

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.27553, Sec. 5, Conjecture — *A proof of Vince's conjecture on the average order of connected induced subgraphs*

Let $n, k$ be integers with $k \geq 3$ and $n \geq k+1$. Let $m = n - k - 1$. Define the graph $H_{n,k} = K_k \vee (K_1 \cup K_m)$ and the quantity $\mu_{n,k} = \frac{n}{2} + \frac{2 + (k-1)2^m}{2(2^n - 2^m)}$. For every connected simple graph $G$ of order $n$ with minimum degree $\delta(G) = k$, is it true that the average order of connected induced subgraphs satisfies $A(G) \geq \mu_{n,k}$, with equality if and only if $G \cong H_{n,k}$?

> It remains to consider 2-connected graphs satisfying $3n>4(k+1)$ that admit no such join decomposition. The proof for joins uses the comparison $F(G)\geq F(H_{n,k})$ .

*Why:* The paper settles Vince's conjecture (A(G) > n/2 for delta(G) >= 3) and proves the bound A(G) >= mu_{n,k} for graphs with a cut vertex, join graphs, and graphs with 3n <= 4(k+1). It conjectures that H_{n,k} = K_k \vee (K_1 \cup K_{n-k-1}) uniquely minimizes A(G) among all connected simple graphs of order n with delta(G) = k >= 3.

*In Lean:* In Lean, let `V` be a `Fintype` with `DecidableEq`, and `G : SimpleGraph V` with `DecidableRel G.Adj`. Define `C(G)` as the `Finset (Finset V)` of nonempty subsets `U` such that `G.induce (U : Set V)` is connected (using `SimpleGraph.Connected`). Define `N(G) = (C G).card`, `S(G) = ∑ U ∈ C G, U.card`, and `A(G) : ℚ = S G / N G`. Define the extremal graph `H_{n,k}` as `SimpleGraph.join (⊤ : SimpleGraph (Fin k)) (SimpleGraph.disconnected (⊤ : SimpleGraph (Fin 1)) (⊤ : SimpleGraph (Fin (n - k - 1))))`. The conjecture states that for `k ≥ 3` and `n ≥ k + 1`, if `G` is connected with minimum degree `k`, then `A G ≥ A H_{n,k}`, with equality iff `G ≃g H_{n,k}`. Finite small cases (e.g. n=5, 6, 7) are decidable by exhaustion over all connected graphs.

### OP-493 · List additive chromatic number bounded by maximum degree plus one

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.30174, Sec. 1, line 101 — *An elementary proof of a tight $\Delta+1$ bound for the additive chromatic number*

Let $G = (V, E)$ be a finite simple graph with maximum degree $\Delta(G)$. For each vertex $v \in V$, let $L(v) \subset \{1, 2, 3, \dots\}$ be a list of at least $\Delta(G) + 1$ positive integers. Does there always exist an additive coloring $f: V \to \{1, 2, 3, \dots\}$ choosing from the lists $L$, meaning that $f(v) \in L(v)$ for all $v \in V$ and $\sum_{w \in N(u)} f(w) \neq \sum_{w \in N(v)} f(w)$ for every edge $\{u, v\} \in E$? Equivalently, does every finite simple graph $G$ satisfy $\eta_{\ell}(G) \le \Delta(G) + 1$?

> He conjectured that every graph has such an orientation; this conjecture would imply $\eta_{\ell}(G)\leq\Delta(G)+1$ for every graph $G$ .

*Why:* The paper establishes η(G) ≤ Δ(G) + 1 for ordinary additive colorings using a potential function on orientations, improving the prior bound Δ(G)² - Δ(G) + 1. However, for list additive coloring (lucky choice number η_ℓ(G)), the potential-function argument requires lists to be intervals of consecutive integers {a_v, ..., a_v + d(v)}. For general lists of size Δ(G) + 1, the best known bound remains η_ℓ(G) ≤ Δ(G)² - Δ(G) + 1 (arXiv:1104.1448). Gossett (arXiv:2404.09886) conjectured that every graph admits an Alon-Tarsi orientation for additive colorings, which would settle η_ℓ(G) ≤ Δ(G) + 1, but this remains open.

*In Lean:* In Lean 4, define `IsAdditiveListColoring (G : SimpleGraph V) (L : V → Finset ℕ) (f : V → ℕ)` stating `∀ v, f v ∈ L v` and `∀ u v, G.Adj u v → (∑ w ∈ G.neighborFinset u, f w) ≠ (∑ w ∈ G.neighborFinset v, f w)`.
The conjecture asserts `∀ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (L : V → Finset ℕ), (∀ v, G.maxDegree + 1 ≤ (L v).card) → ∃ f, IsAdditiveListColoring G L f`.
For any fixed finite graph and concrete finite lists, existence of such a coloring is decidable by exhaustive search (`decide`).

### OP-81 · Degree-dependent exploration lower bound under two moves per time step

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.06228, Sec. 7, under "Several moves per time step" — *Hiding a Vertex from the Temporal Explorer: A Lower Bound for Degree-Bounded Temporal Graphs*

Consider temporal graph exploration in the two-moves-per-step model: at each time step $t \ge 1$, an agent at vertex $v_t$ may traverse a path of length at most 2 in snapshot $G_t$ to reach $v_{t+1}$ (that is, $v_{t+1}$ is at graph distance at most 2 from $v_t$ in $G_t$). An exploration is complete when every vertex in $V$ has been visited at the start or intermediate vertex of some step. For always-connected temporal graphs on $n$ vertices with underlying maximum degree at most $\Delta$, does any lower bound on exploration time with linear (or super-constant) dependence on $\Delta$ survive? That is, does there exist a constant $c > 0$ such that for arbitrarily large $n$ and $\Delta$, some always-connected temporal graph requires $\Omega(\Delta n)$ (or $\Omega(f(\Delta) n)$ for some $f(\Delta) = \omega(1)$) time steps to explore under two moves per step, or can every such temporal graph be explored in $o(\Delta n)$ (or $O(n \log n)$) steps?

> We do not know whether any lower bound with a linear dependence on the degree survives two moves per step. The $\Omega(n\log n)$ lower bound of [ 13 ] for planar underlying graphs of maximum degree four, which has no such dependence, does survive: Erlebach et al. [ 14 , Corollary 5.2] show that it holds for any constant number of moves per step.

*In Lean:* In Lean 4 / Mathlib, define a 2-step temporal walk on `G : ℕ → SimpleGraph V` as a sequence `w : Fin (l + 1) → V` such that for each `t < l`, the distance between `w t` and `w (t + 1)` in `G t` is at most 2 (i.e. `w (t + 1) = w t`, or `(G t).Adj (w t) (w (t + 1))`, or `∃ u, (G t).Adj (w t) u ∧ (G t).Adj u (w (t + 1))`). Define exploration as visiting all vertices. Finite instances with bounded lifetime are decidable by computation via reachability on the product state space.

### OP-108 · Universal upper bound of 3 for fractional majority coloring of tournaments

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.11997, Sec. 7, after paragraph 2; the paper does not ask it — *Fractional majority coloring of digraphs: bounds and inapproximability*

Let $T = (V, E)$ be a finite tournament, meaning a finite loopless directed graph such that for every pair of distinct vertices $u, v \in V$, exactly one of $(u, v) \in E$ or $(v, u) \in E$ holds. Does every finite tournament $T$ satisfy $\chi^*_{\mathrm{maj}}(T) \le 3$?

*Why:* The paper proves that every tournament has fractional majority coloring number at most 45927/13820 < 3.324 (Theorem 10), improving previous bounds. For general digraphs, the directed triangle achieves value 3, which is also a tournament. Thus 3 is a candidate sharp universal bound for tournaments.

*In Lean:* Can be formulated on `T : Digraph V` with `[Fintype V]` satisfying tournament axioms: no loops, and for all distinct `u v`, exactly one of `T.Adj u v` or `T.Adj v u` holds. Small tournaments can be checked by enumerating majority-stable sets and solving the fractional covering LP.

### OP-116 · Finiteness of vertex-critical (2P3, K3)-free graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.10737, Sec. 4, after Open Problem 4.2; the paper does not ask it — *Obstructions to $k$-colouring $H$-free graphs*

For every integer $k \ge 1$, are there only finitely many non-isomorphic $k$-vertex-critical $(2P_3, K_3)$-free graphs? That is, for each $k \ge 1$, does there exist an upper bound $N(k)$ such that every $k$-vertex-critical graph containing neither an induced $2P_3$ nor an induced triangle $K_3$ has at most $N(k)$ vertices?

*Why:* Theorem 1.3 establishes that P4 + \ell P1 is the unique maximal forbidden induced subgraph for finiteness of k-vertex-critical H-free graphs for all k >= 5. In Open Problem 4.2, the authors ask to characterize graphs H for which (2P3, H)-free graphs admit only finitely many k-vertex-critical graphs for all k. Excluding triangles K3 is the classic first test case (as in (P7, K3)-free graphs, which were recently shown to have only three 4-vertex-critical graphs). Settling whether H = K3 admits finitely many k-vertex-critical graphs for all k is the natural starting point for Open Problem 4.2.

*In Lean:* Formalize using `SimpleGraph V` on finite types `V`. Define `IsVertexCritical G k` and `IsInducedFree G H`. The problem asks whether `∀ k : ℕ, ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsVertexCritical G k → IsInducedFree G (2P_3) → IsInducedFree G (K_3) → Fintype.card V ≤ N`. For small $k \in \{4, 5\}$, the question of whether a critical graph can exceed a given order can be tested computationally via SAT solvers or graph generation packages.

### OP-131 · Additive Turán remainder threshold for cycle-maximality in 3-chromatic graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.12109, Proposition B.2; the paper does not ask it — *Sharp linear Turán remainders for cycle and edge extremality*

Let $H$ be a fixed graph with chromatic number $\chi(H) = 3$. Suppose that for all sufficiently large $n$, the extremal number satisfies $\operatorname{ex}(n, H) \le t_2(n) + 1$, where $t_2(n) = \lfloor n^2/4 \rfloor$. Must every cycle-maximal $H$-free graph on $n$ vertices be edge-extremal for all sufficiently large $n$, that is, $\operatorname{CEX}(n, H) \subseteq \operatorname{EX}(n, H)$? More generally, what is the maximum integer $c \in \{0, 1, 2, 3\}$ such that $\operatorname{ex}(n, H) \le t_2(n) + c$ implies $\operatorname{CEX}(n, H) \subseteq \operatorname{EX}(n, H)$ for all large $n$?

*Why:* The paper proves in Appendix B that for $r=2$, no positive linear coefficient $\gamma > 0$ guarantees $\operatorname{CEX}(n, H) \subseteq \operatorname{EX}(n, H)$, and constructs an explicit 3-chromatic graph $H_2$ on 27 vertices with $\operatorname{ex}(n, H_2) = t_2(n) + 4$ such that $\operatorname{EX}(n, H_2) \cap \operatorname{CEX}(n, H_2) = \varnothing$ for all large odd $n$. However, it leaves open whether the inclusion holds for smaller additive constants $c \in \{1, 2, 3\}$. Determining the discrete additive threshold for 3-chromatic graphs is the natural next step.

*In Lean:* In Lean 4, this can be stated using `SimpleGraph (Fin n)`. For a finite graph $H$ with `SimpleGraph.chromaticNumber H = 3`, the condition $\operatorname{ex}(n, H) \le \lfloor n^2 / 4 \rfloor + 1$ is an upper bound on edge counts of $H$-free graphs. Cycle-maximality selects $H$-free graphs maximizing the cycle count. Small fixed cases for $n \le 10$ can be checked by computational enumeration using `decide` on finite graph representations.

### OP-369 · Orientation and spanning tree bounds for unions with non-clique intersection

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.25817, Sec. 7 — *The multiplicative Merino--Welsh inequality for chordal graphs*

Let $H$ and $J$ be connected simple graphs intersecting in a subgraph $S = H \cap J$ that is not necessarily a clique, with $p = |V(S)|$. Can upper bounds on the spanning tree count $\tau(H \cup J)$ analogous to $\tau(H \cup J)/\tau(H) \le \tau(K_p \cup J)/\tau(K_p)$, and corresponding lower bounds on acyclic and totally cyclic orientation counts of $H \cup J$, be established for non-clique intersections $S$?

> A possible extension is to obtain analogous orientation and spanning tree bounds for unions of graphs whose common vertex set need not be a clique.

*In Lean:* Given two `SimpleGraph`s $H$ and $J$ on finite vertex types with an identified intersection subgraph $S = H \cap J$, define the orientation counts and spanning tree counts of $H \cup J$. Small finite instances of union graphs can be evaluated by computational reflection (`decide`).

### OP-79 · Tightness of exploration time lower bound for degree-bounded temporal graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.06228, Sec. 8 — *Hiding a Vertex from the Temporal Explorer: A Lower Bound for Degree-Bounded Temporal Graphs*

Let $\mathcal{G} = (G_t)_{t \ge 1}$ be a temporal graph on a finite vertex set $V$ of size $n$, where each snapshot $G_t = (V, E_t)$ is a simple connected undirected graph on $V$, and the underlying graph $U(\mathcal{G}) = (V, \bigcup_{t \ge 1} E_t)$ has maximum degree at most $\Delta$. A temporal walk of length $\ell$ from a start vertex $v^* \in V$ is a sequence $(v_1, \ldots, v_{\ell+1})$ in $V$ with $v_1 = v^*$ such that for every $t \in \{1, \ldots, \ell\}$, either $v_{t+1} = v_t$ or $\{v_t, v_{t+1}\} \in E_t$. It explores $\mathcal{G}$ if $\{v_1, \ldots, v_{\ell+1}\} = V$. Is the lower bound $\Omega(\Delta n (1 + \log(n/\Delta)))$ tight? That is, does there exist an absolute constant $C > 0$ such that every always-connected temporal graph on $n$ vertices with underlying maximum degree at most $\Delta$ can be explored from any start vertex in at most $C \cdot \Delta n (1 + \ln(n / \Delta))$ time steps? In particular, for constant $\Delta = O(1)$, can every always-connected temporal graph of maximum degree at most $\Delta$ be explored in $O(n \log n)$ time steps?

> For always-connected temporal graphs on $n$ vertices with underlying maximum degree at most $\Delta$ , the largest exploration time lies between our ${\Omega(\Delta n\,(1+\log(n/\Delta)))}$ and the $O(\min\{n^{2},n^{3/2}\sqrt{\Delta\log n}\})$ that follows from [ 24 , 9 ] . The two differ by a polynomial factor whenever $\Delta$ is polynomially smaller than $n$ , and closing this gap is the main question, open even for constant degree: there the known bounds are $\Omega(n\log n)$ [ 13 , 1 ] and $O(n^{3/2}\sqrt{\log n})$ [ 9 ] , and our bound does not improve the lower one.

*In Lean:* In Lean 4 / Mathlib, define a temporal graph on a finite vertex type `V` (with `Fintype V`, `n = Fintype.card V`) as a sequence `G : ℕ → SimpleGraph V`. Define `AlwaysConnected G` as `∀ t, (G t).Connected`. Define the underlying graph as the supremum/union `⨆ t, G t` and require its maximum degree to be at most `Δ`. A temporal walk is a sequence `w : Fin (l + 1) → V` such that for each `t < l`, `w (t + 1) = w t ∨ (G t).Adj (w t) (w (t + 1))`. An exploration from `v₀` is a temporal walk starting at `v₀` whose range contains all vertices of `V`. The exploration time is the minimum such `l`. Finite instances (small `n`, small `Δ`, and time horizon up to `n^2`) can be modeled as reachability in an explicit transition graph and solved computationally using `decide`.

### OP-106 · Universal upper bound of 3 for fractional majority coloring of digraphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.11997, Sec. 7, paragraph 2 — *Fractional majority coloring of digraphs: bounds and inapproximability*

Let $D = (V, E)$ be a finite loopless directed graph. A subset $S \subseteq V$ is called majority-stable if for every vertex $v \in S$, $|N^+_D(v) \cap S| \le \lfloor d^+_D(v) / 2 \rfloor$, where $N^+_D(v) = \{u \in V : (v, u) \in E\}$ and $d^+_D(v) = |N^+_D(v)|$. The fractional majority coloring number $\chi^*_{\mathrm{maj}}(D)$ is the minimum of $\sum_{S \in \mathcal{S}(D)} w_S$ over nonnegative weights $w_S \ge 0$ covering every vertex, i.e., $\sum_{S \in \mathcal{S}(D) : v \in S} w_S \ge 1$ for all $v \in V$, where $\mathcal{S}(D)$ is the family of majority-stable subsets of $V$. Does every finite loopless directed graph $D$ satisfy $\chi^*_{\mathrm{maj}}(D) \le 3$?

> The central extremal question remains whether $\chi^{*}_{\mathrm{maj}}(D)\leqslant 3$  for every digraph $D$ . Such a bound would be sharp: a terminal strongly connected component isomorphic to a directed triangle forces $\chi^{*}_{\mathrm{maj}}(D)\geqslant 3$ , since every majority-stable set contains at most one of its vertices.

*In Lean:* Defined on a finite loopless digraph `D : Digraph V` with `[Fintype V]`. `is_majority_stable (S : Finset V) : Prop := ∀ v ∈ S, (D.outNeighbors v ∩ S).card ≤ (D.outNeighbors v).card / 2`. The fractional majority coloring LP minimizes the sum of weights `w : Finset V → ℝ≥0` supported on majority-stable sets such that `∀ v, ∑ S with v ∈ S, w S ≥ 1`. Small instances can be computed by solving this LP over all majority-stable subsets.

### OP-110 · Bermond--Thomassen conjecture for four disjoint directed cycles

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.11517, Sec. 1, after Conjecture 1.1 — *An asymptotic bound for the Bermond--Thomassen Conjecture*

Does every finite simple loopless directed graph $D$ with minimum out-degree at least 7 contain 4 pairwise vertex-disjoint directed cycles?

> More recently, Bessy, Muis, Sereni, Steiner, and Wiederrecht [ 6 ] proved that the conjectured degree condition guarantees $k$ disjoint near-directed cycles, that is, oriented cycles that can be made directed by flipping the direction of at most one arc. The exact conjecture for general digraphs remains open for $k\geq 4$ .

*In Lean:* Specialization of the Bermond--Thomassen conjecture to k = 4. Over a finite type `V` with `[Fintype V]`, every simple loopless digraph `D` with `∀ v, d⁺(v) ≥ 7` contains 4 pairwise vertex-disjoint directed cycles. By the reduction in the paper (Lemma 4.2 and Proposition 4.3), a minimum counterexample must be 7-out-regular and have order at most 3 * (7^2 - 7 + 1) = 129 vertices, so the question is amenable to finite computational search or SAT solving on small orders.

### OP-111 · Additive constant gap for disjoint directed cycles

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.11517, Thm 1.2; the paper does not ask it — *An asymptotic bound for the Bermond--Thomassen Conjecture*

Does there exist an absolute integer constant $C$ such that for every positive integer $k$, every finite simple loopless directed graph $D$ with minimum out-degree at least $2k + C$ contains $k$ pairwise vertex-disjoint directed cycles?

*Why:* Theorem 1.2 resolves the leading coefficient of the Bermond--Thomassen conjecture by showing that minimum out-degree 2k + O(k^{3/4} (log k)^{1/2}) suffices for all sufficiently large k. However, the paper leaves open whether the sublinear error term can be reduced to an absolute constant C independent of k, which would show f(k) ≤ 2k + C. The authors mention in their discussion that an attempt to obtain an explicit linear bound 2k + C was unsuccessful.

*In Lean:* Stated as `∃ C : ℕ, ∀ k : ℕ, ∀ (V : Type*) [Fintype V] (D : SimpleDirectedGraph V), (∀ v, d⁺(v) ≥ 2 * k + C) → ∃ (cycles : Fin k → DirectedCycle D), PairwiseDisjoint cycles`. Mathlib has basic simple graph theory, and a simple directed graph can be formalized straightforwardly. Small cases are not directly decidable due to the unbounded quantifiers over C and k.

### OP-113 · Linear Berge saturation for finite families of graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.11409, Conjecture 1.1 — *A linear upper bound for Berge saturation numbers*

Let $k \geq 2$ be an integer, and let $\mathcal{F}$ be a finite nonempty family of finite simple graphs, each having at least one edge. A $k$-uniform hypergraph $H$ is a Berge-$F$ (for a graph $F$) if there exists an injection $\psi : E(F) \to E(H)$ such that $e \subseteq \psi(e)$ for every $e \in E(F)$. A $k$-uniform hypergraph $H$ is Berge-$\mathcal{F}$-free if it contains no Berge-$F$ as a subhypergraph for any $F \in \mathcal{F}$. A $k$-uniform hypergraph $H$ on $n$ vertices is Berge-$\mathcal{F}$-saturated if $H$ is Berge-$\mathcal{F}$-free, but for every hyperedge $e \in \binom{V(H)}{k} \setminus E(H)$, the hypergraph obtained by adding $e$ contains a Berge-$F$ for some $F \in \mathcal{F}$. The saturation number $\mathrm{sat}_k(n, \text{Berge-}\mathcal{F})$ is the minimum number of edges in a Berge-$\mathcal{F}$-saturated $k$-uniform hypergraph on $n$ vertices. Does there exist a constant $C = C(\mathcal{F}, k)$ such that $\mathrm{sat}_k(n, \text{Berge-}\mathcal{F}) \leq C n$ for all $n \geq 1$?

> For every fixed integer $k\geq 2$ and every fixed finite nonempty family  $\mathcal{F}$ of graphs, each having at least one edge,    $\sat_{k}(n,\textup{Berge-}\mathcal{F})=O_{\mathcal{F},k}(n).$

*Why:* The paper proves the single-graph case of this conjecture (Theorem 1.2), but the general case for families of two or more forbidden graphs remains open.

*In Lean:* In Lean 4, graphs are represented using `SimpleGraph V`. A k-uniform hypergraph can be formalized as a collection of sets `s : Finset V` with `#s = k`. The Berge-F condition corresponds to an injective map from `F.edgeFinset` into the hyperedges containing each respective edge. A hypergraph is Berge-F-free if no such subhypergraph exists, and Berge-saturated if adding any missing edge creates one. The saturation number is the minimum cardinality among such saturated hypergraphs on `Fin n`. For small finite families and small n, saturation instances and bounds are decidable by finite search or SAT encodings.

### OP-115 · Classification of graphs H with finitely many vertex-critical (2P3, H)-free graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.10737, Open Problem 4.2 — *Obstructions to $k$-colouring $H$-free graphs*

Let $H$ be a simple undirected graph. Characterize all graphs $H$ such that for every integer $k \ge 1$, the class of $(2P_3, H)$-free graphs contains only finitely many non-isomorphic $k$-vertex-critical graphs, where $2P_3$ is the disjoint union of two paths of length 2 (on 3 vertices each), and a graph $G$ is $k$-vertex-critical if its chromatic number is $k$ but every proper induced subgraph has chromatic number strictly less than $k$.

> For which graphs $H$ are there only finitely many $k$ -vertex-critical $(2P_{3},H)$ -free graphs for all $k\geq 1$ ?

*In Lean:* In Lean, simple graphs are formalized via Mathlib's `SimpleGraph V`. The chromatic number is defined via colorings `V → Fin k`, and a predicate `IsVertexCritical G k` asserts `chromaticNumber G = k ∧ ∀ v : V, chromaticNumber (G.induce {v}ᶜ) < k`. The property of being `(2P_3, H)`-free is defined by forbidding induced subgraphs isomorphic to `2P_3` or `H`. Finiteness of isomorphism classes is formalized as finiteness of the subtype of `SimpleGraph V /~` up to graph isomorphism satisfying these properties. For any fixed small graph `H` and small `k`, existence and orders of critical graphs are decidably searchable on finite graphs.

### OP-130 · Inclusion of cycle-maximal graphs in edge-extremal graphs at the Turán remainder boundary

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.12109, Sec. 6, third paragraph — *Sharp linear Turán remainders for cycle and edge extremality*

Let $r \ge 3$ be an integer. Define the linear coefficient $\gamma_r$ by $\gamma_3 = 5/18$, $\gamma_4 = 7/32$, and $\gamma_r = 2/(2r+1)$ for $r \ge 5$. Let $T_{n,r}$ denote the complete $r$-partite Turán graph on $n$ vertices with $t_r(n) = e(T_{n,r})$ edges. A finite family of graphs $\mathcal{H}$ with chromatic number $\chi(\mathcal{H}) = r+1$ is called a boundary family if its extremal number satisfies $\operatorname{ex}(n, \mathcal{H}) = t_r(n) + \gamma_r n + O(1)$ as $n \to \infty$. Characterize the boundary families $\mathcal{H}$ for which every cycle-maximal $\mathcal{H}$-free graph is edge-extremal for all sufficiently large $n$, that is, $\operatorname{CEX}(n, \mathcal{H}) \subseteq \operatorname{EX}(n, \mathcal{H})$ for all large $n$.

> The value of the linear coefficient alone therefore does not settle whether a particular boundary family satisfies $\operatorname{CEX}(n,\mathcal{H})\subseteq\operatorname{EX}(n,\mathcal{H})$ . The counterexamples prove failure for some families; determining the boundary families for which the inclusion holds remains open.

*In Lean:* In Lean 4, graphs are represented via `SimpleGraph V` on finite types `V = Fin n`. The Turán graph $T_{n,r}$ can be constructed via balanced partitions of `Fin n` into $r$ independent sets. For a finite family $\mathcal{H}$, $\mathcal{H}$-freeness is expressed as `∀ H ∈ ℋ, IsEmpty (H ↪g G)`. The extremal number $\operatorname{ex}(n, \mathcal{H})$ is the maximum of `G.edgeFinset.card`, while cycle-maximality maximizes the number of simple cycles (equivalence classes of cycle walks `p : G.Walk v v` with `p.IsCycle`). The boundary condition is formalized via asymptotic bounds or explicit constants $C, n_0$. Deciding small cases computationally is feasible for small fixed $n$ and small graphs in $\mathcal{H}$.

### OP-145 · The Almost Stacked Hypothesis for graph pebbling

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.09650, Hypothesis 3.2 — *The Almost Stacked Hypothesis: A Conjectural Analogue of Sjöstrand's Cover Pebbling Theorem*

Let $G$ be a finite connected graph. A configuration $c: V(G) \to \mathbb{N}$ is almost stacked if there is at most one vertex $v_0 \in V(G)$ with $c(v_0) > 1$ (so $c(u) \le 1$ for all $u \ne v_0$). (1) Is the stacking number $\operatorname{stack}(G)$ always equal to the least integer $t \ge 2$ such that every almost stacked configuration of size $t$ on $G$ is stackable? (2) If $G$ is non-bipartite, is the clearing number $\operatorname{clear}(G)$ always equal to the least integer $t \ge 2$ such that every almost stacked configuration of size $t$ on $G$ is clearable?

> $\operatorname{stack}(G)$ is the least integer $t\geq 2$ such that every almost stacked configuration in $\operatorname{Conf}_{t}(G)$ is stackable.    (2)     If $G$ is non-bipartite, then $\operatorname{clear}(G)$ is the least integer $t\geq 2$  such that every almost stacked configuration in $\operatorname{Conf}_{t}(G)$ is clearable.

*Why:* The Almost Stacked Hypothesis is the central conjectural reduction principle proposed in the paper, generalizing the spirit of cover pebbling theorems to stacking and clearing numbers.

*In Lean:* In Lean 4, for a `SimpleGraph V` on `[Fintype V]`, configurations are `V → ℕ`. Define `IsAlmostStacked (c : V → ℕ)` as `∃ v₀, ∀ u ≠ v₀, c u ≤ 1`. Reachability `Pebl G c c'` is the reflexive-transitive closure of pebbling steps along edges. `stackable G c` means reachability to a configuration with support size 1; `clearable G c` means reachability to a configuration of total size 1. The hypothesis states that the thresholds for stacking (on connected graphs) and clearing (on connected non-bipartite graphs) equal the thresholds restricted to almost stacked configurations. Finite cases for small graph orders can be evaluated computationally.

### OP-151 · Tightness of the n^2 edge bound for simple solid bricks of order 2n

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.07733, Theorem 1.2; the paper does not ask it — *The maximum size of simple solid matching covered graphs*

Let $n \\ge 4$ be an integer. A connected graph $G$ is matching covered if every edge belongs to a perfect matching. A matching covered graph is a brick if it is nonbipartite and has no nontrivial tight cuts (equivalently, 3-connected and bicritical). A brick is solid if it has no two vertex-disjoint odd cycles $C_1, C_2$ such that $G - (V(C_1) \\cup V(C_2))$ has a perfect matching. Does there exist, for every integer $n \\ge 4$ (or for any integer $n \\ge 4$), a simple solid brick of order $2n$ with exactly $n^2$ edges? What is the maximum number of edges in a simple solid brick of order $2n$, and what are the extremal graphs?

*Why:* Theorem 1.2 establishes that every simple solid brick of order 2n has at most n^2 edges for n >= 4. However, the authors do not determine whether this bound is tight for any or all n >= 4, nor do they characterize the extremal simple solid bricks. The extremal graphs A_n, B_n, D_n that achieve n^2 + 2 edges in Theorem 1.3 are not bricks because each contains a nontrivial tight cut for n >= 3, and complete bipartite graphs K_{n,n} are bipartite and thus not bricks. Hence, the sharpness of the n^2 bound for simple solid bricks remains open.

*In Lean:* In Lean 4, using Mathlib's `SimpleGraph V` with `[Fintype V]` such that `Fintype.card V = 2 * n` for `n >= 4`. Define a matching covered graph (`∀ e ∈ G.edgeSet, ∃ M : SimpleGraph.IsMatching G, e ∈ M.edgeFinset ∧ M.card * 2 = 2 * n`), a brick (matching covered, 3-connected, bicritical), and solid (no two disjoint odd cycles whose complement has a perfect matching, per Carvalho-Lucchesi-Murty / Lovasz). The question asks: `∀ n ≥ 4, (∃ G : SimpleGraph (Fin (2 * n)), IsSimpleSolidBrick G ∧ G.edgeFinset.card = n ^ 2)`. Small cases (e.g. n = 4) are finite and decidable by exhaustive graph enumeration.

### OP-172 · Classification of uniform hypergraphs satisfying the KNRS property

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.13820, Question 2.1 — *Counting cographs in locally dense graphs*

For $k \ge 3$, which $k$-uniform hypergraphs $F$ satisfy the hypergraph KNRS property? That is, for which $k$-uniform hypergraphs $F$ is it true that for all real numbers $d, \varepsilon > 0$, there exists $\rho > 0$ such that every $(\rho, d)$-dense weighted $k$-graph $H$ on $n$ vertices satisfies $t(F, H) \ge (d^{e(F)} - \varepsilon) n^{v(F)}$? In particular, can one determine necessary and sufficient structural conditions for a $k$-uniform hypergraph to be KNRS, given that having vanishing uniform Turán density is necessary but not sufficient (as demonstrated by the 3-uniform loose triangle)?

> We raise a question about which hypergraphs satisfy the natural hypergraph variant of Conjecture 1.1 .

*In Lean:* A k-uniform hypergraph F is represented on a finite vertex type V as a collection of k-element subsets of V. A weighted k-graph on n vertices is a map H from k-element subsets of Fin n to the unit interval [0, 1]. The weighted homomorphism count t(F, H) is the sum over maps φ : V(F) → Fin n of the product of edge weights H(φ(e)). The denseness condition states that for all U ⊆ Fin n with card(U) ≥ ρ n, t(K_k^(k), H[U]) ≥ d * (card U)^k. The KNRS property for F is a predicate quantifying over d, ε > 0 with an existential ρ > 0. The open problem asks for a structural classification or decidable characterization of which finite k-graphs satisfy this property.

### OP-174 · Spectral analogue of Wegner's conjecture on graph powers

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.13852, Conjecture 6.2 — *Clique and chromatic numbers of graph powers: spectral bounds and anticodes*

Let $k \ge 1$ be an integer and $r \ge 1$ be a real number. For a finite simple graph $G$, let $\lambda_1(G)$ denote the spectral radius of its adjacency matrix, and let $G^k$ denote the $k$-th graph power of $G$, where distinct vertices are adjacent if and only if their shortest-path distance in $G$ is at most $k$. Define $\omega_\lambda(k, r) := \max_{\lambda_1(G) \le r} \omega(G^k)$ and $\chi_\lambda(k, r) := \max_{\lambda_1(G) \le r} \chi(G^k)$, where the maximum is over all finite simple graphs $G$ with $\lambda_1(G) \le r$, and $\omega$ and $\chi$ are the clique number and chromatic number respectively. Does the equality $\omega_\lambda(k, r) = \chi_\lambda(k, r)$ hold for all $k \ge 1$ and all real $r \ge 1$?

> For any integer $k\geq 1$ and real number $r\geq 1$ , we have    $\omega_{\lambda}(k,r)=\chi_{\lambda}(k,r).$

*In Lean:* Can be stated in Lean using Mathlib's `SimpleGraph`, `SimpleGraph.cliqueNum`, `SimpleGraph.chromaticNumber`, and the adjacency matrix eigenvalues from `SimpleGraph.AdjMatrix` / `Matrix.spectral`. The graph power $G^k$ is defined by `G.dist u v ≤ k ∧ u ≠ v`. Small cases for fixed small graphs can be evaluated by computational search.

### OP-176 · Upper bound of ceil(n/2) on the fault-tolerant metric dimension of maximal outerplanar graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.13374, Sec. 4, Open problem 4 — *On the fault-tolerant metric dimension of maximal outerplanar graphs*

Let $G = (V, E)$ be a connected simple graph. For vertices $u, v \in V$, let $d(u, v)$ denote the shortest-path distance. A subset $W \subseteq V$ is a resolving set of $G$ if for every pair of distinct vertices $x, y \in V$, there exists $w \in W$ such that $d(w, x) \ne d(w, y)$. A resolving set $W$ is fault-tolerant if for every $w \in W$, $W \setminus \{w\}$ is also a resolving set of $G$. The fault-tolerant metric dimension $\beta'(G)$ is the minimum cardinality of a fault-tolerant resolving set of $G$. A maximal outerplanar graph (MOP) is a simple graph admitting a planar embedding where all vertices lie on the boundary of the unbounded face and every interior face is a 3-cycle. For every maximal outerplanar graph $G$ of order $n \ge 7$, is $\beta'(G) \le \lceil n/2 \rceil$?

> Prove or disprove that $\beta^{\prime}(G)\leq\left\lceil\frac{n}{2}\right\rceil$ , for every MOP $G$ of order $n\geq 7$ .

*In Lean:* Can be formalized using `SimpleGraph` and the shortest-path metric `SimpleGraph.dist`. A maximal outerplanar graph can be defined via 2-trees or as a triangulated polygon (a simple graph with a Hamiltonian cycle whose internal chords do not cross). A fault-tolerant resolving set is a `Finset V` such that for every `w ∈ W`, `W \ {w}` resolves all vertex pairs. For small n, deciding whether all MOPs satisfy the bound can be done by finite search over triangulations.

### OP-188 · Two-frugal coloring bound of Delta + 5 for planar graphs of maximum degree 6 and 7

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.12640, Sec. 4 — *Frugal coloring in planar graphs with maximum degree 4 and 5*

Let $G$ be a finite simple planar graph with maximum degree $\Delta \in \{6, 7\}$. A proper vertex coloring of $G$ is called $2$-frugal if no color appears more than twice in the open neighborhood of any vertex of $G$. Does every such planar graph admit a $2$-frugal coloring using at most $\Delta + 5$ colors (that is, at most 11 colors when $\Delta = 6$, and at most 12 colors when $\Delta = 7$)?

> The next step in the context of this paper would be to resolve Problem 1.2 for the remaining two maximum degrees, that is, $\Delta\in\{6,7\}$ . We think this may be even more involved than the case $\Delta=5$ .

*In Lean:* Let `G : SimpleGraph V` be a finite graph on a fintype `V`. A proper vertex coloring `c : G.Coloring (Fin k)` is 2-frugal if for all `v : V` and `a : Fin k`, `{u ∈ G.neighborFinset v | c u = a}.card ≤ 2`. Planarity can be formulated via forbidden topological minors (Kuratowski) or combinatorial embeddings. The statement asserts that for Δ ∈ {6, 7}, any planar graph with `G.maxDegree ≤ Δ` satisfies `∃ c : G.Coloring (Fin (Δ + 5)), IsTwoFrugal c`. Finite instances are decidable via SAT encodings.

### OP-189 · Two-frugal coloring bound for planar graphs of maximum degree at least 8

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.12640, Sec. 4, Problem 4.1 — *Frugal coloring in planar graphs with maximum degree 4 and 5*

Let $G$ be a finite simple planar graph with maximum degree $\Delta \geq 8$. A proper vertex coloring of $G$ is $2$-frugal if no color appears more than twice in the open neighborhood of any vertex. Does every such planar graph admit a $2$-frugal coloring using at most $\lfloor \frac{3\Delta}{2} \rfloor + 1$ colors?

> The next step in the context of this paper would be to resolve Problem 1.2 for the remaining two maximum degrees, that is, $\Delta\in\{6,7\}$ . We think this may be even more involved than the case $\Delta=5$ . In the light of Conjecture 1.1 , the following problem is also natural.

*In Lean:* Let `G : SimpleGraph V` be a finite planar graph with `G.maxDegree ≤ Δ` where `Δ ≥ 8`. The statement asserts that `G` admits a 2-frugal coloring using at most `Nat.floor (3 * Δ / 2) + 1` colors. Planarity requires a graph planarity predicate. Finite small instances can be tested by computational search / SAT solvers.

### OP-209 · Tuza's conjecture for graphs of maximum degree at most 11

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.15269, Sec. 6 — *Tuza's Conjecture for Graphs of Maximum Degree at Most 10*

Let $G = (V, E)$ be a finite simple graph with maximum degree $\Delta(G) \le 11$. Let $\nu(G)$ denote the maximum number of pairwise edge-disjoint triangles in $G$, and let $\tau(G)$ denote the minimum size of an edge set $T \subseteq E$ such that every triangle in $G$ contains at least one edge in $T$ (i.e., $G - T$ is triangle-free). Does every such graph satisfy $\tau(G) \le 2\nu(G)$?

> The next natural step is to show Tuza’s conjecture for $\Delta\leq 11$ . The same reduction framework applies, but we need a way to handle subcubic links on $11$ vertices, more disconnected endpoint links, and bigger cover costs.

*Why:* The paper settles Tuza's conjecture for graphs of maximum degree at most 10, leaving the case Delta = 11 as the immediate open degree threshold.

*In Lean:* In Lean 4, this can be stated using Mathlib's `SimpleGraph V` on a finite vertex type `[Fintype V] [DecidableEq V]`. A triangle in a simple graph `G` can be formalized as a 3-clique (a subset `t : Finset V` with `t.card = 3` and `G.IsClique t`). Two triangles are edge-disjoint if their intersection contains at most one vertex (so they share no edge). The triangle packing number `ν(G)` is the maximum cardinality of a set of pairwise edge-disjoint triangles in `G`. The triangle covering number `τ(G)` is the minimum cardinality of an edge set `T ⊆ G.edgeSet` such that the subgraph with edges `G.edgeSet \ T` contains no triangle. The maximum degree condition is `G.maxDegree ≤ 11`. For each fixed finite graph, the condition `τ(G) ≤ 2 * ν(G)` is decidable by finite computation, but the conjecture asserts this universally for all graphs of maximum degree at most 11.

*Nodes:* `simple_graph_triangle_cover_number_le_two_mul_packing_number_of_max_degree_le_eleven` (statement)

### OP-213 · Tractability frontier of degenerate graph partitioning

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.14374, Sec. 1, after Thm 3 (lines 175-177) — *Greedy Coloring and Simple Exponential Strengthenings of Brooks-Type Theorems*

Let $s \ge 2$ and let $p = (p_1, \ldots, p_s)$ be non-negative integers. For a finite graph $G$, a $p$-degenerate partition is a partition of $V(G)$ into $s$ sets $V_1, \ldots, V_s$ such that each induced subgraph $G[V_i]$ has degeneracy at most $p_i$. What is the computational complexity of determining whether a graph $G$ of maximum degree $\Delta$ admits a $p$-degenerate partition, for degrees $\Delta$ in the range $\sum_{i=1}^s p_i + s < \Delta < \sum_{i=1}^s p_i + s - 1 + f_{\min}$? In particular, for $s=2$ and $p=(1,1)$ (partition into two forests), is determining whether a graph of maximum degree $\Delta = 4$ admits such a partition polynomial-time solvable or NP-complete?

> Abu-Khzam, Feghali, and Heggernes [ 1 ] gave evidence to this effect by showing that for some combinations of parameters, determining the existence of even one partition is NP -complete. They then posed it as an open direction to determine the tractability frontier.

*Why:* The paper proves that p-Degenerate Partitioning is NP-complete when Δ ≥ s - 1 + ∑ p_i + f_min where f_min = Θ(k) from k-colorability, while Borodin (1976) and Bollobás-Manvel (1979) established existence of a valid partition whenever ∑ p_i ≥ Δ - s. The tractability status in the intermediate gap remains open.

*In Lean:* Given `s : ℕ` with `s ≥ 2` and a vector `p : Fin s → ℕ`, define the decision problem `p_degenerate_partitioning (Δ : ℕ)`: given a finite simple graph `G` with `SimpleGraph.maxDegree G ≤ Δ`, does there exist a partition of `V` into `s` sets `V_i` such that each induced subgraph `G[V_i]` is `p_i`-degenerate? The open question asks for the exact boundary value of `Δ` separating polynomial-time solvability from NP-completeness.

### OP-214 · Sharp exponential lower bound base for Delta-list coloring

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.14374, Sec. 1, after Thm 2 and Sec. 3.2; the paper does not ask it — *Greedy Coloring and Simple Exponential Strengthenings of Brooks-Type Theorems*

Let $G$ be a connected simple graph with maximum degree $\Delta \ge 3$ that is not a complete graph. For any list assignment $L : V(G) \to 2^{\mathbb{N}}$ such that $|L(v)| \ge \Delta$ for all $v \in V(G)$, does $G$ admit at least $\Delta^{\frac{|V(G)|(\Delta-2)}{2(\Delta-1)}}$ proper list colorings $\phi$ (i.e. proper colorings with $\phi(v) \in L(v)$ for all $v$)?

*Why:* For ordinary proper Δ-coloring, Dong and Koh (2010) proved an exponential lower bound with base Δ^((Δ-2)/(2Δ-2)). The paper establishes that list coloring with lists of size Δ also has exponentially many colorings using greedy coloring, but with a base of only (⌊(Δ-q)/2⌋ + 1)^(q/(Δ+q)), which yields at best 2^((Δ-2)/(2Δ-2)) when q = Δ - 2. It remains open whether the optimal base for list coloring matches the Dong-Koh base for ordinary coloring.

*In Lean:* Defined using `SimpleGraph`, `SimpleGraph.Coloring`, and list assignments `L : V → Finset ℕ` with `∀ v, Δ ≤ (L v).card`. The theorem asks whether for every connected `G` with `maxDegree G ≤ Δ` that is not a clique, the number of list colorings `φ` with `∀ v, φ v ∈ L v` is at least `(Δ : ℝ) ^ ((|V| * (Δ - 2)) / (2 * (Δ - 1)))`. For fixed small graphs, this is decidable by exhaustive search.

### OP-215 · Extremal odd antihole characterization for odd-hole-free critical graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.14241, Conjecture 3 — *Restricting Odd Antiholes in Critical Graphs via List Coloring*

Let $k \ge 3$ and $\Delta \ge k$ be integers. Let $G$ be a finite simple graph. Suppose that $G$ is $k$-critical (that is, its chromatic number is $\chi(G) = k$ and $\chi(G - v) < k$ for every vertex $v \in V(G)$), has maximum degree $\Delta$, and contains no odd holes (no induced cycles of odd length at least 5). If $G$ contains an odd antihole of length $2(\Delta-k)+7$ (an induced subgraph isomorphic to the complement of a cycle of length $2(\Delta-k)+7$), must $G$ be isomorphic to $\overline{C_{2(\Delta-k)+7}}$?

> Let $G$ be an odd-hole-free $k$ -critical graph with maximum degree $\Delta$ . If $G$ contains an odd antihole of length $2(\Delta-k)+7$ , then $G=\overline{C_{2(\Delta-k)+7}}$ .

*Why:* Extends the known characterization for Delta = k to all Delta >= k. The authors verify this conjecture for Delta <= k and Delta >= 2k - 5, leaving open the intermediate range k < Delta < 2k - 5, where the smallest open case is (k, Delta) = (7, 8).

*In Lean:* In Lean 4 / Mathlib, a finite simple graph is modeled by `SimpleGraph V` with `[Fintype V]` and `[DecidableEq V]`. The chromatic number is `SimpleGraph.chromaticNumber`, and $k$-criticality means `G.chromaticNumber = k` and `∀ v : V, (G.deleteVert v).chromaticNumber < k`. Odd holes are induced subgraphs isomorphic to `SimpleGraph.cycleGraph n` with odd $n \ge 5$, and odd antiholes are induced subgraphs whose complement is an odd cycle. For fixed small values such as $(k, \Delta) = (7, 8)$, counterexample search or verification on small graphs is decidable by exhaustive generation or SAT encoding.

### OP-224 · Limit of the proportion of sustainable trees as the order grows

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.17078, Open Problem 6.3 — *Sustainable trees*

For each integer $n \ge 3$, let $s_n$ be the number of isomorphism classes of sustainable trees on $n$ vertices, and let $t_n$ be the number of isomorphism classes of unlabelled trees on $n$ vertices. Define $\alpha_n = s_n / t_n$. Let $\rho \approx 0.33832185$ be the radius of convergence of the generating function of unlabelled trees. Does the sequence $(\alpha_n)_{n \ge 3}$ converge to $1 - \rho \approx 0.661$? In particular, is $\liminf_{n \to \infty} \alpha_n > 0$?

> Does the sequence $(\alpha_{n})$ converge and has limit $1-\rho\approx 0.661$ ? More basically, is    $\liminf_{n\to\infty}\alpha_{n}>0?$

*In Lean:* In Lean 4, this requires asymptotic analysis and generating functions for unlabelled trees. Mathlib does not currently formalize the asymptotic counting of unlabelled trees. The values of $s_n$ and $t_n$ for small $n$ (such as $n ≤ 18$, as computed in the paper) can be computed algorithmically by tree enumeration and spectral radius comparisons.

### OP-229 · Upper bound of 2Delta - 1 on the rich-neighbor chromatic index of non-exceptional connected graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16446, Conjecture 13 — *The rich-neighbor chromatic index is linear in the maximum degree*

Let $G$ be a finite connected simple graph with maximum degree $\Delta = \Delta(G) \ge 2$. Suppose $G$ is not isomorphic to any of the five exceptional regular graphs $C_4$, $C_7$, $K_4$, $K_{2,2,2}$, or $K_6$ (each of which satisfies $\chi_{\mathrm{rn}}'(G) = 2\Delta$). Does $G$ satisfy $\chi_{\mathrm{rn}}'(G) \le 2\Delta - 1$, where $\chi_{\mathrm{rn}}'(G)$ is the rich-neighbor chromatic index (the minimum number of colors in a proper edge-coloring in which every non-isolated edge is adjacent to at least one rich edge)?

> Every connected graph $G$ with $\Delta=\Delta(G)\geq 2$  which is not exceptional satisfies    $\chi_{\mathrm{rn}}^{\prime}(G)\leq 2\Delta-1.$

*Why:* Observation 1 proves that every d-regular graph with d ≥ 2 satisfies chi'_rn(G) ≥ 2d - 1, making 2Delta - 1 tight. The five exceptional graphs require 2Delta colors. The conjecture holds for Delta = 2 and specializes for Delta = 3 to the known subcubic conjecture.

*In Lean:* In Lean 4 using Mathlib's SimpleGraph: define proper edge-colorings, rich edges (edges whose incident edges have all-distinct colors), and rich-neighbor edge-colorings. Define chi_rn G as the chromatic index for rich-neighbor coloring. Formalize the five exceptional graphs C4, C7, K4, K_{2,2,2}, and K6. The conjecture states: for every finite connected simple graph G with maxDegree G ≥ 2 not isomorphic to any of the five exceptional graphs, chi_rn G ≤ 2 * maxDegree G - 1. Decidable on finite graphs by SAT or exhaustive search.

### OP-290 · Chromatic-choosability of claw-free perfect graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.16258, Sec. 1, lines 126-128 — *Elementary graphs are chromatic-choosable*

Let $G$ be a finite simple claw-free perfect graph (that is, $G$ contains no induced $K_{1,3}$ and every induced subgraph $H \subseteq G$ satisfies $\chi(H) = \omega(H)$). Does every such graph satisfy $\chi_\ell(G) = \chi(G)$ (and thus $\chi_\ell(G) = \chi(G) = \omega(G)$)?

> and raised the question whether all claw-free perfect graphs are chromatic choosable and settled the case of $4$ -colorable elementary graphs [ 8 ] .

*In Lean:* Represent $G$ as a `SimpleGraph V`. The claw-free property is expressible as no induced $K_{1,3}$. A graph is perfect if for every induced subgraph $H$, its chromatic number equals its clique number. By the Strong Perfect Graph Theorem, this is equivalent to having no induced odd cycles of length at least 5 and no induced complements of odd cycles of length at least 5. Choice number $\chi_\ell(G)$ would be formalized via list assignments. Decidability for small finite graphs holds by finite exhaustive search.

### OP-293 · Existence of a (5:2)-coloring in every 4-regular graph

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.19450, Theorem 1.3; the paper does not ask it — *Every cubic graph has four total dominating sets covering each vertex at most twice*

Let G be a finite simple 4-regular graph. Does G always admit a (5:2)-coloring, that is, a map c from the vertex set V(G) to the 2-subsets of {1, 2, 3, 4, 5} such that for every vertex v of G, the union of the color sets of the neighbors of v equals {1, 2, 3, 4, 5}, or equivalently, five total dominating sets of G such that every vertex belongs to at most two of them?

*Why:* Theorem 1.3 settles the degree-3 case by proving that every cubic graph admits four total dominating sets covering each vertex at most twice, which Proposition 2.1 shows is equivalent to having a (4:2)-coloring. For degree r = 4, the natural analogue asks whether every 4-regular graph admits five total dominating sets covering each vertex at most twice, or equivalently a (5:2)-coloring. While the 1992 theorem on uniform regular hypergraphs establishes that every 4-regular graph has two disjoint total dominating sets (yielding five total dominating sets covering each vertex at most three times), reducing the vertex coverage from three to two remains open.

*In Lean:* Represent G as `SimpleGraph V` with `[Fintype V] [DecidableEq V]` and `(hreg : ∀ v, G.degree v = 4)`. A total dominating set is `T : Finset V` such that `∀ v, ∃ u ∈ T, G.Adj v u`. A (5:2)-coloring is `c : V → Finset (Fin 5)` such that `∀ v, (c v).card = 2` and `∀ v, (⋃ u ∈ G.neighborFinset v, c u) = Finset.univ`. For small fixed 4-regular graphs (such as K_5 or K_{4,4}), existence is decidable by exhaustive search (`decide`).

### OP-311 · Minimality of order 34 for planar hypohamiltonian graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21210, Conjecture 1.6 — *Local modifications in planar hypohamiltonian graphs*

A simple undirected graph G = (V, E) is hypohamiltonian if G is not Hamiltonian (contains no Hamiltonian cycle), but for every vertex v in V, the vertex-deleted subgraph G - v is Hamiltonian. A graph is planar if it admits an embedding in the plane with no crossing edges. Is 34 the minimum order of a planar hypohamiltonian graph? That is, does every planar hypohamiltonian graph have at least 34 vertices?

> Further, we conjecture that among planar hypohamiltonian graphs, Tsai’s 34 vertex examples are the smallest order.

*In Lean:* In Lean 4, Mathlib provides `SimpleGraph` and `SimpleGraph.IsHamiltonian` in `Mathlib.Combinatorics.SimpleGraph.Hamiltonian`. A hypohamiltonian graph is defined by `def IsHypohamiltonian (G : SimpleGraph V) : Prop := ¬ G.IsHamiltonian ∧ ∀ v : V, (G.induce {v}ᶜ).IsHamiltonian`. Graph planarity is not yet in Mathlib and would need defining (e.g., via topological embeddings in ℝ² or forbidden minors K₅ and K₃,₃ via Wagner's or Kuratowski's theorem). The conjecture is stated as: for any finite planar graph G, if G is hypohamiltonian, then `Fintype.card V ≥ 34`. For any fixed small order, planarity and hypohamiltonicity are finite and decidable by computation (`decide` on a computable mirror).

### OP-323 · Conjecture that the rich-neighbor chromatic index is at most twice the chromatic index

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21036, Conjecture 4.1 — *Linear bounds for rich-neighbor edge-colorings*

Let $G$ be a finite loopless multigraph. An edge in a proper edge-coloring of $G$ is called rich if all edges adjacent to it receive pairwise distinct colors. A proper edge-coloring is a rich-neighbor edge-coloring if every non-isolated edge of $G$ is adjacent to at least one rich edge. The rich-neighbor chromatic index $\chi'_{\mathrm{rn}}(G)$ is the minimum number of colors in a rich-neighbor edge-coloring of $G$. Is it true that every loopless multigraph $G$ satisfies $\chi'_{\mathrm{rn}}(G) \le 2\chi'(G)$, where $\chi'(G)$ denotes the chromatic index of $G$?

> Theorem 1.1 gives $\chi^{\prime}_{\mathrm{rn}}(G)\leq 3\chi^{\prime}(G)$ for every multigraph $G$ . We conjecture that the factor three can be reduced to two.

*In Lean:* Stated using multigraphs or `SimpleGraph V` in Mathlib. A proper edge-coloring is `c : E -> C`. An edge `e` is rich if `c` restricted to the set of edges adjacent to `e` is injective. A rich-neighbor edge-coloring requires every non-isolated edge to be adjacent to a rich edge; $\chi'_{\mathrm{rn}}(G)$ is the minimum number of colors. The chromatic index $\chi'(G)$ is the minimum colors in a proper edge-coloring. The conjecture states $\chi'_{\mathrm{rn}}(G) \le 2\chi'(G)$ for every loopless multigraph $G$. Finite cases can be verified by SAT or exhaustive search.

### OP-379 · Antisymmetric Z_5-flows in fixed orientations of 8-edge-connected graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.07034, Sec. 4.4, after Table 2 — *Graphic additive bases and graph flows*

Let G = (V, E) be a finite multigraph with edge-connectivity at least 8. For every orientation of the edges of G, does there exist an antisymmetric circulation over the additive group Z/5Z, meaning a function f : E -> Z/5Z with non-zero net divergence zero at every vertex such that for every edge e in E, f(e) does not equal 0 and f(e) does not equal -f(e) (equivalently, f(e) in {1, 2} under standard identification of Z/5Z)?

> The conjecture in [ 9 , Conjecture 14] asks for an antisymmetric $\mathbb{Z}_{5}$ -flow in every orientation of an eight-edge-connected graph; our bound is ten.

*Why:* The paper proves that 10-edge-connected graphs admit an antisymmetric Z_5-flow in every orientation (improving the earlier bound of 12), leaving open whether 8-edge-connectivity suffices as conjectured in the literature.

*In Lean:* Represent a multigraph G = (V, E) with vertex and edge types [Fintype V] [Fintype E] and incidence map inc : E -> V x V. An orientation chooses a direction for each edge e in E. A flow over ZMod 5 is an assignment f : E -> ZMod 5 such that the net incoming minus outgoing flow at each vertex is 0. Antisymmetric means f(e) is in {1, 2} for all e in E. Edge-connectivity can be expressed via min-cut: for every nonempty proper subset S of V, the number of crossing edges is at least 8. The statement asks if for every such graph and every fixed orientation of E, an antisymmetric flow exists.

### OP-382 · Size Ramsey numbers of star forests with at least three components

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.25958, Sec. 4 — *Size Ramsey numbers of star forests with two components on one side*

Let $s, t \ge 3$ be integers, and let $n_1 \ge \cdots \ge n_s \ge 1$ and $m_1 \ge \cdots \ge m_t \ge 1$ be non-increasing sequences of positive integers. Is the size Ramsey number of the disjoint union of stars $\bigsqcup_{i=1}^s K_{1, n_i}$ versus $\bigsqcup_{j=1}^t K_{1, m_j}$ equal to $\sum_{k=2}^{s+t} \ell_k$, where $\ell_k = \max_{i+j=k} \{n_i + m_j - 1\}$?

> It remains to extend the lower bound argument to arbitrary pairs of star forests each having at least three components.

*Why:* This settles the remaining open case of the star forest conjecture (Erdős Problem #561) posed by Burr, Erdős, Faudree, Rousseau, and Schelp in 1978. The paper resolves all cases where one forest has at most two components; the case where both have at least three components is the remaining hurdle.

*In Lean:* Represent star forests as disjoint sums of star graphs (`SimpleGraph.sum`). The size Ramsey arrow G → (F, H) is formalized as: for every 2-coloring `c : G.edgeSet → Bool`, there exists a subgraph isomorphic to F with all edges false or H with all edges true. The size Ramsey number is the infimum/minimum of `G.edgeFinset.card` over finite simple graphs arrowing (F, H). The anti-diagonal maximum sum formula is computable on finite integer sequences. Small cases (such as s = t = 3 with components of sizes 1 or 2) have small vertex numbers and can be investigated computationally.

### OP-419 · Bounded-order regular subgraphs from average degree above the Turán exponent for odd degrees

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.26763, Sec. 5, paragraph 2 — *Small subgraphs of large minimum degree*

Let $s \ge 5$ be an odd integer and let $\varepsilon > 0$. Do there exist constants $t = t(s, \varepsilon)$ and $n_0 = n_0(s, \varepsilon)$ such that every finite simple graph on $n \ge n_0$ vertices with average degree at least $n^{1 - 2/s + \varepsilon}$ contains an $s$-regular subgraph on at most $t$ vertices?

> As a less ambitious goal, it would already be interesting to prove the strengthening of Theorem 1.2 where a bounded-order $s$ -regular subgraph is found.

*Why:* Theorem 1.2 finds a bounded-order subgraph of minimum degree at least s, but does not guarantee that the subgraph is s-regular. This was previously known for even s and for s = 3.

*In Lean:* Stated in Lean using `SimpleGraph V` for `[Fintype V]`. The average degree condition is `(2 * G.edgeFinset.card : Real) / Fintype.card V \ge (Fintype.card V : Real) ^ (1 - 2/s + \varepsilon)`. An s-regular subgraph is a subgraph `H \le G` whose degree function satisfies `\forall v \in V(H), H.degree v = s` and `V(H).card \le t`.

### OP-441 · Dependence on k of the achromatic number of k-th power Paley graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27510, after Theorem 1.1 — *The achromatic number of Paley graphs, Peisert graphs, and related Cayley graphs*

Let $k \geq 3$ be an integer. For a prime power $q$ with $q \equiv 1 \pmod{2k}$, let $G_k(q)$ denote the $k$-th power Paley graph with vertex set $\mathbb{F}_q$, where distinct vertices $x, y$ are adjacent if and only if $x - y$ is a non-zero $k$-th power in $\mathbb{F}_q$. Determine the asymptotic dependence on $k$ of the leading coefficient of $q$ in the achromatic number $\chi_a(G_k(q))$, that is, determine the asymptotic behavior as $k \to \infty$ of $c(k) = \lim_{q \to \infty, q \equiv 1 \pmod{2k}} \frac{\chi_a(G_k(q))}{q}$ (or of the upper and lower limits). Specifically, determine whether $c(k) = \Theta(1/k)$, $c(k) = \Theta(1/\sqrt{k})$, or $c(k) = \Theta(k^{-\alpha})$ for some intermediate exponent $1/2 < \alpha < 1$.

> Theorem 1.1 shows that $\chi_{a}(G_{k}(q))$ is linear in $q$ , but does not determine the dependence on $k$ . The coefficient of $q$ in the lower bound is $\frac{q}{k}$ and in the upper bound it is $\frac{1}{\sqrt{k}}$ . For $k\geq 3$ , finding the correct coefficient of $q$ is an open problem.

*In Lean:* In Lean 4 / Mathlib, k-th power Paley graphs can be formalized over a finite field F = GaloisField p m with q = p^m elements where q ≡ 1 [MOD 2*k], defining adjacency as `x - y ∈ (setOf fun z : F => ∃ w ≠ 0, w^k = z)`. The achromatic number `SimpleGraph.achromaticNumber G` can be defined as the supremum of `Fintype.card α` over proper colorings `c : G.Coloring α` such that every pair of distinct colors is joined by an edge. The question asks for the asymptotic behavior of `chi_a(G_k(q)) / q` as k grows. Small instances for fixed k and q can be evaluated by computational search.

### OP-450 · Characterization of graphs whose every blowup is recolorable

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27527, Sec. 8 — *Frozen colorings and recolorability of blowups*

Give a full structural or forbidden-induced-subgraph characterization of all finite simple graphs $G$ such that every clique blowup $G(w)$ (with positive integer vertex weights $w : V(G) \to \mathbb{N}^+$) is recolorable, meaning that for every weight function $w$ and every integer $k \ge \chi(G(w)) + 1$, the $k$-reconfiguration graph $R_k(G(w))$ of proper $k$-colorings is connected.

> The remaining open problem is to characterize the graphs $G$ for which every blowup of $G$ is recolorable. We believe that this unique structural restriction will lead to the final outcome.

*In Lean:* Represent a finite simple graph $G$ as `SimpleGraph V` with `[Fintype V] [DecidableEq V]`. For a positive integer weighting $w : V \to \mathbb{N}^+$, define the clique blowup $G(w)$ on vertex type `Σ v : V, Fin (w v)` with adjacency $(u, i) \sim (v, j)$ if $(u = v \land i \ne j) \lor G.\text{Adj } u \, v$. Define the reconfiguration graph $R_k(H)$ on `H.Coloring (Fin k)` where two colorings are adjacent if they differ on exactly one vertex. Recolorable means `R_k(H).Connected` for all $k \ge H.\chi + 1$. For any fixed finite graph and small weights, recolorability is decidable by exhaustive search on the state graph.

### OP-466 · Convexity of the standardized Laplacian eigenvalue region for orders n >= 5

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.14100, Sec. 7.3, Question 2 — *Digraph Laplacian spectra: The 2005 polygon conjecture fails for all orders above four*

For an integer $n \ge 5$, let $\mathcal{L}_n$ be the set of all real $n \times n$ matrices $\widetilde{L} = (\ell_{ij})_{i,j=1}^n$ satisfying $\sum_{j=1}^n \ell_{ij} = 0$ for all $i \in \{1, \dots, n\}$ and $-\frac{1}{n} \le \ell_{ij} \le 0$ for all $i \ne j$. Let $\Lambda_n = \bigcup_{\widetilde{L} \in \mathcal{L}_n} \sigma(\widetilde{L}) \subset \mathbb{C}$ be the set of all complex eigenvalues of matrices in $\mathcal{L}_n$. Is $\Lambda_n$ a convex subset of $\mathbb{C}$? Equivalently, is the upper boundary curve $\eta_n: [0, 1] \to [0, \infty)$ concave?

> Describe $\Lambda_{n}$ for $n\geq 5$ . Is it convex $?$ Which digraphs realize its boundary near $[\lambda_{1},\lambda_{2}]$ , in the spirit of Kirkland–Šmigoc’s [ 11 ] description of the matrices realizing $\partial\Theta_{n}?$ Do Hamiltonian cycles with chords, as in Section 5 , and twin structures suffice $?

*Why:* While the paper shows that $\Lambda_n$ strictly exceeds the convex polygon $S_n$ for every $n \ge 5$, it remains an open question whether $\Lambda_n$ itself is convex.

*In Lean:* Defined as `Convex ℝ (Λ n)` where `Λ n : Set ℂ` is the set of all `z : ℂ` such that `z ∈ spectrum ℂ (L.map (algebraMap ℝ ℂ))` for some `L : Matrix (Fin n) (Fin n) ℝ` satisfying the standardized Laplacian conditions. A counterexample would be certified by providing two matrices in `ℒ_n` and eigenvalues `z₁, z₂` whose convex combination is proven to have positive distance from all spectra in `ℒ_n`.

### OP-489 · Uniform Boundedness of Shortest Optimal Strategy Length for Graph Water Transport on Paths

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.31499, Section 1; the paper does not ask it — *Water Transport on 3-Spiders: Unbounded Lengths of Shortest Optimal Strategies*

Does there exist an absolute constant $C \in \mathbb{N}$ such that for every finite path graph $P_n$ on $n$ vertices, every target vertex $x \in V(P_n)$, and every nonnegative initial weight function $\omega: V(P_n) \to \mathbb{R}_{\ge 0}$, the minimum number of connected-set averaging operations $t(P_n, x, \omega)$ required to attain the maximum reachable weight at $x$ satisfies $t(P_n, x, \omega) \le C$?

*Why:* The paper establishes that the lengths of shortest optimal strategies in graph water transport cannot be bounded uniformly across graphs of maximum degree 3, disproving uniform boundedness for maximum degree at least 3. The lowest degree case where graph structure is nontrivial is maximum degree 2, corresponding to paths. While finite optimal strategies are known to exist for all paths, it remains open whether there is a uniform upper bound on the number of operations needed on paths, independent of path length and initial weights.

*In Lean:* In Lean 4, a path graph can be formalized using Mathlib's `SimpleGraph.pathGraph n`. An averaging operation replaces weights on a connected subgraph (an interval of vertices) by their arithmetic mean. The reachable weights after at most k operations are defined inductively. The conjecture asserts `∃ C : ℕ, ∀ (n : ℕ) (x : Fin n) (ω : Fin n → ℝ), (∀ v, 0 ≤ ω v) → t (SimpleGraph.pathGraph n) x ω ≤ C`. Finite cases for small n and rational weights can be investigated computationally by polytope vertex enumeration over reachable reverse profiles.

### OP-526 · Distinguishing Caterpillars by the Fourth Principal Specialization of the t-Chromatic Symmetric Function

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.31785, Conjecture 6.1 — *Principal specializations of the $t$-chromatic symmetric function*

Let $T$ and $T'$ be two finite caterpillars (trees whose non-leaf vertices induce a path). Let $\mathsf{ps}_4(Z_T(\mathbf{x}; t)) \in \mathbb{Z}[q, t]$ denote the 4th principal specialization of the $t$-chromatic symmetric function, defined by $\mathsf{ps}_4(Z_T(\mathbf{x}; t)) = \sum_{\kappa} q^{\sum_{v \in V(T)} \kappa(v)} t^{|\kappa(V(T))|}$, where the sum ranges over all proper vertex colorings $\kappa : V(T) \to \{0, 1, 2, 3\}$. Is it true that $T \cong T'$ if and only if $\mathsf{ps}_4(Z_T(\mathbf{x}; t)) = \mathsf{ps}_4(Z_{T'}(\mathbf{x}; t))$?

> However, we have been unable to find two nonisomorphic caterpillars with the same $\mathsf{ps}_{4}(Z_{T}(\mathbf{x};t))$ .

*In Lean:* In Lean 4, trees and caterpillars can be defined using `SimpleGraph` from Mathlib (`SimpleGraph.IsTree`, and caterpillars as trees where contracting leaves yields a path graph `SimpleGraph.isPathGraph`). A proper 4-coloring is a function `V → Fin 4` satisfying `G.Adj u v → κ u ≠ κ v`. The polynomial `ps₄` can be defined in `Polynomial (Polynomial ℕ)` or as a `Finsupp (ℕ × ℕ) ℕ` mapping `(sum, num_colors) ↦ count`. For any fixed caterpillar order $n \le 25$, this is decidable by exhaustive computation (`decide`).

### OP-527 · Distinguishing Caterpillars by the Fourth Principal Specialization of the Chromatic Symmetric Function

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.31785, Conjecture 6.2 — *Principal specializations of the $t$-chromatic symmetric function*

Let $T$ and $T'$ be two finite caterpillars. Let $\mathsf{ps}_4(X_T(\mathbf{x})) \in \mathbb{Z}[q]$ denote the 4th principal specialization of Stanley's chromatic symmetric function, given by $\mathsf{ps}_4(X_T(\mathbf{x})) = \sum_{\kappa} q^{\sum_{v \in V(T)} \kappa(v)}$, where the sum ranges over all proper vertex colorings $\kappa : V(T) \to \{0, 1, 2, 3\}$. Is it true that $T \cong T'$ if and only if $\mathsf{ps}_4(X_T(\mathbf{x})) = \mathsf{ps}_4(X_{T'}(\mathbf{x}))$?

> In fact, we have been unable to find two nonisomorphic trees with fewer than 26 vertices that have the same $\mathsf{ps}_{4}(X_{T}(\mathbf{x}))$ .

*In Lean:* Can be represented using Mathlib's `SimpleGraph` and `Polynomial ℕ`. For each finite caterpillar $T$, the polynomial `ps₄(X_T)` is $\sum_{\kappa : \text{proper 4-coloring}} q^{\sum_{v} \kappa(v)}$. Small instances (such as verifying on all non-isomorphic caterpillars on up to 25 vertices) are finite and decidable by computation (`decide`).

### OP-528 · Distinguishing Trees of Bounded Order by the Principal Specialization of the t-Chromatic Symmetric Function

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.31785, Conjecture 6.3 — *Principal specializations of the $t$-chromatic symmetric function*

For each integer $n \ge 2$, let $\mathcal{T}_n$ be the family of all finite trees with at most $n$ vertices. For any tree $T$, let $\mathsf{ps}_n(Z_T(\mathbf{x}; t)) \in \mathbb{Z}[q, t]$ be the $n$-th principal specialization of the $t$-chromatic symmetric function, defined by $\mathsf{ps}_n(Z_T(\mathbf{x}; t)) = \sum_{\kappa : V(T) \to \{0, 1, \dots, n-1\} \text{ proper}} q^{\sum_{v \in V(T)} \kappa(v)} t^{|\kappa(V(T))|}$. Is it true that for all $T, T' \in \mathcal{T}_n$, $T \cong T'$ if and only if $\mathsf{ps}_n(Z_T(\mathbf{x}; t)) = \mathsf{ps}_n(Z_{T'}(\mathbf{x}; t))$?

> We also record $t$ -versions of the Loehr–Warrington and Bajo–Beck–Vindas–Melendes conjecture. These are strictly weaker than their counterparts.

*In Lean:* Using Mathlib's `SimpleGraph.IsTree`, for each integer $n \ge 2$, define the type of trees with at most $n$ vertices. The polynomial `psₙ(Z_T)` can be represented as `Polynomial (Polynomial ℕ)` or as a finite support mapping. For fixed small values of $n$, verifying whether any two non-isomorphic trees on at most $n$ vertices share the same specialization is decidable by exhaustive search.

### OP-107 · Fractional majority coloring bound of 8/3 for digraphs without terminal directed triangles

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.11997, Sec. 7, paragraph 3 — *Fractional majority coloring of digraphs: bounds and inapproximability*

Let $D = (V, E)$ be a finite loopless directed graph. A strongly connected component $K \subseteq V$ of $D$ is terminal if there is no arc from $K$ to $V \setminus K$. Suppose $D$ contains no terminal strongly connected component isomorphic to the directed triangle $C_3$ (the directed 3-cycle). Does $D$ satisfy $\chi^*_{\mathrm{maj}}(D) \le 8/3$?

> We ask whether every digraph with no such component satisfies  $\chi^{*}_{\mathrm{maj}}(D)\leqslant 8/3$ . This constant would also be sharp: the digraph on  $\{a,b,c_{1},c_{2},c_{3}\}$ with arcs $a\to b$ , $b\to c_{i}$ and  $c_{i}\to a$ for $i=1,2,3$ has fractional majority coloring number  $8/3$ .

*In Lean:* Defined using `D : Digraph V` on `[Fintype V]`. A strongly connected component is terminal if no edges leave it. Exclude digraphs where any terminal strongly connected component is isomorphic to the directed cycle $C_3$. Testable on small digraphs via LP formulation of `χ*_{maj}(D)`.

### OP-117 · Elementary bound on the order of vertex-critical (P4 + P1)-free graphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.10737, Sec. 3, after Claim 3.6; the paper does not ask it — *Obstructions to $k$-colouring $H$-free graphs*

Does there exist an absolute constant $C > 0$ such that for every integer $k \ge 5$, every $k$-vertex-critical $(P_4 + P_1)$-free graph has at most $2^{C k}$ vertices?

*Why:* The proof of Theorem 1.3 bounds the order of any k-vertex-critical (P4 + \ell P1)-free graph using hypergraph Ramsey numbers R = R^(\ell+1)_{2^{\ell(k-1)}}((k-1)\ell+2). Consequently, the resulting upper bound on the maximum order of such a critical graph is non-elementary (a tower of exponentials). For \ell = 0 (cographs), the only k-vertex-critical graph is K_k of order k. For \ell = 1, it remains open whether the astronomical hypergraph Ramsey bound can be replaced by an elementary (e.g. single exponential) bound in k.

*In Lean:* Formalize using `SimpleGraph V` on `Fintype V`. Define `P4_plus_P1` as the disjoint union of `SimpleGraph.pathGraph 4` and an isolated vertex. The problem asks: `∃ (C : ℝ), ∀ k ≥ 5, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsVertexCritical G k → IsInducedFree G P4_plus_P1 → Fintype.card V ≤ 2^(C * k)`. The maximum order for small values like $k = 5$ is finite and decidable by finite computation.

### OP-124 · Minimum order of regular triangle-distinct graphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.08478, Theorem 1.2; the paper does not ask it — *Regular $K_3$-Irregular Graphs of Every Regularity at Least Nine*

For an integer $k \ge 15$, does there exist a finite simple $2k$-regular triangle-distinct graph on strictly fewer than $4k + 2$ vertices? More generally, for each $r \ge 9$, what is the minimum order $N(r)$ of an $r$-regular triangle-distinct graph?

*Why:* The paper establishes that for every integer k >= 15, there exists a 2k-regular triangle-distinct graph on 4k + 2 vertices (order 2r + 2), and complementation yields a (2k+1)-regular triangle-distinct graph of the same order (order 2r). Trivial degree constraints rule out orders <= r + 3, but the exact minimum order required for an r-regular triangle-distinct graph is unknown.

*In Lean:* In Lean 4, defining `minOrder (r : ℕ) : ℕ := sInf { n : ℕ | ∃ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v = r) ∧ IsTriangleDistinct G }`. The question asks whether `minOrder (2 * k) < 4 * k + 2` for all sufficiently large `k`. For small fixed `k`, finite counterexamples can be sought via SAT encodings.

### OP-127 · Existence of near-closed robust sublinear expanders in light graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.07840, Sec. 7, paragraph 2 — *A proof of the Erdős--Gallai cycle decomposition conjecture*

Let $h(d) = \max\{1, \log_2^2 d\}$ and let $w_G(v) = 1/(d_G(v) h(d_G(v)))$ for any finite graph $G$ without isolated vertices. A graph $G$ is called light if every cycle $C$ satisfies $\sum_{v \in V(C)} w_G(v) < 1$. Does there exist $\delta_0 > 0$ and parameters $\eta > 0, s \ge 0$ such that every light graph $G$ with minimum degree $\delta(G) \ge \delta_0$ contains a nonempty induced subgraph $G[S]$ that is both an $(\eta, s)$-expander (in the sense that $|N_{G[S]-E'}(X)| \ge \eta |X| / \log^2 |S|$ for all $1 \le |X| \le 2|S|/3$ and $|E'| \le s|X|$) and near-closed in $G$ (at least $|S|/50$ vertices of $S$ have at most two neighbors outside $S$ in $G$)?

> Does every light graph of large minimum degree contain a near-closed subgraph which is a robust sublinear expander (Definition 6.1 )? A positive answer would reduce the proof of Theorem 1.1 to decomposing a single expander, and might allow us to replace Theorem 1.5 by a simpler decomposition result.

*In Lean:* Using `SimpleGraph V`, define a light graph using weights $w_G(v) = 1 / (d_G(v) \max\{1, \log_2^2(d_G(v))\})$. Define an $(\eta, s)$-expander following Definition 6.1: for all $X \subseteq V(J)$ with $1 \le |X| \le 2|V(J)|/3$ and all $E' \subseteq E(J)$ with $|E'| \le s|X|$, $|N_{J-E'}(X)| \ge \eta |X| / \log^2 |V(J)|$. A subset $S \subseteq V(G)$ is near-closed if $|S \cap \{v \in S \mid |N_G(v) \setminus S| \le 2\}| \ge c |S|$ for some constant $c > 0$.

### OP-296 · Structural characterization of oriented graphs with an isolated edge having bounded saturation

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.18600, Question 4.4 — *Saturation and semisaturation of oriented graphs*

Let G be a finite oriented graph containing an isolated edge (i.e. G is isomorphic to G' + e for some oriented graph G' and a disjoint directed edge e). By Lemma 1.5, sat(n, G) is either O(1) or Theta(n). Can the class of oriented graphs containing an isolated edge that have bounded saturation function sat(n, G) = O(1) be structurally characterized?

> Can the saturation functions of oriented graphs containing an isolated edge be characterized?

*Why:* Lemma 1.5 proves that if G contains an isolated edge, sat(n, G) is either O(1) or Theta(n). While deletion-homogeneous supergraphs yield O(1) examples and degree gap conditions yield Theta(n) examples, a full structural characterization remains open.

*In Lean:* For a finite oriented graph G with an isolated edge component, determine whether sat(n, G) = O(1) is decidable, or formulate a Lean theorem giving necessary and sufficient conditions on G (such as the existence of a deletion-homogeneous supergraph or outdegree sequence properties) under which sat(n, G) is bounded. For small graphs, saturation can be evaluated by a decidable finite search over host graphs with at most |V(G)|^2 non-isolated vertices.

### OP-303 · Maximum number of hops in a graph of given order and size

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.18463, Question 5.6 — *The group generated by a graph's derangements*

For integers $n \ge 1$ and $0 \le m \le \binom{n}{2}$, let $M(n, m)$ denote the maximum number of hops (derangements $h \in \mathrm{Sym}(V)$ such that $\{v, h(v)\} \in E$ for all $v \in V$) across all simple graphs $G = (V, E)$ with $|V| = n$ vertices and $|E| = m$ edges. Determine $M(n, m)$ as an explicit function of $n$ and $m$, and characterize the extremal graphs achieving this maximum.

> How many hops can a graph with $n$ vertices and $m$ edges have?

*In Lean:* In Lean 4, define `numHops (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ := Fintype.card {h : Equiv.Perm V // ∀ v, G.Adj v (h v)}`. Define `maxHops (n m : ℕ) : ℕ` as the supremum over `G : SimpleGraph (Fin n)` with `G.edgeFinset.card = m` of `numHops G`. For small values of $n$ and $m$, `maxHops n m` is computable by exhaustive enumeration.

### OP-385 · Asymptotic upper bound on multi-label radio number of cycles

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.25863, Conjecture 2 — *On Multi-label radio Labelings of Graphs*

For any integers $k \ge 1$ and $m \ge 1$, does there exist an integer $n_0$ such that for every $n \ge n_0$, the $(m,k)$-radio number of the cycle graph $C_n$ of order $n$ satisfies $\lambda_k^m(C_n) \le \lceil (k+1)^2 / 2 \rceil m$?

> For any $k,m\geq 1$ , there exists an integer $n_{0}$ such that for any $n\geq n_{0}$ ,    $\lambda_{k}^{m}(C_{n})\leq\left\lceil\frac{(k+1)^{2}}{2}\right\rceil m.$

*Why:* Proved for k=1 and for k=2 when 2 <= m <= 4 or n is a multiple of 5. Conjectured for all k and m for sufficiently large cycles.

*In Lean:* Stated using `cycleGraph n` from `Mathlib.Combinatorics.SimpleGraph.CycleGraph` and `SimpleGraph.dist`. An `(m,k)`-radio labeling assigns each vertex in `Fin n` an `m`-element subset of `Finset.range (s + 1)`. Decidable for fixed parameters by bounded search.

### OP-423 · Extremal graphs achieving maximum binding number among K_k-free graphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.28536, Sec. 1, after Thm 1.3; the paper does not ask it — *A sharp bound on the binding number of $K_k$-free graphs and the Brandt conjecture*

Let k >= 6 be an integer, and let G be a finite nonempty K_k-free simple graph. If bind(G) = k - 2, must G be isomorphic to a complete (k-1)-partite graph K_{m,m,...,m} with equal part sizes m >= 1?

*Why:* Theorem 1.3 proves that every K_k-free graph has binding number at most k-2 for k >= 6, and notes that complete (k-1)-partite graphs with equal part sizes attain the bound k-2. The paper leaves open whether these are the unique extremal graphs achieving equality.

*In Lean:* State for `G : SimpleGraph V` with `[Fintype V] [DecidableEq V]` and `G.CliqueFree k` with `k ≥ 6`. If `bind(G) = k - 2`, state whether `G` is isomorphic to a complete (k-1)-partite graph whose parts all have equal cardinality. The property of being complete multipartite with equal parts can be defined via an equivalence relation on `V` with `k-1` classes of equal size, with adjacency between all distinct equivalence classes. For small vertex orders, this classification can be tested computationally.

### OP-452 · Characterization of graphs whose vertex-edge domination number is invariant under any single vertex deletion

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.26912, Sec. 3 — *Vertex Removal and Vertex-Edge Domination*

Let $G$ be a finite simple graph. A subset $S \subseteq V(G)$ is a vertex-edge dominating set if every edge of $G$ has at least one endpoint in the closed neighborhood $N_G[S] = \bigcup_{v \in S} N_G[v]$. The vertex-edge domination number $\gamma_{ve}(G)$ is the minimum size of a vertex-edge dominating set. Let $V^0(G) = \{v \in V(G) : \gamma_{ve}(G - v) = \gamma_{ve}(G)\}$. Characterize all finite simple graphs $G$ satisfying $V^0(G) = V(G)$, meaning that deleting any vertex leaves the vertex-edge domination number unchanged.

> to characterize graphs satisfying $V^{0}(G)=V(G)$ , and to determine whether the coefficients in the weighted bound of Corollary 2.19 can be improved.

*Why:* The paper poses the problem of characterizing all graphs where every vertex removal preserves the vertex-edge domination number. For cycles, it notes this holds iff n = 0, 3 mod 4, but the general structural classification is left open.

*In Lean:* Defined for `G : SimpleGraph V` on `[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`. A subset `S : Finset V` is a `ve`-dominating set (`IsVeDominating G S : Prop`) if for every edge `e ∈ G.edgeFinset`, there exists `u ∈ e` and `v ∈ S` such that `u = v ∨ G.Adj u v`. The parameter `gammaVe G : ℕ` is the minimum cardinality of such `S`. The condition `V0 G = Finset.univ` asserts that `∀ v : V, gammaVe (G.induce {v}ᶜ) = gammaVe G`. For small graphs (e.g. order up to 8), this condition is decidable by computation with `decide`.

### OP-109 · Bermond--Thomassen conjecture for disjoint directed cycles

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.11517, Conjecture 1.1 — *An asymptotic bound for the Bermond--Thomassen Conjecture*

For every positive integer $k$, does every finite simple loopless directed graph $D$ with minimum out-degree at least $2k - 1$ contain $k$ pairwise vertex-disjoint directed cycles?

> For every positive integer $k$ , every digraph with minimum out-degree at least $2k-1$ contains $k$ disjoint directed cycles.

*Why:* The Bermond--Thomassen conjecture has been a central open problem in digraph theory since 1981. This paper proves it asymptotically with out-degree 2k + O(k^{3/4} (log k)^{1/2}), but the exact bound 2k - 1 remains open for all k ≥ 4.

*In Lean:* In Lean 4, this can be stated using a directed graph representation over a finite vertex type `V : Type*` with `[Fintype V]`, with an irreflexive relation `adj : V → V → Prop`. A directed cycle of length at least 2 is a cycle in this relation. Disjointness of a family of cycles `Fin k → DirectedCycle D` means their vertex sets are pairwise disjoint. The condition `∀ v, d⁺(v) ≥ 2 * k - 1` is expressed via `Finset.card (Finset.filter (D.Adj v ·) Finset.univ) ≥ 2 * k - 1`. Settled for k = 1 (elementary), k = 2 (1983), and k = 3 (2009).

### OP-125 · Hajós conjecture on cycle decompositions of Eulerian graphs

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.07840, Sec. 7, paragraph 1 — *A proof of the Erdős--Gallai cycle decomposition conjecture*

Let $G$ be a finite simple graph on $n$ vertices in which every vertex has even degree (an Eulerian graph). Can the edge set of $G$ always be partitioned into at most $\lfloor(n-1)/2\rfloor$ edge-disjoint simple cycles?

> Hajós’ conjecture asks for $\lfloor(n-1)/2\rfloor$ cycles in every Eulerian graph. This conjecture and Gallai’s conjecture on path decompositions remain open.

*In Lean:* In Mathlib, an Eulerian graph is a `SimpleGraph V` on `[Fintype V]` where every vertex has even degree (`∀ v, Even (G.degree v)`). A cycle decomposition is a finset of edge-disjoint simple cycles whose edge sets partition `G.edgeFinset`. The question asks whether the cardinality of this finset is at most `(Fintype.card V - 1) / 2`. Small instances are decidable by finite exhaustive search.

### OP-126 · Gallai path decomposition conjecture for connected graphs

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.07840, Sec. 1, paragraph 4 — *A proof of the Erdős--Gallai cycle decomposition conjecture*

Let $G$ be a connected finite simple graph on $n$ vertices. Can the edge set of $G$ always be partitioned into at most $\lceil n/2\rceil$ edge-disjoint simple paths?

> Gallai conjectured that every connected graph on $n$ vertices can be decomposed into at most $\lceil n/2\rceil$ paths (see [ 13 ] ), and this conjecture is still open.

*In Lean:* In Mathlib, a path in `G : SimpleGraph V` is a walk `p : G.Walk u v` with `p.IsPath`. A path decomposition is a partition of `G.edgeFinset` into the edge sets of simple paths. The conjecture asks whether every connected graph on $n$ vertices has a path decomposition of size at most `(n + 1) / 2`. For fixed small graphs, this is decidable by exhaustive search.

### OP-169 · Covering bridgeless claw-free cubic graphs with four perfect matchings

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.01137, Sec. 1, after Theorem 1.5 — *Covering Bridgeless Claw-Free Cubic Graphs with Perfect Matchings*

Does every finite connected bridgeless claw-free cubic graph admit four perfect matchings whose union contains all edges of the graph?

> It remains open whether every bridgeless claw-free cubic graph can be covered by four perfect matchings.

*In Lean:* Can be formulated using Mathlib's `SimpleGraph` and `SimpleGraph.Subgraph.IsPerfectMatching`. Bridgelessness corresponds to 2-edge-connectedness (`G.EdgeConnected 2` or lack of bridges). Claw-freeness means no induced subgraph is isomorphic to the complete bipartite graph $K_{1,3}$. The problem asks for the existence of four subgraphs $M_1, M_2, M_3, M_4$ each satisfying `M_i.IsPerfectMatching` such that $\bigcup_{i=1}^4 M_i.edgeSet = G.edgeSet$. For any fixed finite graph, the existence of such a 4-cover is decidable by exhaustive search.

### OP-171 · Kohayakawa-Nagle-Rödl-Schacht conjecture on homomorphism density in locally dense graphs

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.13820, Conjecture 1.1 — *Counting cographs in locally dense graphs*

Let $F$ be a finite simple graph. For every $d \in (0, 1]$ and every $\varepsilon > 0$, does there exist $\rho > 0$ and an integer $n_0 \ge 1$ such that for every finite simple graph $G$ on $n \ge n_0$ vertices that is $(\rho, d)$-dense (meaning that for every subset $U \subseteq V(G)$ of size at least $\rho n$, the induced subgraph $G[U]$ contains at least $\frac{d}{2}|U|^2$ edges), the homomorphism density $q(F, G) \coloneqq \frac{|\mathrm{Hom}(F, G)|}{|V(G)|^{|V(F)|}}$ satisfies $q(F, G) \ge d^{e(F)} - \varepsilon$?

> The conjecture of Kohayakawa, Nagle, Rödl, and Schacht then asserts that every graph is KNRS.

*In Lean:* In Lean 4 / Mathlib, this can be stated using `SimpleGraph V` for finite types `V`. A graph G is (ρ, d)-dense if `∀ (U : Finset V), U.card ≥ ρ * Fintype.card V → (G.induce (U : Set V)).edgeFinset.card ≥ (d / 2) * (U.card : ℝ)^2`. The homomorphism density is `q(F, G) = (Fintype.card (F →g G) : ℝ) / (Fintype.card V ^ Fintype.card (Vertex F))`. The conjecture states that for every finite simple graph F, and every d ∈ (0, 1] and ε > 0, there exist ρ > 0 and n₀ ∈ ℕ such that every graph G with card(V) ≥ n₀ that is (ρ, d)-dense satisfies q(F, G) ≥ d^(card(edgeFinset F)) - ε. This cannot be checked by `decide` in general because of the unbounded quantification over all host graphs G.

### OP-187 · Hamiltonicity of simple polytopes in dimension at least four

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.12836, Conjecture 1.11 — *Connectivity, toughness, and hamiltonicity of simplicial polytopes*

Let $d \ge 4$ be an integer. Is every simple $d$-polytope (that is, a convex $d$-polytope in $\mathbb{R}^d$ whose polar dual is simplicial, or equivalently whose 1-skeleton graph is $d$-regular) hamiltonian, in the sense that its 1-skeleton graph contains a Hamiltonian cycle?

> Barnette’s conjecture for simple $4$ -polytopes [ 7 , Conj. 1.5] has the following higher-dimensional form.  ### Conjecture 1.11 (Barnette’s conjecture, higher-dimensional form) .    Every simple $d$ -polytope with $d\geq 4$ is hamiltonian.

*In Lean:* A simple d-polytope in `ℝ^d` is a convex polytope where every vertex has degree d in its 1-skeleton, or equivalently whose polar dual is simplicial. Hamiltonicity of a simple graph is defined in Mathlib via `SimpleGraph.IsHamiltonian` (`Mathlib.Combinatorics.SimpleGraph.Hamiltonian`). For any explicit simple polytope with moderately many vertices, checking hamiltonicity of its 1-skeleton is decidable by computation (via cycle enumeration or boolean satisfiability).

### OP-289 · Chromatic-choosability of claw-free graphs

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.16258, Sec. 1, lines 124-126 — *Elementary graphs are chromatic-choosable*

Let $G$ be a finite simple graph that is claw-free (that is, $G$ contains no induced subgraph isomorphic to the complete bipartite graph $K_{1,3}$). Is $G$ chromatic-choosable, that is, does its choice number (list chromatic number) satisfy $\chi_\ell(G) = \chi(G)$?

> Gravier and Maffray  [ 7 ] asked whether every claw-free graph is chromatic-choosable, proved this for peculiar graphs and for complements of triangle-free graphs.

*In Lean:* In Lean 4 / Mathlib, a simple graph is represented as `G : SimpleGraph V`. A graph is claw-free if for every vertex $v$, the neighborhood of $v$ contains no independent set of size 3. List coloring assigns each vertex $v$ a finite set $L(v)$ of colors with $|L(v)| \ge k$, and asks for a coloring $c : V \to \alpha$ with $c(v) \in L(v)$ such that adjacent vertices receive different colors. Mathlib has `SimpleGraph.Colorable` for ordinary coloring, but list coloring and choice number $\chi_\ell(G)$ would need defining. Finite instances can be decided computationally via SAT encoding or exhaustive search.

### OP-291 · Constant average degree threshold for edge-disjoint nested cycles with compatible cyclic orders

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.16572, Sec. 1, p. 2 — *New tools for sparse graph embeddings: Hybrid expanders and application to nested cycles*

For every positive integer $k$, does there exist a constant $d(k) > 0$ such that every finite simple graph $G$ with average degree at least $d(k)$ contains $k$ pairwise edge-disjoint cycles $C_1, C_2, \ldots, C_k$ with nested vertex sets $V(C_1) \subseteq V(C_2) \subseteq \cdots \subseteq V(C_k)$ and compatible cyclic orders (that is, the cycles can be oriented such that for every $1 \le i < j \le k$, the cyclic order induced by $C_j$ on $V(C_i)$ coincides with the cyclic order of $C_i$)?

> Thomassen [ 27 ] conjectured that, for every fixed $k$ , sufficiently large constant average degree forces $k$ edge-disjoint nested cycles without geometric crossings.

*Why:* The paper resolves Thomassen's conjecture up to a 2^{O(log* n)} factor (Theorem 1.1), leaving the original constant average degree conjecture open.

*In Lean:* In Lean 4, a finite graph is `SimpleGraph V` with `Fintype V` and `DecidableEq V`. A cycle can be represented via `G.Walk` or as an induced 2-regular connected subgraph, or a cyclic ordering on a subset of vertices. Two cycles C_1, C_2 have compatible cyclic orders if the restriction of the cyclic order of C_2 to V(C_1) matches that of C_1. Average degree is 2 * |E| / |V|. For any fixed k and small graph instances, checking the existence of such cycles is decidable (`decide`).

### OP-337 · Small Quasi-kernel Conjecture

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.23487, Conjecture 1.1 — *Small and large quasi-kernels: a weighted transfer theorem*

Let $D = (V, E)$ be a finite loopless directed graph with no source (every vertex has in-degree at least 1). A subset $Q \subseteq V$ is an independent set if there is no directed arc between any pair of distinct vertices in $Q$. A subset $Q$ is a quasi-kernel of $D$ if $Q$ is independent and every vertex in $V$ is reachable from $Q$ by a directed path of length at most 2. Does every such source-free digraph $D$ contain a quasi-kernel $Q$ such that $|Q| \le |V|/2$?

> Every source-free digraph $D$ has a quasi-kernel $Q$ such that  $|Q|\leq|V(D)|/2$ .    The source-free assumption is necessary, since every source belongs to every quasi-kernel.

*In Lean:* Represent a directed graph as a structure with a finite vertex type `V` and a decidable adjacency relation `adj : V → V → Prop`. A set `Q : Finset V` is independent if no two vertices in `Q` are adjacent, and is a quasi-kernel if every vertex in `V` is reachable from `Q` by a directed path of length at most 2. A digraph is source-free if every vertex has in-degree at least 1. The conjecture states: for every finite source-free digraph `D`, there exists a quasi-kernel `Q` with `2 * Q.card ≤ Fintype.card V`. For small fixed `n`, this is decidable by exhaustive search (`decide`).

### OP-338 · Large Quasi-kernel Conjecture

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.23487, Conjecture 1.2 — *Small and large quasi-kernels: a weighted transfer theorem*

Let $D = (V, E)$ be a finite loopless directed graph. For any subset $Q \subseteq V$, let $N_D^+[Q] = Q \cup \{v \in V \setminus Q : \exists u \in Q, (u, v) \in E\}$ denote the closed out-neighbourhood of $Q$. Does every digraph $D$ admit a quasi-kernel $Q$ (an independent set reaching every vertex in at most two steps) such that $|N_D^+[Q]| \ge |V|/2$?

> Every digraph $D$ has a quasi-kernel $Q$ such that  $|N_{D}^{+}[Q]|\geq|V(D)|/2$ .    Notice that Conjecture 1.2 has no source-free assumption.

*In Lean:* Represent a directed graph with finite vertex type `V` and decidable adjacency relation `adj : V → V → Prop`. For an independent set `Q : Finset V`, define its closed out-neighbourhood `N^+[Q]` as the union of `Q` and all out-neighbours of vertices in `Q`. The conjecture states that for every finite digraph, there exists a quasi-kernel `Q` such that `2 * (closedOutNeighbourhood adj Q).card ≥ Fintype.card V`. Small cases can be checked automatically by `decide`.

### OP-367 · Multiplicative Merino-Welsh conjecture for general graphs

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.25817, Sec. 1 — *The multiplicative Merino--Welsh inequality for chordal graphs*

Let $G$ be a finite connected loopless bridgeless graph. Let $\tau(G)$ denote the number of spanning trees of $G$, $\alpha(G)$ the number of acyclic orientations of $G$, and $\alpha^*(G)$ the number of totally cyclic orientations of $G$. Is it true that $\alpha(G)\alpha^*(G) \ge \tau(G)^2$, and in particular $\max\{\alpha(G), \alpha^*(G)\} \ge \tau(G)$?

> A bridge is an edge whose deletion increases the number of connected components. Merino and Welsh [ 17 ] conjectured that every connected loopless bridgeless graph satisfies

*Why:* The original Merino-Welsh conjecture and its multiplicative strengthening remain open for general connected bridgeless graphs, as explicitly discussed in the paper's introduction.

*In Lean:* In Lean 4 with Mathlib's `SimpleGraph`, a spanning tree of a finite graph `G` is a spanning subgraph `T ≤ G` such that `T.IsTree`. An orientation is a choice of direction for each edge in `G.edgeSet`. An orientation is acyclic if its induced directed graph has no directed cycles, and totally cyclic if every directed edge is contained in a directed cycle. For any fixed finite graph `G`, the counts $\tau(G)$, $\alpha(G)$, and $\alpha^*(G)$ are computable by exhaustive enumeration, and the inequality is decidable by `decide`.

### OP-513 · Chromatic number of ISK_4-free graphs

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.32404, Conjecture 1.1 — *The chromatic number of $\{\mathrm{ISK}_4, \textup{diamond}\}$-free graphs*

Let $G$ be a finite simple graph containing no induced subdivision of $K_4$ (that is, $G$ is $\mathrm{ISK}_4$-free). Is the chromatic number of $G$ at most 4; that is, does every such graph satisfy $\chi(G) \le 4$?

> Lévêque, Maffray, and Trotignon (2012) conjectured that every $\mathrm{ISK}_{4}$ -free graph is $4$ -colorable. Chen, Chen, Cui, Feng, and Liu (2021) proved this for $\{\textup{diamond},\textup{bowtie}\}$ -free graphs.

*Why:* Posed in 2012; the present paper proves the conjecture for diamond-free graphs, while the general case without forbidden induced subgraphs other than ISK_4 remains open.

*In Lean:* Stated using Mathlib's `SimpleGraph` and `SimpleGraph.chromaticNumber` (or `SimpleGraph.Colorable`). Requires formalizing an induced subdivision of $K_4$ (as four vertices linked by pairwise internally vertex-disjoint induced paths with no cross-edges). Small finite instances are decidable by SAT/SMT coloring procedures or `decide`.

### OP-140 · Balanced Hellinger Conjecture for Boolean Functions

- **topic** information · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.10618, Sec. 1 — *The Hellinger Conjecture for Antipodal Boolean Functions*

Let $n \ge 1$ and let $X$ be uniform on the Boolean hypercube $\{-1, 1\}^n$. For $\rho \in [0, 1]$, let $Y \in \{-1, 1\}^n$ be the output of sending $X$ through independent binary symmetric channels with crossover probability $(1-\rho)/2$, so $\mathbb{E}[X_i Y_i] = \rho$ for each $i \in [n]$. For any Boolean function $f: \{-1, 1\}^n \to \{-1, 1\}$, let $T_\rho f(y) = \mathbb{E}[f(X) \mid Y = y]$ and $\mathcal{Z}_\rho(f) = \mathbb{E}_Y \sqrt{1 - (T_\rho f(Y))^2}$. Does every balanced Boolean function $f$ (satisfying $\mathbb{E}[f(X)] = 0$) satisfy $\mathcal{Z}_\rho(f) \ge \sqrt{1 - \rho^2}$ for all $\rho \in [0, 1]$?

> The balanced Hellinger conjecture asks whether retaining one input bit minimizes the Bhattacharyya coefficient of these distributions under binary symmetric noise.

*Why:* The paper proves the conjecture under the additional symmetry assumption that f is antipodal (f(-x) = -f(x)), or more generally sign-reversing under an involution, but leaves open the full conjecture for general balanced Boolean functions.

*In Lean:* Let `n : Nat` and `X` be uniformly distributed on `Fin n -> Bool`. For `ρ : ℝ` with `0 ≤ ρ ≤ 1`, let `Y` be the output of transmitting `X` through coordinatewise independent binary symmetric channels with crossover probability `(1 - ρ) / 2`. For a Boolean function `f : (Fin n -> Bool) -> Bool` (represented as taking values in `{-1, 1}`), define the noise operator `T_ρ f y = 𝔼 [f X | Y = y]` and the Bhattacharyya functional `𝒵_ρ f = 𝔼 [Real.sqrt (1 - (T_ρ f Y)^2)]`. The conjecture states that if `f` is balanced (i.e. `𝔼 [f X] = 0`), then `𝒵_ρ f ≥ Real.sqrt (1 - ρ^2)`. For small fixed `n` (e.g., `n = 3`), all `2^{2^n}` functions can be checked over grid values of `ρ` or symbolically by CAD.

### OP-331 · Necessary and Sufficient Conditions for Subadditivity of Mutual f-Information

- **topic** information · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.21231, Sec. I — *On the Subadditivity of Mutual f-Information*

Let f : [0, \infty) \to \mathbb{R} \cup \{+\infty\} be a convex function satisfying f(1) = 0. For finite discrete random variables X, Y, define the mutual f-information by \widetilde{I}_f(X; Y) = D_f(p_{XY} \| p_X p_Y) = \sum_{x, y} p_X(x) p_Y(y) f(p_{XY}(x,y) / (p_X(x) p_Y(y))). Determine necessary and sufficient conditions on f such that for all finite discrete random variables X, Y, Z satisfying p_{XYZ} = p_X p_{Y|X} p_{Z|X} (the Markov chain condition Y \to X \to Z), the subadditivity inequality \widetilde{I}_f(X; YZ) \le \widetilde{I}_f(X; Y) + \widetilde{I}_f(X; Z) holds.

> Additional examples follow from integration over parametric families and from other choices of $s$ . These results provide sufficient conditions and new examples, rather than a complete characterization of all subadditive generators.

*Why:* The paper establishes a sufficient differential condition on g(x) = x^2 f''(x) and provides several new parametric families of subadditive generators, but notes that a complete necessary and sufficient characterization of all functions f yielding subadditive mutual f-information remains open.

*In Lean:* Represent discrete probability distributions on finite alphabets via Mathlib's `ProbabilityTheory.PMF` or `ProbabilityTheory.ProbabilityMeasure` on finite types. Define the f-divergence `D_f(p || q) = \sum_x q(x) * f(p(x) / q(x))` for convex f with f(1)=0. Formalize mutual f-information as `D_f(p_{XY} || p_X * p_Y)`. The subadditivity condition is that for all finite Markov chains Y - X - Z, `I_f(X; Y, Z) \le I_f(X; Y) + I_f(X; Z)`. Characterizing this in Lean involves proving equivalence between this Markov-chain inequality and a property of f (e.g. concavity of the generalized variance functional or differential inequalities on g(x) = x^2 f''(x)). Finite-alphabet instances can be verified or refuted by numerical optimization or SOS certificates.

### OP-141 · Uniqueness of Extremizers for Antipodal Hellinger Inequality

- **topic** information · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.10618, Sec. 6.2 — *The Hellinger Conjecture for Antipodal Boolean Functions*

Let $n \ge 1$, $\rho \in (0, 1)$, and let $f: \{-1, 1\}^n \to \{-1, 1\}$ be an antipodal Boolean function (i.e. $f(-x) = -f(x)$ for all $x \in \{-1, 1\}^n$). Suppose $\mathbb{E}_Y \sqrt{1 - (T_\rho f(Y))^2} = \sqrt{1 - \rho^2}$, where $Y$ is obtained from $X$ via coordinatewise BSC($\rho$). Are signed dictators $f(x) = \pm x_i$ (for some $i \in \{1, \ldots, n\}$) the only antipodal functions achieving equality?

> Signed dictators prove sharpness without requiring a classification of all extremizers. To classify all extremizers, one must track equality in the Gram triangle inequality and the spectral comparison, and for unequal channels in the coordinatewise monotonicity step as well.

*Why:* The paper establishes that signed dictators attain the minimum affinity bound in the antipodal Hellinger inequality, but points out that classifying all extremizers for 0 < ρ < 1 remains open.

*In Lean:* Let `f : (Fin n -> Bool) -> Bool` satisfy `f (-x) = - f x` for all `x`. For `ρ : ℝ` with `0 < ρ < 1`, suppose `𝒵_ρ f = Real.sqrt (1 - ρ^2)`. Does there exist `i : Fin n` and `σ : Bool` such that `f x = σ (x i)` for all `x`? For small `n` (e.g. `n = 3, 5`), the set of antipodal functions is finite and the condition can be checked by verifying whether non-dictators achieve the minimum for any `ρ ∈ (0, 1)`.

### OP-91 · Logarithmic Undirected Multiple-Unicast Coding Gap

- **topic** information · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.10108, Cor. 1.2; the paper does not ask it — *The Multiple Unicast Conjecture is False*

Let $g(n)$ denote the maximum ratio of network coding throughput to fractional multicommodity flow throughput among all undirected multiple-unicast instances on $n$-vertex graphs. Is $g(n) = \Theta(\log n)$? Specifically, does there exist an absolute constant $C > 0$ such that $g(n) \ge C \log n$ for all sufficiently large $n$?

*Why:* Corollary 1.2 proves that the undirected multiple-unicast coding gap is $\Omega((\log n)^\varepsilon)$ for some constant $\varepsilon > 0$, by combining the 182-vertex counterexample with known graph-product amplification methods. Meanwhile, standard multicommodity flow-cut bounds establish an upper bound of $O(\log n)$. The paper leaves open the exact asymptotic order of the undirected coding gap, and in particular whether it can match the upper bound $\Theta(\log n)$.

*In Lean:* Formalizing this in Lean 4 requires defining the network coding capacity (or linear coding throughput) and fractional multicommodity flow throughput for multiple-unicast instances on `SimpleGraph V`. The asymptotic statement would quantify over sequences of finite graphs with `Fintype.card V = n` and use `Filter.atTop` or `∃ C > 0, ∀ᶠ n in Filter.atTop, ...` for the asymptotic lower bound. Mathlib currently lacks multicommodity flow and network coding primitives, so these definitions must be built from linear algebra and graph theory. Small instances cannot settle the asymptotic growth question directly, but individual finite gap separations provide lower-bound certificates via rational LP solvers.

### OP-432 · MDS length bound for irreducible cyclic codes of prime length

- **topic** information · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.28047, Sec. 1.3, after Theorem 1.1 — *Length Bounds for Irreducible Cyclic MDS Codes*

Let F_q be a finite field of order q, and let n be a prime number. Let C be a nontrivial irreducible cyclic [n, k]_q MDS code of dimension k > 30 (that is, 2 <= k <= n - 2, C is an ideal in F_q[X]/(X^n - 1) generated by (X^n - 1)/h(X) with h irreducible of degree k over F_q, and the minimum Hamming distance of C is n - k + 1). Does C satisfy the MDS length bound n <= q + 1 (and n <= q - 1)?

> This structural conclusion is conditional on the cited classification, whereas both length assertions are independent of it. The prime-length problem above dimension thirty remains unresolved by the present arguments.

*Why:* The paper proves the MDS length bound n <= q+1 (and n <= q-1 for k >= 3) for all composite lengths n in arbitrary dimension, and for all lengths when k <= 30. The case where n is prime and k > 30 remains open.

*In Lean:* Represent the code via its trace model C = {(Tr_{F_{q^k}/F_q}(a β^i))_{i=0}^{n-1} : a ∈ F_{q^k}} with β ∈ F_{q^k}^× of order n. The MDS condition translates to every k powers of β being linearly independent over F_q. The property for specific (q,n,k) can be verified by matrix determinant computation in Mathlib or decide on finite fields.

### OP-455 · Occurrence of residual target weights 322, 326, 330, and 334 in RM(7,14)

- **topic** information · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.29807, Section 5 — *Some Results on the Weight Spectrum of Binary Reed-Muller Codes $RM(m-7,m)$*

Let RM(7,14) denote the binary Reed-Muller code of length 2^14 = 16384 and order 7, consisting of truth tables of Boolean functions on 14 variables of algebraic degree at most 7. For each target weight w in {322, 326, 330, 334}, does there exist a codeword in RM(7,14) whose Hamming weight is equal to w?

> Determining whether the weights in  $T$ occur in the full code $\mathrm{RM}(7,14)$ remains open.

*Why:* The paper determines that all even weights in [336, 16048] and a specific set of 22 low weights (and their complements) occur in the weight spectrum of RM(7,14). This leaves exactly four unresolved low base-code target weights: T = {322, 326, 330, 334}.

*In Lean:* Can be formalized in Lean 4 using Mathlib's `hammingNorm` on functions `(Fin 14 → ZMod 2) → ZMod 2`. Reed-Muller codewords correspond to evaluations of polynomials in `MvPolynomial (Fin 14) (ZMod 2)` of total degree at most 7. Codewords have length 16384, so computing the weight of any explicit candidate witness is decidable by `decide`, though the code dimension is 8192 so brute-force enumeration of the full code is infeasible.

### OP-467 · Maximum length of cyclic MDS codes with small quadratic gcd

- **topic** information · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.29810, Sec. 5 — *On the maximum length of cyclic MDS codes*

Let $\mathbb{F}_q$ be a finite field of prime-power order $q$. Let $\mathcal{C} \subseteq \mathbb{F}_q^n$ be a nontrivial simple-root $[n, k]_q$ cyclic code (that is, $2 \le k \le n-2$, $\gcd(n, q) = 1$, and $\mathcal{C}$ is invariant under cyclic coordinate shifts). Suppose $\mathcal{C}$ is maximum distance separable (MDS), meaning its minimum Hamming distance is $n - k + 1$. If $\gcd(n, q^2 - 1) \le 2$ and $n$ has prime factors $\ge 11$, does $\mathcal{C}$ satisfy $n \le q + 1$?

> The arithmetic restrictions used here leave many cyclic lengths untreated, and extending the results to these lengths remains a natural problem.

*Why:* The paper proves the bound n <= q + 1 for nontrivial cyclic MDS codes when gcd(n, q^2 - 1) > 2, when k is even and gcd(n, q^2 - 1) > 1, when 3 | n or 4 | n, and for lengths whose prime factors are in {2, 3, 5, 7}. It leaves open whether the bound n <= q + 1 holds for all cyclic lengths when gcd(n, q^2 - 1) <= 2 and n has prime factors at least 11.

*In Lean:* Represent a linear code as a subspace of `Fin n → F_q` (or an ideal in `Polynomial.quotient`), cyclic as invariance under cyclic index shift `i ↦ (i - 1) % n`, and MDS as minimum Hamming distance (`hammingDist`) equal to `n - k + 1` (or every `k` coordinate projections being linearly independent). For small values of `q` and `n` (e.g. `n = 11, q = 3, 5, 7`), nonexistence of such MDS codes can be settled by computational search (`decide`).

### OP-233 · Virtual extension complexity of the matching polytope

- **topic** integer_programming · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.15909, Sec. 1, after Theorem 1.3 — *Two Linear Programs are Better than One*

Let n be a positive even integer, and let M_n ⊂ ℝ^{n(n-1)/2} be the perfect matching polytope (or the general matching polytope) of the complete graph K_n, defined as the convex hull of indicator vectors of perfect matchings. Is the virtual extension complexity vxc(M_n) bounded above by a polynomial in n, or is vxc(M_n) exponential in n (that is, 2^{Ω(n^c)} for some c > 0)?

> A further significant question left open by our work is to determine the worst-case asymptotic virtual extension complexity of the matching polytopes.

*Why:* The matching polytope was shown to have exponential extension complexity in 2017 (Rothvoß). The authors show that a related family of 0/1 polytopes (having an odd component) has polynomial virtual extension complexity despite exponential extension complexity, leaving open whether the matching polytope itself also admits a polynomial virtual extended formulation.

*In Lean:* In Lean 4, let V = Fin n, E = Sym2 V (or pairs of distinct vertices). The matching polytope M_n is defined in Mathlib/Analysis/Convex/Hull as the convex hull of the indicator vectors in ℝ^E of all matchings (subsets of edges sharing no endpoints). An extended formulation of a polytope P ⊂ ℝ^d is an affine projection of a polytope Q ⊂ ℝ^m defined by linear inequalities; xc(P) is the minimum number of facets of such an extension. The virtual extension complexity vxc(P) is the minimum of xc(Q) + xc(R) over polytopes Q, R satisfying P + Q = R (Minkowski sum). The problem asks whether there exists a polynomial p(n) such that vxc(M_n) ≤ p(n) for all n, or whether vxc(M_n) = 2^{Ω(n^c)} for some c > 0. Small instances (n ≤ 6) can be studied via linear programming solvers or non-negative rank calculations.

### OP-482 · The Local Dyadic Conjecture for Clutters with Integral Corners

- **topic** integer_programming · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.29197, Conjecture 2 — *The Local Dyadic Conjecture*

Let $E$ be a finite set and let $\mathcal{C} \subseteq 2^E$ be a non-trivial clutter (an antichain of non-empty subsets of $E$). The covering polyhedron is $P(\mathcal{C}) = \{x \in \mathbb{R}^E : x \ge \mathbf{0}, \sum_{e \in S} x_e \ge 1 \text{ for all } S \in \mathcal{C}\}$. A vertex $v$ of $P(\mathcal{C})$ is an integral corner if $v \in \mathbb{Z}^E$ and every vertex of $P(\mathcal{C})$ adjacent to $v$ along a 1-dimensional face of $P(\mathcal{C})$ also belongs to $\mathbb{Z}^E$. A non-negative integer weight vector $w \in \mathbb{Z}_+^E$ is minimal if every element of $E$ belongs to some $w$-minimum cover of $\mathcal{C}$. Does the dual linear program $\max \{\sum_{S \in \mathcal{C}} y_S : y \ge \mathbf{0}, \sum_{S \in \mathcal{C} : e \in S} y_S \le w_e \text{ for all } e \in E\}$ always have an optimal solution $y$ whose coordinates are dyadic rationals (of the form $a / 2^b$ with $a \in \mathbb{Z}, b \in \mathbb{N}$), whenever the $w$-optimal face $\arg\min \{w^\top x : x \in P(\mathcal{C})\}$ contains an integral corner?

> Let $\mathcal{C}$ be a clutter and let $w$ be minimal weights of $\mathcal{C}$ . If the $w$ -optimal face of $P(\mathcal{C})$ contains an integral corner then ( 2 ) has an optimal solution that is dyadic.

*Why:* Introduced in this paper as a local strengthening of the classical dyadic conjecture, proved here for binary clutters with k(ℓ+1) ≤ 6.

*In Lean:* Can be formalized in Lean 4 by defining clutters as antichains in `Finset E`, the covering polyhedron P(C) = {x : E → ℝ | x ≥ 0 ∧ ∀ S ∈ C, ∑ e ∈ S, x e ≥ 1}, integral corners as extreme points whose adjacent extreme points in the 1-skeleton are all integer-valued, and dyadic rational vectors as those with values in the subring ℤ[1/2] ⊂ ℚ. Small instances can be checked computationally by enumerating dual extreme bases.

### OP-102 · Comb inequality separation at extreme points of the subtour elimination polytope

- **topic** integer_programming · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.09065, Sec. 4 — *Separating comb inequalities is NP-hard*

Let $n \ge 3$ be an integer, and let $K_n = (V, E)$ be the complete undirected graph on $n$ vertices. The subtour elimination polytope $\operatorname{SEP}(n) \subset \mathbb{R}^E$ is the set of vectors $x = (x_e)_{e \in E}$ satisfying:
(1) $x_e \ge 0$ for all $e \in E$;
(2) $\sum_{e \in \delta(\{v\})} x_e = 2$ for all $v \in V$, where $\delta(S) = \{\{u,w\} \in E : u \in S, w \notin S\}$;
(3) $\sum_{e \in \delta(S)} x_e \ge 2$ for all non-empty proper subsets $S \subsetneq V$.
A point $x^* \in \operatorname{SEP}(n)$ is an extreme point (vertex) of $\operatorname{SEP}(n)$ if it cannot be written as a convex combination $\lambda x_1 + (1 - \lambda) x_2$ of two distinct points $x_1, x_2 \in \operatorname{SEP}(n)$ with $\lambda \in (0, 1)$.
A comb inequality is specified by a handle $H \subsetneq V$ ($H \ne \emptyset$) and an odd integer $s \ge 3$ together with pairwise disjoint subsets $T_1, \dots, T_s \subset V$ (teeth) such that for each $i \in \{1, \dots, s\}$, $T_i \cap H \ne \emptyset$ and $T_i \setminus H \ne \emptyset$. The comb inequality requires
$\sum_{e \in \delta(H)} x_e + \sum_{i=1}^s \sum_{e \in \delta(T_i)} x_e \ge 3s + 1$.
The decision problem asks: given $n$ and an extreme point $x^*$ of $\operatorname{SEP}(n)$ with rational coordinates (encoded in binary), does there exist a comb inequality violated by $x^*$?
Is this decision problem NP-complete (and the corresponding exact separation problem NP-hard), or is it solvable in polynomial time?

> One is to determine whether hardness persists when the input is restricted to an extreme point of $\operatorname{SEP}(n)$ . Such a result would connect the present construction more directly to the fractional points that can arise as optimal solutions of the subtour relaxation.

*Why:* The paper resolves the complexity of separating comb inequalities in the general case by showing NP-completeness for half-integral points in SEP(n) with support graph of maximum degree 4. However, in branch-and-cut TSP solvers, separation is called on optimal vertices (extreme points) of the LP relaxation. The construction in the reduction does not guarantee that the constructed fractional point is an extreme point of SEP(n), leaving the complexity on extreme points open.

*In Lean:* In Lean 4 with Mathlib, this can be formalized over a finite vertex type `V` with `[Fintype V]` and `[DecidableEq V]`. Edges are represented as unordered pairs `Sym2 V` (excluding self-loops). The subtour elimination polytope `SEP V : Set (Sym2 V → ℝ)` is defined by nonnegativity `∀ e, 0 ≤ x e`, degree equations `∀ v : V, ∑ u in (Finset.univ.erase v), x s(v, u) = 2`, and cut constraints `∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → cutWeight x S ≥ 2`. Extreme points are formalized either using Mathlib's convex geometry library `extremePoints ℝ (SEP V)` or directly via the property that `x` cannot be decomposed into a non-trivial convex combination in `SEP V`. A comb structure consists of a `handle : Finset V` and `teeth : Finset (Finset V)` with `3 ≤ teeth.card`, `Odd teeth.card`, pairwise disjointness of teeth, and `(T ∩ handle).Nonempty ∧ (T \ handle).Nonempty` for each `T ∈ teeth`. Comb violation is the condition `cutWeight x handle + ∑ T in teeth, cutWeight x T < 3 * teeth.card + 1`. For fixed small vertex counts `n ≤ 8`, extreme points and comb violations are computationally decidable by rational arithmetic and enumeration.

### OP-484 · The Dyadic Conjecture for Ideal Binary Clutters

- **topic** integer_programming · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.29197, Sec. 1.3 — *The Local Dyadic Conjecture*

Let $E$ be a finite set and let $\mathcal{C} \subseteq 2^E$ be an ideal binary clutter, meaning that every extreme point of $P(\mathcal{C})$ is integral and $|S \cap B|$ is odd for every $S \in \mathcal{C}$ and every minimal cover $B \in b(\mathcal{C})$. For every weight vector $w \in \mathbb{Z}_+^E$, does the dual linear program $\max \{\sum_{S \in \mathcal{C}} y_S : y \ge \mathbf{0}, \sum_{S \in \mathcal{C} : e \in S} y_S \le w_e \text{ for all } e \in E\}$ always have an optimal solution that is dyadic?

> The restriction of Conjecture 1 to binary clutters remains open and is therefore of particular interest.

*Why:* Binary clutters form a central class containing T-joins, T-cuts, and odd cycle clutters; the paper proves the conjecture for binary clutters under bounded corner degeneracy k(ℓ+1) ≤ 6.

*In Lean:* Stated by specializing the ideal clutter dyadic conjecture to binary clutters, where a clutter is binary if every member of C and every member of its blocker b(C) have an intersection of odd cardinality. Mathlib sets and finite combinatorics can express this directly.

### OP-488 · Semidefinite extension complexity of regular N-gons

- **topic** integer_programming · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.04498, Sec. 8, P4 — *Rank-sensitive vertex bounds for semidefinite lifts*

For every integer N ≥ 3, does the regular N-gon have real positive semidefinite extension complexity equal to 1 + ⌈log₂ N⌉? More generally, does every convex N-gon have positive semidefinite extension complexity at least 1 + ⌈log₂ N⌉?

> Does every convex $N$ -gon have PSD rank  $\Omega(\log N)$ , or even at least $1+\lceil\log_{2}N\rceil$ ? For regular polygons, Vandaele–Glineur–Gillis  [ 24 , Conjecture 1] conjecture equality with the latter expression.

*In Lean:* The regular N-gon R_N can be defined as the convex hull of {(cos(2πk/N), sin(2πk/N)) : 0 ≤ k < N} in ℝ². Its slack matrix S ∈ ℝ^{N × N} has entries S_{i,j} = 1 - cos(2π(i - j)/N). The property rank_psd(S) = 1 + ⌈log₂ N⌉ can be formalized using `Real.cos` and `Matrix.PosSemidef`. Small values of N can be analyzed or certified using low-rank PSD factorizations.

### OP-195 · Smoothness conjecture on the integer decomposition property in dimension d ≥ 4

- **topic** integer_programming · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.17270, Sec. 1, paragraph 1 — *Integer decomposition property of three-dimensional smooth polytopes: a shorter proof*

Let d ≥ 4 be an integer. Let P ⊂ ℝ^d be a smooth lattice polytope: P is the convex hull of a finite set of points in ℤ^d, and for every vertex v of P, the direction cone cone(P ∩ ℤ^d - v) is generated by a ℤ-basis of ℤ^d. Does P have the integer decomposition property: for every integer k ≥ 1 and every rational point x ∈ P ∩ (1/k)ℤ^d, do there exist lattice points x_1, ..., x_k ∈ P ∩ ℤ^d such that x_1 + ... + x_k = kx?

> A lattice polytope is smooth if the direction cone at each of its vertices is generated by a lattice basis. Oda’s smoothness conjecture [ 3 ] asserts that every smooth lattice polytope has the integer decomposition property.

*Why:* The paper proves the conjecture in dimension 3 using a combination of secondary fan flip classification, Cayley sums, and the 3D flatness constant bound of 3.972. The general conjecture for all dimensions d ≥ 4 remains completely open.

*In Lean:* A lattice polytope in ℝ^d can be defined as `convexHull ℝ (s : Set (Fin d → ℝ))` for a finite subset `s ⊆ Set.range ((↑) : (Fin d → ℤ) → (Fin d → ℝ))`. Smoothness at a vertex v is the condition that the cone generated by P ∩ ℤ^d - v is generated by a ℤ-basis of ℤ^d (an invertible matrix over ℤ). The integer decomposition property is stated as `∀ (k : ℕ) (hk : 1 ≤ k) (x : Fin d → ℚ), (x : Fin d → ℝ) ∈ P → ∃ (xs : Fin k → (Fin d → ℤ)), (∀ i, (xs i : Fin d → ℝ) ∈ P) ∧ ∑ i, (xs i : Fin d → ℚ) = k • x`. Small fixed polytopes can be verified by integer linear programming or polymake-style computation, but the general conjecture quantifies over all d ≥ 4 and all smooth lattice polytopes.

### OP-483 · The Dyadic Conjecture for Ideal Clutters

- **topic** integer_programming · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.29197, Conjecture 1 — *The Local Dyadic Conjecture*

Let $E$ be a finite set and let $\mathcal{C} \subseteq 2^E$ be an ideal clutter, meaning that every extreme point of the covering polyhedron $P(\mathcal{C}) = \{x \in \mathbb{R}^E : x \ge \mathbf{0}, \sum_{e \in S} x_e \ge 1 \text{ for all } S \in \mathcal{C}\}$ has integer coordinates. Is it true that for every weight vector $w \in \mathbb{Z}_+^E$, the dual linear program $\max \{\sum_{S \in \mathcal{C}} y_S : y \ge \mathbf{0}, \sum_{S \in \mathcal{C} : e \in S} y_S \le w_e \text{ for all } e \in E\}$ admits an optimal solution $y$ where every coordinate $y_S$ is a dyadic rational?

> Let $\mathcal{C}$ be an ideal clutter. Then for every $w\in\mathbb{Z}_{+}^{E(\mathcal{C})}$ the linear program ( 2 ) has an optimal solution that is dyadic.

*Why:* Open since 1975 (conjectured by Seymour). The Local Dyadic Conjecture implies this conjecture because every vertex of an ideal clutter's covering polyhedron is an integral corner.

*In Lean:* Defined via clutters, polyhedral integrality of P(C) (every extreme point of P(C) lies in ℤ^E), and existence of a dyadic optimal solution to the dual packing LP. In Lean, this relies on Mathlib's polyhedral convex set definitions and linear programming duality.

### OP-324 · Optimal list replicability bound of order log M log N

- **topic** learning · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.20657, Sec. 1, paragraph 3 — *A polylogarithmic bound for list replicability*

Let $X$ be a finite set of size $N \ge 2$, and let $\mathcal{C} \subseteq \{-1, 1\}^X$ be a concept class of size $M \ge 2$. Is there an absolute constant $C > 0$, independent of $M$ and $N$, such that the list replicability number $\LR(\mathcal{C})$ satisfies $\LR(\mathcal{C}) \le C \log M \log N$? Here $\LR(\mathcal{C}) = \sup_{\varepsilon > 0} \LR(\mathcal{C}, \varepsilon)$, where $\LR(\mathcal{C}, \varepsilon)$ is the minimum positive integer $L$ such that the space $\Delta_{\mathcal{C}}$ of realizable probability distributions on $X \times \{-1, 1\}$ admits a finite closed cover $\{R_a\}_{a \in A}$ of multiplicity at most $L$ and hypotheses $h_a : X \to \mathbb{R}$ such that $\loss_\mu(h_a) \le \varepsilon$ for all $\mu \in R_a$, where $\loss_\mu(h) = \frac{1}{2}\mathbb{E}_{(x,y)\sim\mu}|h(x)-y|$.

> We conjectured in [ 3 ] that a list of size $O(\log M\log N)$ always suffices, and proved that this bound holds for random concept classes.

*In Lean:* Can be stated in Lean using finite types for X and C. The space of realizable distributions is a compact subset of the probability simplex on X × Bool. A closed cover and its multiplicity (the maximum number of cover elements containing a common point) can be formulated using Mathlib's topological notions. Settling small instances (M, N) computationally is not immediately finite without discretization, but can be framed as covering dimension bounds on the realizable distribution simplex.

### OP-24 · Maximum number of stable matchings

- **topic** matching_markets · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2011.00915, Introduction — *At most 3.55^n stable matchings*

A stable-marriage instance of size $n$ has $n$ men and $n$ women, each with a strict total order over all agents of the other side. A perfect matching is stable if no man-woman pair strictly prefer each other to their partners. Let $M(n)$ be the maximum, over all instances of size $n$, of the number of stable matchings. Since $M(a+b)\ge M(a)M(b)$, the limit $\beta=\lim_n M(n)^{1/n}$ exists. Question: determine $\beta$; known $2.28 \lesssim \beta \le 3.55$. In particular, is the classical lower-bound construction (base $\approx 2.28$) optimal?

*Why:* One of the classical open questions on stable marriage from the 1970s literature. For decades the best upper bound was super-exponential; 'A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings' (arXiv:1711.01032) gave c^n with a huge constant, and 'At most 3.55^n stable matchings' (arXiv:2011.00915) brought it to 3.55^n via an entropy method. The best lower bound, Omega(2.28^n), comes from a recursive construction for n a power of 2 and has stood since the 1980s. Exact M(n) is known only for small n.

*In Lean:* Instance: `men : Fin n → (Fin n ≃ Fin n)` and `women : Fin n → (Fin n ≃ Fin n)` as rank functions. Matching: `μ : Fin n ≃ Fin n`. `IsStable inst μ` decidable. `numStable inst := (Finset.univ.filter (IsStable inst)).card`, `M n := Finset.sup univ numStable`. Formalizable pieces: supermultiplicativity `M a * M b ≤ M (a+b)`, explicit lower-bound family, small values `M n` for n ≤ 4 via `decide`. Open: `Tendsto (fun n => (M n : ℝ)^(1/n)) atTop (𝓝 β)` with β unknown.

### OP-25 · Approximately counting stable matchings (FPRAS)

- **topic** matching_markets · **origin** stated · **tractability** 1/5 · **interest** 4/5
- **source** arXiv:1004.1836, Abstract / Introduction — *The Complexity of Approximately Counting Stable Matchings*

Given a stable-marriage instance with $n$ men and $n$ women having complete strict preferences, let $\#SM$ be its number of stable matchings. Question: is there a fully polynomial randomized approximation scheme (FPRAS) for $\#SM$, i.e. a randomized algorithm that, given the instance and $\varepsilon>0$, outputs $Z$ with $\Pr[(1-\varepsilon)\#SM \le Z \le (1+\varepsilon)\#SM]\ge 3/4$ in time polynomial in $n$ and $1/\varepsilon$? This is equivalent (under approximation-preserving reductions) to the existence of an FPRAS for counting independent sets in bipartite graphs (#BIS); it is conjectured that none exists.

*Why:* Exact counting is #P-complete (classical, 1980s). Stable matchings correspond bijectively to downsets (closed sets) of the rotation poset, and every finite poset arises this way, so approximate counting is #BIS-equivalent; 'The Complexity of Approximately Counting Stable Matchings' (arXiv:1004.1836) shows equivalence persists even in restricted attribute models and identifies easy special cases. Resolving it either way would settle the #BIS question, one of the central open problems in approximate counting.

*In Lean:* Hard to state faithfully in Lean/Mathlib: requires a model of randomized polynomial-time computation (none standard in Mathlib). Feasible partial formalizations: the bijection between stable matchings and downsets of the rotation poset, and universality (every finite poset is a rotation poset); the complexity statement would remain informal.

### OP-157 · Polynomial convergence rate for public project redistribution without bounded precision

- **topic** mechanism_design · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.10995, Thm 1.4; the paper does not ask it — *Asymptotically Optimal Public Project Redistribution without Bounded Precision: A Complex-Analytic Proof*

For each integer $n \ge 3$, let $\alpha_n^*$ denote the supremum of the worst-case efficiency ratio $\alpha(M)$ over all deterministic, anonymous, strategy-proof, and ex-post weakly budget-balanced mechanisms $M$ for the public project problem with $n$ agents having arbitrary real valuations in $[0, 1]$. Does there exist a constant $c > 0$ such that $1 - \alpha_n^* = O(n^{-c})$ as $n \to \infty$? If not, what is the optimal convergence rate of $1 - \alpha_n^*$ (for instance, is it $\Theta(1/\log n)$ or $\Theta(1/\log\log n)$)?

*Why:* Theorem 1.4 establishes a deterministic, anonymous, dominant-strategy incentive compatible, and non-deficit mechanism achieving worst-case efficiency ratio $1 - O(1/\log\log n)$ for arbitrary real valuations in $[0, 1]^n$. Under the restrictive bounded precision assumption, earlier work achieved $1 - O(1/n)$. The author explicitly states in Section 7 that no claim is made that $1 - O(1/\log\log n)$ is optimal. Whether the optimal convergence rate without bounded precision is polynomial, e.g. $1 - O(n^{-c})$ for some constant $c > 0$, is completely open.

*In Lean:* Formalizable as an asymptotic statement over sequences of symmetric functions $h_n : [0, 1]^{n-1} \to \mathbb{R}$ satisfying weak budget balance. The question asks whether there exist $c > 0$ and $C > 0$ such that for all $n \ge 3$, there exists an admissible $h_n$ with $\sup_{\theta \in [0,1]^n} L_n(\theta)/S(\theta) \le C n^{-c}$. This involves Mathlib's `Filter.atTop` and basic real inequalities.

### OP-32 · Exact Approximation Ratio of the Random-Offerer Mechanism

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2111.03611 — *Approximately Efficient Bilateral Trade*

There is one seller with value $s\sim F_S$ and one buyer with value $b\sim F_B$, drawn independently with known distributions on $\mathbb{R}_{\ge0}$. In the seller-offering mechanism, the seller posts $p_S(s)\in\arg\max_p (p-s)(1-F_B(p))$ and trade happens iff $b\ge p_S(s)$. In the buyer-offering mechanism, the buyer posts $p_B(b)\in\arg\max_p (b-p)F_S(p)$ and trade happens iff $s\le p_B(b)$. The random-offerer mechanism (RO) runs each with probability $1/2$. Its gains from trade are $\mathrm{RO}=\mathbb{E}[(b-s)\mathbf 1_{\text{trade}}]$, and $\mathrm{FB}=\mathbb{E}[(b-s)^+]$. Question: determine $R^*=\sup_{F_S,F_B}\mathrm{FB}/\mathrm{RO}$. Known: $2.1728\lesssim R^*\le\pi$. Ties in the argmax may be broken in favour of trade.

*Why:* The second-best ratio is now settled at exactly $1/2$ ('Second-Best Bilateral Trade is 1/2 Efficient', arXiv:2606.03849). The tight constant for the simplest dominant-strategy, budget-balanced, IR mechanism is still unknown. The upper bound on $R^*$ went from $8.23$ (arXiv:2111.03611) to $3.15$ ('Improved Approximation to First-Best Gains-from-Trade', arXiv:2205.00140; also 'A Geometric Analysis of Gains from Trade', arXiv:2508.06469) to $\pi$ ('Tighter Bounds for the Random-Offerer Mechanism in Bilateral Trade', arXiv:2607.13959). Lower-bound instances give $2.0749$ ('A New Lower Bound for the Random Offerer Mechanism in Bilateral Trade using AI-Guided Evolutionary Search', arXiv:2603.08679) and about $2.1728$ (arXiv:2607.13959). This kind of question is well suited to explicit-instance certificates in Lean.

*In Lean:* Restrict to finitely supported distributions, i.e., `Finset`-weighted point masses with rational atoms. Then FB and RO are finite sums and the argmax is over finitely many candidate prices (the support points). A lower-bound certificate is a concrete instance with FB/RO ≥ c, proved by `norm_num`/`decide`. An upper bound is a ∀-statement over distributions, which is much harder.

### OP-158 · Tightness of the harmonic residual error bound for iterated trade operations

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.10995, Remark 6.2 — *Asymptotically Optimal Public Project Redistribution without Bounded Precision: A Complex-Analytic Proof*

Let $G: \mathbb{R} \to \mathbb{R}$ be defined by $G(t) = \max\{1-t, 0\}$. For $n \ge 3$ and $\theta = (\theta_1, \dots, \theta_n) \in [0, 1]^n$ with $s = \sum_{i=1}^n \theta_i$, let $\mathsf{T}$ be the averaging operator defined by $(\mathsf{T}f)(t) = \frac{1}{n^2} \sum_{j=1}^n \sum_{k=1}^n f(t - \theta_j + \theta_k)$, and let $E_m = (\mathrm{I} - \mathsf{T})^m G$. Lemma 4.2 shows that for all $m \ge 1$, $|E_m(s)| \le \frac{s}{n H_m} = O(\frac{s}{n \log m})$. Is this harmonic/logarithmic upper bound on $|E_m(s)|$ tight for the iterated trade operator on $G$? That is, does there exist a sequence of profiles $\theta^{(m)}$ such that $|E_m(s)| = \Omega(\frac{s}{n \log m})$, or does $\sup_{\theta \in [0, 1]^n, s > 0} \frac{n |E_m(s)|}{s}$ decay at a faster rate in $m$, such as $O(m^{-c})$ for some $c > 0$?

> Improving the replacement cost from $m2^{m}$ to a polynomial in $m$ would allow $m$ of order a power of $n$ and improve the rate to $1/\log n$ ; a faster-than-logarithmic decay of the residual error would improve it further. We do not know whether either bound is tight for this construction.

*Why:* Lemma 4.2 proves that the aggregate residual error $|(\mathrm{I} - \mathsf{T})^m G(s)|$ is at most $s / (n H_m) \le s / (n \ln m)$. The author notes that it is unknown whether this logarithmic decay is tight or if the residual error decays faster as a function of the number of rounds m.

*In Lean:* This is a statement in operator theory and real analysis on $\mathbb{R}$. The shortfall function $G(t) = \max(1-t, 0)$ is Lipschitz on $\mathbb{R}$. The trade operator $\mathsf{T}$ on bounded Lipschitz functions is a linear combination of shift operators. The quantity $|((\mathrm{I} - \mathsf{T})^m G)(s)| / (s/n)$ is well-defined and continuous in $\theta$. Evaluating concrete profiles for small $m$ can be done by exact rational computation.

### OP-29 · Optimal Truthful-in-Expectation Mechanism for Unrelated-Machine Scheduling

- **topic** mechanism_design · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2301.11905, Sec. 1.1 (Further related work) — *A proof of the Nisan-Ronen conjecture*

There are $n$ machines and $m$ jobs. Machine $i$ privately knows its processing times $t_i=(t_{i1},\dots,t_{im})\in\mathbb{R}_{\ge0}^m$. A randomized mechanism maps a reported profile $t$ to a probability distribution over assignments $\sigma:[m]\to[n]$ and to payments $P_i(t)$. Machine $i$'s expected utility is $P_i(t)-\mathbb{E}_\sigma[\sum_{j:\sigma(j)=i} t_{ij}]$ when evaluated at its true times. The mechanism is truthful in expectation (TIE) if no machine can raise its expected utility by misreporting, whatever the others report. Its approximation ratio is $\rho=\sup_t \mathbb{E}_\sigma[\max_i \sum_{j:\sigma(j)=i} t_{ij}] / \mathrm{OPT}(t)$, where $\mathrm{OPT}(t)$ is the minimum makespan. Question: determine $\rho^*_{\mathrm{TIE}}(n)=\inf$ over TIE mechanisms of $\rho$. Is it bounded by a constant, or does it grow linearly in $n$? The case $n=2$ is also open: find the exact optimal ratio for two machines.

*Why:* The deterministic Nisan–Ronen conjecture (ratio $n$) was proved in arXiv:2301.11905, so randomization is now the main open question in truthful scheduling. Known bounds: $2-1/n\le\rho^*_{\mathrm{TIE}}(n)\le (n+5)/2$, and fractional mechanisms achieve $(n+1)/2$. For universally truthful mechanisms, 'Universally truthful mechanisms for scheduling' (arXiv:2609.12621) shows a lower bound of $n/12-o(n)$ for discrete-support mechanisms and an upper bound of $n/2+o(n)$. That separates them from the TIE question, which is still open. For $n=2$ the bounds are $1.5$ and about $1.587$ ('Copula-based Randomized Mechanisms for Truthful Scheduling on Two Unrelated Machines', arXiv:1306.3909).

*In Lean:* Fin n machines, Fin m jobs, times t : Fin n → Fin m → ℝ≥0. A mechanism is alloc : (Fin n → Fin m → ℝ≥0) → PMF (Fin m → Fin n) with payments pay : … → Fin n → ℝ. TIE is a ∀-statement over unilateral deviations, using expectations over a finitely supported PMF. The ratio is defined with iSup over profiles where OPT > 0. Target theorems: a lower bound `∀ M, TIE M → ratio M ≥ f n` or an upper bound via an explicit construction. A good Lean-sized subgoal is n = 2 with a small number of jobs.

### OP-83 · Truthful polynomial-communication mechanism beating 1/2 for two XOS valuations

- **topic** mechanism_design · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.06773, Sec. 5, Two-Bidder Settings — *The Hardness of Dominant Strategy Mechanism Design, Revisited*

Consider a two-bidder combinatorial auction on a set $M$ of $m$ items, where each bidder $i \in \{1, 2\}$ has an XOS valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$, meaning $v_i(S) = \max_{k \in K_i} \sum_{e \in S} a_{k, e}^{(i)}$ for a finite collection of nonnegative additive supporting clauses $a_k^{(i)}$. Does there exist a constant $\varepsilon > 0$ and an individually rational, no-negative-transfers truthful (ex-post Nash or dominant-strategy incentive-compatible) mechanism using at most $\operatorname{poly}(m)$ bits of communication that attains expected social welfare at least $(1/2 + \varepsilon) \max_{S \subseteq M} (v_1(S) + v_2(M \setminus S))$ on every pair of XOS valuations $(v_1, v_2)$?

> Although we beat a $1/2$ -approximation for submodular valuations with a universally DSIC mechanism, it is still open whether a polynomial-communication truthful mechanism can beat a $1/2$ -approximation for XOS valuations.

*In Lean:* In Lean, items are a finite type `α` of cardinality `m`. A valuation is a function `v : Finset α → ℝ≥0` with `v ∅ = 0` and monotonicity. An XOS valuation is defined by `∃ (c : Finset (α → ℝ≥0)), ∀ s, v s = (c.image (fun a => ∑ i ∈ s, a i)).max' ...`. A two-player communication protocol is an extensive-form game of length bounded by `poly m` whose terminal leaves specify a partition `(S₁, S₂)` of `α` and payments `(p₁, p₂)`. Truthfulness means for each player `i`, reporting their true strategy is a dominant strategy (DSIC) or ex-post Nash equilibrium against truthful play. Approximation factor is `(v₁ S₁ + v₂ S₂) / (⨆ S, (v₁ S + v₂ (sᶜ)))`. The question asks if `sup_{protocols} inf_{(v₁, v₂)} ratio ≥ 1/2 + ε` for some fixed `ε > 0`.

### OP-84 · Tight deterministic DSIC approximation ratio for XOS combinatorial auctions

- **topic** mechanism_design · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.06773, Sec. 5, Beyond Reductions to Simultaneous Lower Bounds — *The Hardness of Dominant Strategy Mechanism Design, Revisited*

For an auction with $m$ items and parameter $\gamma \in [\log m, m]$, let $\mathsf{DSIC_{XOS}}(m, \gamma)$ denote the best social welfare approximation ratio attainable by a deterministic, individually rational, no-negative-transfers DSIC mechanism using at most $2^\gamma$ communication when bidders have XOS valuations. The paper proves a lower bound $\mathsf{DSIC_{XOS}}(m, \gamma) = \Omega((m/\gamma)^{1/5})$. Is the true optimal approximation ratio $\mathsf{DSIC_{XOS}}(m, \gamma) = \tilde{\Theta}((m/\gamma)^{1/2})$, matching the known bound for maximal-in-range truthful mechanisms, or can deterministic DSIC mechanisms achieve an approximation ratio $o((m/\gamma)^{1/2})$?

> For submodular, XOS, and subadditive valuations, the optimal approximation guarantee for deterministic truthful mechanisms which are either MIR, implementable with value queries, or computationally efficient is $\tilde{\Theta}((m/\gamma)^{1/2})$ [ 36 , 19 ] . However, simultaneous algorithms for subadditive valuations can attain an $O(m^{1/3})$ -approximation. Thus, if the correct answer is also $\tilde{\Theta}((m/\gamma)^{1/2})$ for deterministic DSIC mechanisms, new techniques would be required for a tight lower bound.

*In Lean:* In Lean, for each $m \in \mathbb{N}$ and communication budget $2^\gamma$, define $\mathsf{DSIC_{XOS}}(m, \gamma)$ as the infimum approximation ratio over all deterministic IR, NNT, DSIC mechanisms using communication at most $2^\gamma$. The property that this ratio is $\tilde{\Theta}((m/\gamma)^{1/2})$ would be formalized as: there exist constants $c_1, c_2 > 0$ such that for all $m$ and $\gamma \in [\log m, m]$, $c_1 (m / (\gamma \log m))^{1/2} \le \mathsf{DSIC_{XOS}}(m, \gamma) \le c_2 (m \log m / \gamma)^{1/2}$.

### OP-156 · Tightness of conjectured worst-case efficiency bounds for public project redistribution with n >= 6

- **topic** mechanism_design · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.10995, Sec. 7 — *Asymptotically Optimal Public Project Redistribution without Bounded Precision: A Complex-Analytic Proof*

Consider the public project problem with $n \ge 6$ agents and cost normalized to $1$. Agent $i$ reports $\theta_i \in [0, 1]$, and the social surplus under the efficient decision is $S(\theta) = \max\{s, 1\}$, where $s = \sum_{i=1}^n \theta_i$. In an anonymous Groves redistribution mechanism, agent $i$ receives a payment determined by a symmetric function $h: [0, 1]^{n-1} \to \mathbb{R}$ of the other agents' reports $\theta_{-i}$. The mechanism satisfies ex-post weak budget balance (non-deficit) if the retained revenue $L(\theta) = \sum_{i=1}^n h(\theta_{-i}) - (n-1)S(\theta) \ge 0$ for all $\theta \in [0, 1]^n$. The worst-case efficiency ratio is defined by $\alpha(M) = \inf_{\theta \in [0, 1]^n} \frac{S(\theta) - L(\theta)}{S(\theta)} = 1 - \sup_{\theta \in [0, 1]^n} \frac{L(\theta)}{S(\theta)}$. What is the exact optimal worst-case efficiency ratio $\alpha_n^* = \sup_h \alpha(M_h)$ for $n = 6$ (and for general $n \ge 6$), and do the upper bounds on $\alpha_n^*$ conjectured in 2012 match the optimal ratio for all $n \ge 6$?

> Exact worst-case optimal mechanisms are known only for $n\leq 5$ [ 19 , 11 ] , where they match the conjectured upper bounds of [ 19 ] ; for larger $n$ it is not known whether those bounds are tight, and the present mechanism, whose guarantee is informative only for populations in the thousands, says nothing about them.

*Why:* The paper settles the asymptotic question as n approaches infinity without bounded precision, but highlights that exact optimal mechanisms remain open for all fixed n >= 6.

*In Lean:* In Lean 4, agent profiles can be formalized as functions `θ : Fin n → ℝ` with `∀ i, θ i ∈ Set.Icc 0 1`. An anonymous Groves mechanism is determined by a symmetric function `h : (Fin (n-1) → ℝ) → ℝ`. Non-deficit is `∀ θ, (n - 1) * max (∑ i, θ i) 1 ≤ ∑ i, h (θ ∘ Fin.succAbove i)`. The worst-case efficiency ratio is the infimum over `θ` of `(S(θ) - L(θ)) / S(θ)`. For fixed small $n$, such as $n = 6$, verifying conjectured upper bounds or certifying lower bounds via linear programming over piecewise-linear structures can be cast as optimization problems.

### OP-304 · Approximation ratio of 5/2 for Mixed-Percentile two-facility location on the line

- **topic** mechanism_design · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.18006, Conjecture A.2 — *Truthful Two-Facility Location with Candidate Locations in Metric Spaces*

In the two-facility location problem with candidate locations on the line metric (ℝ, |·|), where n agents have private positions and known approval preferences over two distinct facilities, does the universally strategyproof mechanism Mixed-Percentile achieve an expected approximation ratio of at most 5/2 with respect to the social cost?

> On the line, Mixed-Percentile has approximation ratio at most $5/2$ in terms of the social cost.

*Why:* The paper proves a lower bound of 5/2 for universally strategyproof mechanisms on the line for social cost and an upper bound of 3 with Serial-Pair. An LLM produced a proof candidate that Mixed-Percentile achieves 5/2, but it was too long and complex to verify by hand, so the authors posed it as Conjecture A.2.

*In Lean:* Formalize the metric space (ℝ, |·|), a finite candidate set C ⊆ ℝ with |C| ≥ 2, n agents with approval preferences over two facilities, and the Mixed-Percentile randomized mechanism. The conjecture is: for all profiles x, the expectation of SC(w) under Mixed-Percentile is at most (5/2) * min_c SC(c). Finite instances with rational coordinates can be evaluated via exact arithmetic.

### OP-370 · Worst-case approximation ratio of the better of separate selling and bundling

- **topic** mechanism_design · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.24973, Sec. 7, paragraph 1 — *Improved Approximation and Tight Competition for Simple Auctions*

For an additive buyer with $m$ independent items distributed according to a product distribution $D = \prod_{j=1}^m F_j$ on $\mathbb{R}_{\ge 0}^m$ with finite monopoly revenues, let $\mathrm{REV}(D)$ denote the optimal truthful, individually rational auction revenue, $\mathrm{SREV}(D) = \sum_{j=1}^m \sup_{p \ge 0} p \Pr[V_j \ge p]$ denote the revenue from selling items separately, and $\mathrm{BREV}(D) = \sup_{p \ge 0} p \Pr[\sum_{j=1}^m V_j \ge p]$ denote the revenue from selling the grand bundle at a single price. What is the exact worst-case approximation ratio $\sup_D \frac{\mathrm{REV}(D)}{\max\{\mathrm{SREV}(D), \mathrm{BREV}(D)\}}$, currently known to lie in the interval $[2.11, 1 + \pi^2/6] \approx [2.11, 2.645]$?

> An immediate open problem is to close the approximation gap. Another direction is to find simple auction formats that compete with optimal revenue from several original bidders.

*Why:* The paper narrows the worst-case approximation ratio C = sup_D REV(D) / max{SREV(D), BREV(D)} to the interval [2.11, 1 + π^2/6] ≈ [2.11, 2.645], leaving the exact tight constant open.

*In Lean:* In Lean 4, an instance can be formalized by defining a product measure on ℝ≥0^m, the space of truthful individually rational mechanisms (represented by subgradients of convex utility functions or menus of (allocation, payment)), REV as the supremum of expected payments, SREV as the sum of single-item monopoly revenues sup_p p * P(V_j >= p), and BREV as the bundle monopoly revenue sup_p p * P(∑ V_j >= p). Finite instances with discrete rational distributions can be evaluated computationally to check lower bounds.

### OP-28 · Constant-Factor Truthful Mechanism for XOS/Submodular Combinatorial Auctions

- **topic** mechanism_design · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2010.01420 — *Improved Truthful Mechanisms for Subadditive Combinatorial Auctions: Breaking the Logarithmic Barrier*

There are $n$ bidders and a set $M$ of $m$ items. Each bidder $i$ has a private valuation $v_i:2^M\to\mathbb{R}_{\ge0}$ with $v_i(\emptyset)=0$. It is monotone and XOS, meaning $v_i(S)=\max_{\ell} \sum_{j\in S} a^{i}_{\ell j}$ for finitely many nonnegative additive clauses $a^i_\ell$. Submodular valuations are a special case. A mechanism learns about valuations only through value queries ($S\mapsto v_i(S)$) and demand queries (prices $p\in\mathbb{R}^M_{\ge0}\mapsto$ some $S\in\arg\max_S v_i(S)-\sum_{j\in S}p_j$). It may use at most $\mathrm{poly}(n,m)$ queries and computation. It outputs a partition of items to bidders and payments. It is universally truthful if it is a probability distribution over deterministic mechanisms in each of which truthful reporting is a dominant strategy for every bidder. Its approximation ratio is $\sup_{v} \mathrm{OPT}(v)/\mathbb{E}[\sum_i v_i(A_i)]$. Question: is there a universally truthful (or at least truthful-in-expectation) mechanism of this kind whose approximation ratio is $O(1)$, independent of $n$ and $m$? Equivalently, can truthful mechanisms match the constant-factor approximation that non-truthful polynomial-query algorithms achieve?

*Why:* This is the central open problem on the price of truthfulness in combinatorial auctions. Without incentives, constant factors are easy: $1-1/e$ for XOS with demand queries. Truthful mechanisms went from $O(\log m\log\log m)$ and $O(\sqrt{\log m})$ to $O((\log\log m)^3)$ for submodular/XOS bidders (arXiv:1911.02716) and to $O((\log\log m)^3)$ for subadditive bidders (arXiv:2010.01420). With value queries alone, polynomially many queries provably cannot give better than an $m^{\Omega(1)}$ ratio (see the discussion in arXiv:1911.02716 and 'Limitations of randomized mechanisms for combinatorial auctions', arXiv:1109.1055). The demand-query case is wide open: no super-constant lower bound for truthful mechanisms is known, and no communication separation between truthful mechanisms and algorithms is known either.

*In Lean:* Needs a custom query/communication model. Represent valuations as functions Finset (Fin m) → ℝ≥0 with an XOS predicate. A mechanism is an adaptive decision tree whose internal nodes are value or demand queries and whose leaves are an allocation (a partition) plus payments. Model a randomized mechanism as a PMF over trees. Truthfulness is ∀ i v v'_i, utility_i(truthful) ≥ utility_i(misreport) in every tree in the support. The statement is ∃ c, ∃ family of mechanisms with depth ≤ poly(n,m), approx ratio ≤ c. Ruling this out would need a lower-bound framework, so a Lean statement is feasible but heavy. A useful first step is the finite 'n=2, m small' sanity version.

### OP-517 · Polynomial-time decidability of zero excess for wiring diagrams

- **topic** np_completeness · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.03808, Sec. 9, open problem 1 — *Computing distances in braid-move graphs, higher Bruhat orders, and oriented-matroid mutation graphs is NP-hard*

Can one decide in polynomial time whether a given pair of wiring diagrams of m pseudolines has braid-move excess 0, that is, whether their braid-move distance equals their Hamming distance |D| (the number of triples of wires whose orientations differ)?

> whether a pair of wiring diagrams has excess $0$ , i.e. whether $d_{\mathrm{br}}=|D|$ ? By the packet criterion (Lemma 2.8 ) this is an ordering problem: choose one of the two arc orders for every $4$ -set $P$ with $|D\cap\binom{P}{3}|=4$ so that the union of all arc orders (unique when $|D\cap\binom{P}{3}|\in\{2,3\}$ ) is acyclic.

*Why:* The paper shows that deciding whether braid distance is at most K is NP-complete in general, but leaves open whether the special case of zero excess (where the braid distance equals the trivial Hamming lower bound |D|) is solvable in polynomial time.

*In Lean:* Wiring diagrams on m pseudolines correspond to reduced words of the longest permutation w_0 in the symmetric group S_m modulo 2-commutations, or equivalently to signotopes in B(m, 2). For two signotopes s, v : Finset (Fin m) -> Bool on 3-subsets, the Hamming distance |D| counts triples where s and v disagree. The question asks whether the property d_br(s, v) = |D| can be decided in polynomial time in m. In Lean, wiring diagrams and signotopes can be formalized as maps on triples of Fin m satisfying the single-sign-change condition on 4-sets. Small instances can be decided by finite graph search on B(m, 2).

### OP-74 · Complexity of width-2 ReLU verification

- **topic** np_completeness · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.06092, Sec. 6 — *Fractal Gadgets for Neural Networks: The Complexity of the Narrow Regime*

Let N : [0,1] → ℝ be a feedforward ReLU neural network with rational weights and biases where each hidden layer has width at most 2. Is the verification problem on [0,1]—deciding whether there exists x ∈ [0,1] such that N(x) = 0—NP-hard, or is it decidable in polynomial time? Concomitantly, is the discrete verification problem NP-hard: given such a width-2 network N and an integer n ≥ 1, deciding whether there exists x in DD_{1,3}^{(n)} := {∑_{i=1}^n a_i 4^{-i} : a_i ∈ {1,3}} such that N(x) = 0?

> Several concrete open problems remain: (i) the complexity of width- $2$ verification (conjectured $\operatorname{NP}$ -hard); (ii) whether the $\#\operatorname{P}$ - and $\operatorname{PP}$ -completeness results extend from the encoding set to $[0,1]$ , which would require an injective filter; and (iii) whether the lifting to $[0,1]$ can be carried out at width $3$ .

*Why:* The paper shows that ReLU verification is polynomial-time solvable at width 1, NP-complete at width 3 on the discrete encoding set DD_{1,3}^{(n)}, and NP-complete at width 4 on [0,1]. Width 2 is conjectured NP-hard but remains open in both the discrete and continuous settings.

*In Lean:* A feedforward ReLU network is represented by an alternating composition of affine maps and coordinate-wise ReLU activations x ↦ max(x, 0). The width is the maximum dimension of the hidden layers. The verification problem asks whether {N | ∃ x ∈ [0,1], N(x) = 0} is NP-hard for width-2 networks under polynomial-time many-one reductions from 3-SAT, or alternatively decidable in polynomial time. Mathlib provides real arithmetic, continuous piecewise-affine functions, and basic complexity/computability primitives.

### OP-445 · Complexity of partitionability for Cohen-Macaulay simplicial complexes

- **topic** np_completeness · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27083, Question 6.1 — *Partitionability is NP-complete*

Is the decision problem Partitionability—which asks whether a given finite simplicial complex $\Delta$ (presented by its facets) admits a partitioning of its face poset into boolean intervals $[\phi(\sigma), \sigma]$ indexed by its facets $\sigma$—NP-complete when the input is restricted to Cohen-Macaulay simplicial complexes?

> I do not know if partitionability is NP-complete when restricted to Cohen-Macaulay complexes.

*Why:* The reduction in the paper produces complexes with trivial Euler characteristic but highly nontrivial homology, so they are never Cohen-Macaulay. Whether partitionability remains NP-complete for Cohen-Macaulay complexes is explicitly posed as Question 6.1.

*In Lean:* In Lean 4, a simplicial complex can be represented as an downward-closed family of finite subsets of a vertex type (`AbstractSimplicialComplex` in Mathlib). Cohen-Macaulayness is defined algebraically via vanishing of local cohomology of its Stanley-Reisner ring or topologically via vanishing of reduced homology of vertex links and the complex itself. Partitionability is the existence of a map $\phi \colon \mathrm{facets}(\Delta) \to \Delta$ such that $\phi(\sigma) \subseteq \sigma$ and the boolean intervals $[\phi(\sigma), \sigma]$ partition $\Delta$. NP-completeness is stated via a polynomial-time reduction from an NP-complete problem.

### OP-447 · NP-completeness of partitionability for two-dimensional pseudomanifolds

- **topic** np_completeness · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.27083, Sec. 6, after Question 6.2 — *Partitionability is NP-complete*

Is the decision problem Partitionability NP-complete when restricted to pure 2-dimensional pseudomanifolds (finite pure 2-dimensional simplicial complexes in which every edge is contained in at most two triangles)?

> The full conjecture of Kleinschmidt and Onn [ 14 ] , that Partitionability is NP-complete already for $2$ -dimensional pseudomanifolds, also remains open.

*Why:* The original 1995 conjecture asked for NP-completeness on pseudomanifolds. The construction in the paper uses edges belonging to three triangles (for gluing tetrahedral boundaries and in the clause gadget), leaving the pseudomanifold case open.

*In Lean:* A pure 2-dimensional simplicial complex $\Delta$ is a 2-pseudomanifold if every edge is contained in at most two triangles, and its dual graph on triangles is connected. Partitionability asks for a partition into boolean intervals $[\phi(\sigma), \sigma]$ for each triangle $\sigma$. NP-completeness requires exhibiting a polynomial-time reduction from an NP-complete problem to partitionability of 2-pseudomanifolds.

### OP-520 · Complexity of mutation reachability in uniform oriented matroids

- **topic** np_completeness · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.03808, Sec. 9, open problem 4 — *Computing distances in braid-move graphs, higher Bruhat orders, and oriented-matroid mutation graphs is NP-hard*

For fixed rank r >= 7, what is the computational complexity of deciding whether two given uniform oriented matroids of rank r on n elements belong to the same connected component of the mutation graph G_{n,r}? In particular, is this reachability problem solvable in polynomial time, or is it NP-hard or PSPACE-complete?

> For $r\geq 7$ and $n\geq r+17$ the mutation graphs $\mathcal{G}_{n,r}$ are disconnected [ 17 ] . What is the complexity of deciding whether two uniform oriented matroids are connected by mutations?

*Why:* Since recent work of Gu and Knauer showed that mutation graphs of uniform oriented matroids can be disconnected for r >= 7 and n >= r + 17, testing whether two uniform oriented matroids lie in the same mutation component is a natural algorithmic problem whose computational complexity is completely open.

*In Lean:* Let r >= 7 be a fixed integer. Given two uniform chirotopes chi_1, chi_2 of rank r on n elements, decide if there exists a sequence of mutations connecting them. In Lean, this can be stated as decidability of the reflexive transitive closure of the mutation adjacency relation on uniform chirotopes. For small n and r, connectivity can be decided by breadth-first search.

### OP-519 · Membership of oriented matroid mutation distance in NP for binary distance bounds in rank at least 4

- **topic** np_completeness · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.03808, Sec. 9, open problem 3 — *Computing distances in braid-move graphs, higher Bruhat orders, and oriented-matroid mutation graphs is NP-hard*

For each fixed integer r >= 4, is the problem Dist_r (deciding whether the mutation distance between two uniform chirotopes of rank r on n elements is at most K, where K is encoded in binary) in NP? Equivalently, is the diameter of every connected component of the uniform oriented matroid mutation graph G_{n,r} bounded by a polynomial in n?

> Is $\textup{{Dist}}_{r}$ in NP for $r\geq 4$ when $K$ is given in binary? For the higher Bruhat orders this holds by the diameter bound ( 1 ) (Corollary 8.7 ); for mutation graphs it would follow from a polynomial bound on the diameters of the components of $\mathcal{G}_{n,r}$ , as in Proposition 7.6 for rank $3$ .

*Why:* The paper proves that Dist_r is NP-complete when K is given in unary, but binary K remains open because no polynomial bound on the diameter of components of the mutation graph is known for rank r >= 4.

*In Lean:* Let r >= 4 be a fixed integer. Uniform chirotopes of rank r on n elements are defined by the Grassmann-Plucker sign conditions. The mutation graph G_{n,r} has edges between chirotopes differing in exactly one basis. Dist_r takes two uniform chirotopes and an integer K given in binary, asking whether their distance in G_{n,r} is at most K. Membership in NP would follow if the diameter of every connected component of G_{n,r} is bounded by a polynomial in n. In Lean, this can be stated as the existence of a polynomial p(n) such that any two reachable chirotopes are connected by a path of length at most p(n).

### OP-183 · Fully Adaptive vs. Partially Adaptive Approximation Ratios under Deferred Commitment

- **topic** online_algorithms · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.13775, Sec. 5, para. 3 — *A $1/2$-Approximation for Pandora's Problem with Deadlines*

Under a common deferred commitment rule (either deferred-to-deadline or deferred-until-stopping) in Pandora's problem with deadlines, can efficient fully adaptive algorithms achieve a strictly better worst-case approximation ratio against the fully adaptive optimum than partially adaptive algorithms?

> In the classical Pandora’s problem, Weitzman’s partially adaptive rule is optimal even against fully adaptive policies, whereas our separation shows that deadlines make partial adaptivity strictly weaker. Under a common deferred commitment rule, can efficient fully adaptive algorithms achieve better approximation guarantees than partially adaptive algorithms?

*In Lean:* Formalize the classes of fully adaptive and partially adaptive policies under a chosen deferred commitment rule (either deferred-to-deadline or deferred-until-stopping). The question asks for the supremum over all instances of the adaptivity gap: whether $\inf_{\mathcal{I}} (\sup_{\pi \in \mathrm{FA}} u(\pi) / \sup_{\pi \in \mathrm{PA}} u(\pi)) > 1$ implies that polynomial-time fully adaptive policies can guarantee a strictly better approximation factor against the optimum than any polynomial-time partially adaptive policy can. Finite discrete distributions allow checking specific instances computationally via Markov decision processes.

*Note:* not formalizable: Open Problem OP-183 asks whether efficient (polynomial-time) fully adaptive algorithms can achieve a strictly better worst-case approximation ratio against the fully adaptive optimum than partially adaptive algorithms in Pandora's problem with deadlines (arXiv:2610.13775, Sec. 5, para. 3).

This problem cannot be faithfully stated in Lean 4 with what Mathlib and the current knowledge base provide, for the following fundamental reasons:

1. Absence of complexity classes for real-valued / online optimization:
`PandoraDeadlineInstance` is formalized with real-valued costs `Fin n → ℝ` and distributions over `Finset ℝ`. Because `ℝ` is uncountable, these instances cannot be encoded as words over a finite alphabet for Turing machines. Mathlib's computability framework (`Mathlib/Computability/TuringMachine/Computable.lean`) only defines polynomial-time computability (`TM2ComputableInPolyTime`) for functions between types with finite alphabet encodings (`ea : α → List αΓ`). Mathlib contains no complexity classes or computability framework for real-valued stochastic optimization or Markov decision processes.

2. Trivialization by Classical.choice / Classical.skolem if efficiency is omitted:
In Lean's classical logic, any complexity-free formulation of an "algorithm" (a function `alg : (inst : PandoraDeadlineInstance) → AdaptivePolicy inst.n`) achieving approximation ratio `c` against `optDUS` is logically equivalent by `Classical.skolem` to the pointwise existence `∀ inst, ∃ π, c * optDUS inst ≤ expectedUtilityDUS inst π`. Because `optDUS inst` is defined as `⨆ π, expectedUtilityDUS inst π`, for every instance and any constant `c < 1` (e.g. `c = 0.8`), such a policy always exists. Thus, unconstrained fully adaptive algorithms trivially achieve ratio `0.8`, which already strictly exceeds the upper bound of `0.778` for partially adaptive policies established by Theorem 3 of arXiv:2610.13775. The entire open problem is whether this separation survives when restricted to polynomial-time algorithms; omitting efficiency trivializes the open problem into a known supremum tautology.

3. Large new theory required:
Faithfully formalizing OP-183 requires:
(a) A discrete rational formulation of Pandora's problem with deadlines (`RationalPandoraInstance`) equipped with canonical binary encodings (`List Bool`);
(b) A formal theory of polynomial-time online algorithms / interactive Turing machines that take instance encodings and realization histories and compute probing and commitment decisions in time polynomial in the instance size;
(c) An execution semantics connecting interactive Turing machines to `AdaptivePolicy` trees and their expected net utility;
(d) Complexity-bounded definitions of the optimal approximation ratios achievable by polynomial-time fully adaptive versus polynomial-time partially adaptive algorithms.
Developing this extensive computability and complexity-theoretic framework for online algorithms is a substantial new theory well beyond the scope of existing Mathlib and knowledge base foundations.

### OP-30 · Optimal Competitive Ratio for Prophet Secretary

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:1507.01155 — *Prophet Secretary*

Let $X_1,\dots,X_n$ be independent nonnegative random variables with known distributions $F_1,\dots,F_n$. A uniformly random permutation $\pi$ is drawn and the values are revealed in the order $X_{\pi(1)},X_{\pi(2)},\dots$. After each value is revealed, an online algorithm must irrevocably either stop and receive that value or continue. It may use the distributions, the past values and the identities of the variables seen so far. Let $\alpha^*=\inf_{n,F_1,\dots,F_n}\sup_{\mathrm{ALG}} \mathbb{E}[\mathrm{ALG}]/\mathbb{E}[\max_i X_i]$. Question: determine $\alpha^*$. Known: $0.688\le\alpha^*\le 0.7235$.

*Why:* This is the canonical random-order prophet inequality. It sits between the adversarial-order prophet inequality, where $1/2$ is tight, and the i.i.d. case, where the constant $\approx0.745$ is tight. The original paper (arXiv:1507.01155) gave $1-1/e$. 'Prophet Secretary and Matching: the Significance of the Largest Item' (arXiv:2411.01191) gives $0.688$, beating the $0.675$ barrier for blind strategies. 'Prophet Inequalities: Separating Random Order from Order Selection' (arXiv:2304.04024) gives the upper bound $0.7235$. The gap is still about $0.035$.

*In Lean:* Use n : ℕ, distributions μ : Fin n → ProbabilityMeasure ℝ≥0, and a uniform permutation from `Equiv.Perm (Fin n)`. A policy is a sequence of stopping rules that are measurable in the revealed prefix. Define val(policy) via Mathlib integrals. Upper-bound statements (∃ instance, ∀ policy, val ≤ c·E[max]) are cleaner to formalize than lower bounds. A finitely supported (discrete) version avoids most measure theory.

### OP-33 · Strong Matroid Secretary Conjecture (1/e for Every Matroid)

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** Matroids, Secretary Problems, and Online Mechanisms (SODA 2007); restated as Conjecture 1.1 in arXiv:2609.19118, Conjecture 1.1 of arXiv:2609.19118 — *Matroids, Secretary Problems, and Online Mechanisms*

Let $M=(E,\mathcal I)$ be a matroid on $n$ elements with distinct (adversarial) weights $w:E\to\mathbb{R}_{>0}$. Elements arrive in a uniformly random order. On arrival of an element, the algorithm learns how it compares in weight with all previously arrived elements (ordinal model), or its weight. It may query independence of subsets of arrived elements and must irrevocably accept or reject it, keeping the accepted set in $\mathcal I$. Conjecture: for every matroid there is such an algorithm with $\mathbb{E}[w(\mathrm{ALG})]\ge \frac1e\, w(\mathrm{OPT})$. A stronger form asks that every element of the max-weight basis $\mathrm{OPT}$ is accepted with probability $\ge 1/e$. The constant $1/e$ would be best possible, as the rank-1 uniform matroid (classical secretary problem) shows.

*Why:* The constant-ratio matroid secretary conjecture was claimed resolved in September 2026 ('The Matroid Secretary Conjecture is True', arXiv:2609.14555, ratio $1/4$; improved to $1/3.1462$ in arXiv:2609.17782). The sharp constant $1/e$ is the remaining well-known target. 'On the Strong Matroid Secretary Conjecture and Beyond' (arXiv:2609.19118) and 'The Strong Secretary Conjecture is True for Linear Matroids' (arXiv:2609.20797) prove it for linear matroids. These cover graphic, regular and transversal matroids and gammoids. General matroids are open, and so are non-representable families such as sparse paving matroids.

*In Lean:* Mathlib has `Matroid α`, with `Matroid.Indep` and `Matroid.Base`. Fix `M : Matroid (Fin n)` and `w : Fin n ↪o ℝ`, and take a uniform permutation in `Equiv.Perm (Fin n)`. Model an online policy as a function of the prefix order-type that returns accept/reject, with the constraint that the accepted set stays independent. The statement is ∀ M, ∃ policy, ∀ w, E[w(ALG)] ≥ w(OPT)/e. A finite check for small matroids (n ≤ 7, as in arXiv:2609.19118) is feasible by `decide`-style enumeration only for tiny cases.

### OP-235 · Asymptotic Ratio Between Greedy and Optimal Online Assignment on the Cycle Metric

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.15776, Sec. 11.1, Open Problem 1 — *Exact and Asymptotic Analysis of Greedy Online Facility Assignment on Cycle Metrics*

Consider the online facility assignment problem on a cycle metric of circumference $n$ with $n$ unit-capacity facilities located at integer vertices $\{0, 1, \ldots, n-1\}$, where $n$ requests arrive independently and uniformly at random on the cycle and each must be assigned immediately to an available facility. Let $G_n$ be the expected total assignment cost under the nearest-available greedy policy, and let $V_n^*$ be the expected total assignment cost under the optimal stochastic online policy. Does the limit $\lim_{n \to \infty} \frac{G_n}{V_n^*}$ exist, and if so, is it equal to 1 (asymptotic optimality of greedy) or strictly greater than 1?

> Determine the first-order asymptotic behavior of $V_{n}^{\star}$ , the expected cost of the optimal stochastic online policy. In particular, does   $\lim_{n\to\infty}\frac{G_{n}}{V_{n}^{\star}}$    exist, and, if so, what is its value? The exact computations for small $n$ reported here do not resolve this question.

*In Lean:* The expected greedy cost G_n can be defined via the exact product formula G_n = (n/4) * \sum_{d=0}^{n-1} \prod_{j=1}^d (1 - j/n) or via the gap Markov chain. The optimal online expected cost V_n^* is defined by dynamic programming backward induction on subsets of Fin n using the piecewise-polynomial Bellman integral operator h(A, B). The asymptotic ratio question asks whether Filter.Tendsto (fun n : ℕ => G_n / V_n^*) Filter.atTop (nhds L) holds for some real L, and whether L = 1.

### OP-283 · Optimal Deterministic Competitive Ratio for Paging with Delay on at Least Two Holes

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.18767, Sec. 7 — *Two Holes Make a Difference: Deterministic Paging with Delay and Deadlines*

Let $k \ge 2$ and $n \ge k+2$. In the online paging problem with delay, an online algorithm manages a cache of size $k$ from a universe of $n$ pages. Requests arrive with arrival times $a_r$ and continuous, nondecreasing, unbounded delay cost functions $\operatorname{delay}_r(t - a_r)$ satisfying $\operatorname{delay}_r(0) = 0$. Serving a request requires having its page in cache at or after arrival; fetching a page into cache costs 1, evictions are free, and serving at time $s_r$ incurs delay cost $\operatorname{delay}_r(s_r - a_r)$. What is the optimal deterministic competitive ratio achievable by an online algorithm on $n \ge k+2$ pages? In particular, does there exist a deterministic online algorithm achieving competitive ratio $2k+1$, or is the optimal ratio strictly greater than $2k+1$?

> One open question is to determine the optimal deterministic competitive ratio for paging with delay on at least $k+2$ pages.

*In Lean:* Can be stated in Lean by defining page universes (such as `Fin n`), cache configurations as subsets of size k, request sequences with delay functions, deterministic online transition functions, and competitive ratios against offline optima. For small configurations like k=2, n=4, candidate finite-state strategies and adversarial sequences can be evaluated computationally using `decide` on discretized delay models.

### OP-361 · Competitive ratio of Greedy for online triangle-free-crossing matching

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23130, Sec. 5, Conjecture 5.1 — *Online geometric matching and segments block points*

Let P ⊂ ℝ² be a finite set of points in general position. A set of straight-line segments L with endpoints in P is triangle-free-crossing if no three segments in L pairwise cross (their relative interiors do not pairwise intersect). A triangle-free family L of ℓ segments blocks an unmatched point set Q ⊂ ℝ² (in general position with L) if for every pair of distinct points u, v ∈ Q, the segment uv pairwise crosses two segments of L that cross each other, so that L ∪ {uv} is not triangle-free. Let β_△(ℓ) be the maximum cardinality of a point set blocked by a triangle-free family of ℓ segments. Is it true that for every positive integer ℓ, β_△(ℓ) ≤ ℓ? Equivalently, does the deterministic Greedy algorithm for online triangle-free-crossing geometric matching have asymptotic competitive ratio at least 2/3?

> For online triangle-free-crossing matching, does Greedy have asymptotic competitive ratio at least $2/3$ ? We believe it does. This is equivalent to the following.

*In Lean:* Define points in ℝ² in general position. Two open segments cross if their relative interiors intersect. A segment family is triangle-free-crossing if no three segments pairwise cross. A family of ℓ segments blocks a point set Q if every segment uv with u, v ∈ Q crosses two crossing segments of the family. The blocking number β_△(ℓ) is the maximum size of such a blocked set. The conjecture β_△(ℓ) ≤ ℓ can be formulated as a universal statement over all triangle-free configurations of ℓ segments and points blocked by them. For small fixed ℓ (such as ℓ = 1, 2, 3), the property is decidable over the reals using CAD or SMT encodings.

### OP-362 · Deterministic online algorithm beating two-thirds competitive ratio for k-crossing matching

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23130, Sec. 5, first bullet — *Online geometric matching and segments block points*

In the online geometric k-crossing matching problem, an adversary presents a sequence of n points in ℝ² in general position one by one. Upon the arrival of each point v, an online algorithm must either irrevocably match v to an existing unmatched point u or leave v unmatched, subject to the constraint that in the resulting geometric matching L, each straight-line segment crosses the relative interior of at most k other matched segments. For every fixed integer k ≥ 1, does there exist a deterministic online algorithm that achieves an asymptotic competitive ratio strictly greater than 2/3?

> For online $k$ -crossing matching with $k\geq 1$ , is there a deterministic algorithm with asymptotic competitive ratio strictly greater than $2/3$ ?

*In Lean:* An online geometric matching algorithm is modeled as a causal sequence of decisions: given the sequence of arriving points in ℝ² in general position, upon arrival of each point it irrevocably matches it to an unmatched earlier point or leaves it unmatched. The k-crossing condition is that in the resulting graph on segments, every vertex has degree at most k (each matched segment crosses at most k other matched segments). The asymptotic competitive ratio compares the number of matched points to n (the offline optimum). Formalizing the existence of an algorithm achieving ratio > 2/3 requires defining a deterministic policy function and proving a lower bound on the matching size across all point sequences.

### OP-364 · Optimal randomized competitive ratio for online noncrossing geometric matching

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.23130, Sec. 5, fifth bullet — *Online geometric matching and segments block points*

In the online noncrossing geometric matching problem, points in ℝ² in general position arrive one by one, and an algorithm must irrevocably match arriving points with noncrossing straight-line segments. What is the supremum of competitive ratios ρ achievable by randomized online algorithms against an oblivious adversary? (The best known bounds establish that ρ lies in [0.67034, 6/7].)

> For online noncrossing matching, what is the optimal competitive ratio of randomized algorithms?

*In Lean:* A randomized online algorithm for noncrossing matching against an oblivious adversary can be represented via distributions over deterministic strategies (Yao's minimax principle). The competitive ratio is the infimum over all finite inputs in general position of E[|ALG(I)|] / OPT(I), where OPT(I) = n/2 for an even number n of points in convex or general position. Mathlib's probability library can express the expectation. The current best bounds are 0.67034 ≤ ρ ≤ 6/7.

### OP-475 · Exact Consistency-Robustness Frontier for Non-Clairvoyant Scheduling with Predictions

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.29037, Sec. 5, paragraph 4 — *Near-Optimal Consistency-Robustness Bounds for Non-Clairvoyant Scheduling*

Consider single-machine non-clairvoyant scheduling of $n$ jobs to minimize total completion time $\sum_{i=1}^n C_i$, where job sizes $\mathbf{x} \in \mathbb{R}_{>0}^n$ are unknown in advance and predictions $\mathbf{y} \in \mathbb{R}_{>0}^n$ are provided. For a given consistency parameter $\lambda \in [0, (n-1)/(n+1)]$, let $\rho^*(n, \lambda)$ denote the optimal robustness achievable by any deterministic $(1+\lambda)$-consistent online scheduling algorithm. The paper proves that $\Phi^{(n)}(\lambda) \le \rho^*(n, \lambda) \le \Psi_n(\lambda) \le \frac{3}{2} \Phi^{(n)}(\lambda)$, where $\Phi^{(n)}(\lambda)$ is the piecewise lower bound obtained from the Order-$\alpha$ System and $\Psi_n(\lambda) = \max_{s \in [n]} \frac{2\lambda n^2 + ((n-1)/(n+1) - \lambda)s(2n+1-s)}{\lambda n(n+1) + ((n-1)/(n+1) - \lambda)s(s+1)}$ is the upper bound attained by the Modified Two-Stage Schedule (mTSS). Determine the exact value of $\rho^*(n, \lambda)$ for all $n \ge 5$ and $\lambda \in (0, (n-1)/(n+1))$, and in particular decide whether $\rho^*(n, \lambda) = \Phi^{(n)}(\lambda)$ or whether an algorithm alternating between Round-Robin and predicted-order processing strictly improves upon $\Psi_n(\lambda)$.

> Finally, closing the small gap for finite $n\geq 5$ may require new technical ideas, particularly on the upper bound front. To this end, we conjecture that optimal robustness may require repeated cycles of RR and committing to the predicted order.

*Why:* The paper establishes that for any $n \ge 2$ and admissible $\lambda$, the upper bound $\Psi_n(\lambda)$ achieved by the Modified Two-Stage Schedule (mTSS) algorithm is at most $3/2$ times the multi-stage lower bound $\Phi^{(n)}(\lambda)$. For $n \ge 5$, closing the remaining gap between the lower bound $\Phi^{(n)}(\lambda)$ and the upper bound $\Psi_n(\lambda)$ is left open, and the authors conjecture that repeated cycles of Round-Robin and committing to the predicted order may achieve optimal robustness.

*In Lean:* Define the single-machine scheduling model with preemptive execution, total completion time cost functional, clairvoyant optimum $\mathrm{OPT}(\mathbf{x}) = \min_{\pi \in \mathfrak{S}_n} \sum_{i=1}^n (n+1-i) x_{\pi(i)}$, consistency (worst-case competitive ratio on consistent instances $\mathbf{x}=\mathbf{y}$), and robustness (worst-case competitive ratio over all instances). Define the optimal robustness $\rho^*(n, \lambda) = \inf_{\mathcal{A} \text{ is } (1+\lambda)\text{-consistent}} \sup_{\mathbf{x}, \mathbf{y}} \mathrm{ALG}(\mathcal{A}, \mathbf{x}, \mathbf{y}) / \mathrm{OPT}(\mathbf{x})$. State the lower bound $\Phi^{(n)}(\lambda)$ from the piecewise Order-$\alpha$ system and the upper bound $\Psi_n(\lambda)$. For small fixed $n$ (such as $n=5$), determine whether $\rho^*(n,\lambda) = \Phi^{(n)}(\lambda)$ or whether an algorithm with multiple Round-Robin phases strictly beats $\Psi_n(\lambda)$.

### OP-31 · Free-Order (Order-Selection) Prophet Inequality Constant

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2204.01425 — *Order Selection Prophet Inequality: From Threshold Optimization to Arrival Time Design*

Let $X_1,\dots,X_n$ be independent nonnegative random variables with known distributions. Before any value is revealed, the gambler chooses a permutation $\pi$ (it may depend on the distributions). Values $X_{\pi(1)},X_{\pi(2)},\dots$ are then revealed one by one and the gambler stops irrevocably at most once, receiving the current value. Let $\beta^*=\inf_{n,F}\sup_{\pi,\tau}\mathbb{E}[X_{\pi(\tau)}]/\mathbb{E}[\max_i X_i]$, where $\tau$ ranges over stopping times. Let $\gamma\approx0.7451$ be the i.i.d. prophet constant: the unique $\gamma$ with $\int_0^1 \big(y(1-\ln y)+1/\gamma-1\big)^{-1}dy=1$. Then $\beta^*\le\gamma$. Question: is $\beta^*=\gamma$, i.e., is the worst case for free order attained by i.i.d. instances? Known: $0.7258\le\beta^*\le\gamma$.

*Why:* This is a natural and well-known question: does the power to choose the order fully recover the i.i.d. guarantee? 'Order Selection Prophet Inequality: From Threshold Optimization to Arrival Time Design' (arXiv:2204.01425) raised the lower bound from 0.669 to 0.725. 'Prophet Inequality: Order selection beats random order' (arXiv:2211.04145) gives 0.7258. 'Prophet Inequalities: Separating Random Order from Order Selection' (arXiv:2304.04024) shows random order is strictly worse (at most 0.7235). It is open whether $\beta^*$ equals $\approx0.745$.

*In Lean:* Same setup as OP-30, but with an outer sup over π : Equiv.Perm (Fin n). The i.i.d. constant can be defined as the root of the integral equation in ℝ using `intervalIntegral`. Conjecture: ∀ n F, ∃ π τ, E[X_{π τ}] ≥ γ · E[max]. A finitely supported distribution version is the realistic first target.

### OP-236 · Sharp Asymptotic Constant for Expected Offline Optimum Facility Assignment on Cycle

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.15776, Sec. 11.1, Open Problem 2 — *Exact and Asymptotic Analysis of Greedy Online Facility Assignment on Cycle Metrics*

Let $C_n$ be the cycle of circumference $n$ with $n$ unit-capacity facilities at integer vertices $\{0, 1, \ldots, n-1\}$, and let $X_1, \ldots, X_n$ be independent uniform random arrivals on $C_n$. Let $O_n = \mathbb{E}[\mathrm{OPT}_n^{\mathrm{off}}]$ be the expected cost of the optimal offline assignment $\min_{\sigma \in S_n} \sum_{i=1}^n d(X_i, \sigma(i))$. The paper proves that $1/\sqrt{24\pi} \le \liminf_{n \to \infty} O_n / n^{3/2} \le \limsup_{n \to \infty} O_n / n^{3/2} \le \frac{1}{4}\sqrt{\pi/2}$. Does the limit $\lim_{n \to \infty} O_n / n^{3/2}$ exist, and what is its exact value?

> Let $O_{n}=\mathbb{E}[\mathrm{OPT}_{n}^{\mathrm{off}}]$ . Theorem 12 , together with $O_{n}\leq G_{n}$ , determines the order $n^{3/2}$ but not the leading constant for $O_{n}$ . It remains to determine whether $O_{n}/n^{3/2}$ converges and, if it does, to identify its limit.

*In Lean:* Continuous uniform distribution on the circle ℝ / nℤ and optimal matching / circular 1-Wasserstein distance between n i.i.d. points and the fixed facility set {0, 1, ..., n-1}. The question is whether O_n / n^(3/2) tends to a real limit as n → ∞ using Mathlib's Filter.Tendsto.

### OP-476 · Consistency-Robustness Tradeoff for Weighted Non-Clairvoyant Scheduling with Predictions

- **topic** online_algorithms · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.29037, Sec. 5, paragraph 3 — *Near-Optimal Consistency-Robustness Bounds for Non-Clairvoyant Scheduling*

In single-machine non-clairvoyant scheduling with known job weights $w_1, \dots, w_n > 0$, unknown processing times $x_1, \dots, x_n > 0$, and predicted processing times $y_1, \dots, y_n > 0$, the objective is to minimize the total weighted completion time $\sum_{i=1}^n w_i C_i$. For $\lambda > 0$, characterize the optimal consistency-robustness tradeoff. In particular, does there exist a deterministic online algorithm that is $(1+\lambda)$-consistent and achieves robustness $O(\sqrt{1/\lambda})$ as $\lambda \to 0$ for arbitrary job weights, matching the unweighted case?

> First, a natural extension is to characterize near-optimal consistency–robustness tradeoffs for non-clairvoyant scheduling with known job weights and predicted processing times, complementing existing results for weighted scheduling with other forms of predictions ( Lindermayr and Megow, 2022 ) .

*Why:* While the unweighted setting is resolved up to a factor of $3/2$ (and up to leading-order asymptotics $1/\sqrt{\lambda}$), non-clairvoyant scheduling with known job weights and predicted processing times remains open. In this setting, offline scheduling orders jobs by Smith's ratio $w_i / x_i$, so inaccurate predictions distort both the length and the priority order.

*In Lean:* Extend the total completion time objective to weighted completion times $\sum_{i=1}^n w_i C_i$ with known weights $w_i > 0$ and unknown processing times $x_i > 0$, where the clairvoyant offline optimum is given by Smith's rule (sorting jobs by non-increasing $w_i / x_i$). Define $(1+\lambda)$-consistency and robustness with respect to this weighted offline benchmark. The goal is to formulate and prove lower and upper bounds on the optimal robustness as a function of $n$, $\lambda$, and the weight profile, testing whether the $O(\sqrt{1/\lambda})$ asymptotic robustness scaling holds.

### OP-93 · Linear-exponent resolution lower bound for multiplier associativity

- **topic** proof_complexity · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.08988, Sec. 10, para. 3 — *Associativity of Multiplication Is Hard for Resolution*

Let $\mathsf{Assoc}_n$ be the unsatisfiable CNF formula encoding the associativity of $n$-bit multiplication under a strip-local multiplier encoding (such as the standard array multiplier or Wallace-tree multiplier). Does there exist an absolute constant $c > 0$ such that for all sufficiently large $n$, every resolution refutation of $\mathsf{Assoc}_n$ requires size at least $2^{c n}$?

> We leave open whether $\mathsf{Assoc}_{n}$ requires resolution refutations of size  $2^{\Omega(n)}$ , and whether the hardness can be made concrete at practical bit-widths.

*Why:* The paper proves a resolution size lower bound of 2^{Ω((n/log n)^{1/4})} by embedding an m-vertex bipartite expander matching instance into n = O(m^4 log m) bits. A linear exponent 2^{Ω(n)} would match the maximal hardness possible for resolution on formulas with O(n) or O(n^2) variables.

*In Lean:* Can be formalized in Lean 4 using propositional CNF formulas and the resolution calculus (represented as a DAG of derivation steps ending in the empty clause). Mathlib's logic libraries provide foundations for propositional formulas and truth assignments. The statement asserts the nonexistence of a resolution refutation of size less than $2^{c n}$ for the formula Assoc_n. Small concrete instances for n = 2, 3, 4 are decidable by SAT solver computation or brute force resolution search.

### OP-94 · Proof complexity of multiplier associativity in Cutting Planes and Polynomial Calculus

- **topic** proof_complexity · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.08988, Sec. 10, para. 4 — *Associativity of Multiplication Is Hard for Resolution*

Let $\mathsf{Assoc}_n$ be the CNF formula encoding the associativity of $n$-bit multiplication under a strip-local multiplier architecture. Does $\mathsf{Assoc}_n$ require super-polynomial (or exponential) size refutations in Cutting Planes (CP), and in Polynomial Calculus with Resolution (PCR) over any field $\mathbb{F}$?

> It also remains open to determine the proof complexity of multiplier associativity in polynomial calculus (with or without resolution) and in cutting planes. Our reduction yields no lower bound in either case, since the perfect-matching principle has small proofs in both. Nevertheless, we conjecture that (bit-level) multiplier associativity remains hard for these systems as well.

*Why:* Word-level associativity admits O(n^2)-length polynomial calculus proofs, but extracting bit-level equalities from word-level equalities is known to require exponentially many monomials. The paper's reduction from bipartite expander matching fails to give lower bounds for Cutting Planes or Polynomial Calculus because the matching principle has small proofs in both systems.

*In Lean:* Requires formalizing Cutting Planes (CP derivations using integer linear inequalities and division rounding) and Polynomial Calculus with Resolution (PCR derivations of polynomial equations over a field). The property to state is that any CP or PCR refutation of Assoc_n has size (number of lines or monomials) bounded below by n^ω(1) or 2^{n^Ω(1)}. Small cases can be checked via linear programming / integer programming solvers or computer algebra systems.

### OP-95 · Tight resolution lower bound for multiplier commutativity and distributivity

- **topic** proof_complexity · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2610.08988, Sec. 10, para. 6 — *Associativity of Multiplication Is Hard for Resolution*

Let $\mathsf{Comm}_n$ and $\mathsf{Dist}_n$ be the CNF formulas encoding the negation of commutativity $\mathbf{x}\mathbf{y} = \mathbf{y}\mathbf{x}$ and distributivity $\mathbf{x}(\mathbf{y}+\mathbf{z}) = \mathbf{x}\mathbf{y} + \mathbf{x}\mathbf{z}$ for $n$-bit multipliers, respectively. Does every resolution refutation of $\mathsf{Comm}_n$ (and $\mathsf{Dist}_n$) require size $\Omega(n^6 \log n)$?

> Finally, we conjecture that the $O(n^{6}\log n)$ -size resolution proofs of commutativity and distributivity found by Beame and Liew [ 5 ] are asymptotically optimal. A matching lower bound would show that SAT solvers inherently struggle with these identities, since proofs of this size are already prohibitive at practical bit-widths.

*Why:* Upper bounds of size O(n^6 log n) in resolution were previously established for commutativity and distributivity of multiplication. Proving a matching Ω(n^6 log n) lower bound would show that CDCL solvers inherently require high-degree polynomial time even on these degree-two identities.

*In Lean:* Requires defining resolution refutations of CNF formulas in Lean 4. The formula Comm_n (respectively Dist_n) is defined by two multiplier encodings computing x*y and y*x (respectively x*(y+z) and x*y+x*z) feeding into a miter asserting output inequality. The theorem asserts that any resolution refutation has size at least c * n^6 * log n for some c > 0. Small bit-widths (e.g. n = 2, 3) can be checked computationally.

### OP-316 · Bound of n / 2 on the matching index of monochromatic-edge GHZ graphs

- **topic** quantum · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.22190, Sec. 1.2, paragraph 'Absence of bichromatic edges or multi-edges' — *Connectivity Bounds for GHZ Graphs*

Let $G = (V, E)$ be a finite loopless multigraph with $n = |V| > 4$ vertices in the ordinary edge-colouring setting (where each edge has a single colour, without bichromatic half-edges). Let $\mu(G)$ denote the matching index of $G$, defined as the maximum number of feasible monochromatic inherited vertex colourings attainable by any GHZ edge-colouring and non-zero complex edge-weighting of $G$. Is $\mu(G) < n/2$ for every such graph $G$?

> They further conjectured that the maximum dimension achievable for an $n>4$ vertex graph is less than $\dfrac{n}{2}$ when bichromatic edges are absent.

*Why:* Posed by Cervera-Lierta et al. (2022) using SAT solvers; the best current general upper bound for simple graphs is $n/\sqrt{2}$ by Chandran and Gajjala (2024).

*In Lean:* Stated in terms of the matching index $\mu(G)$ of a loopless multigraph $G$ with `n = Fintype.card V > 4`. The inequality asserts `μ(G) < n / 2` (or equivalently `μ(G) ≤ (n - 1) / 2` for integer matching index).

### OP-315 · Krenn-Gu conjecture on the matching index of multigraphs on more than four vertices

- **topic** quantum · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.22190, Conjecture 5 — *Connectivity Bounds for GHZ Graphs*

Let $G = (V, E)$ be a finite loopless multigraph with $|V| > 4$. An edge colouring $c : E \to \mathbb{N}$ and non-zero weight assignment $w : E \to \mathbb{C} \setminus \{0\}$ make $G$ an edge-coloured, edge-weighted graph $G_c^w$. A perfect matching $M$ of $G$ induces an inherited vertex colouring $vc_M : V \to \mathbb{N}$ where each vertex receives the colour of its incident matching edge. The weight of an inherited vertex colouring $vc$ is $w(vc) = \sum_{M \in \mathcal{M}_{vc}} \prod_{e \in M} w(e)$, where $\mathcal{M}_{vc}$ is the set of perfect matchings inducing $vc$. The graph $G_c^w$ is a GHZ graph if every feasible monochromatic inherited vertex colouring has weight $1$ and every non-monochromatic inherited vertex colouring has weight $0$. The matching index $\mu(G)$ is the maximum number of feasible monochromatic inherited vertex colourings over all GHZ weightings and colourings of $G$. Is $\mu(G) \le 2$ for every loopless multigraph $G$ with $|V| > 4$?

> For every loopless multigraph $G$ with $|V(G)|>4$ , we have $\mu(G)\leq 2$ .

*Why:* The central open conjecture bridging photonic quantum experiments and graph theory, widely publicized with cash prizes.

*In Lean:* Can be formalized using a multigraph structure on a finite vertex type `V` with `Fintype V`. An edge colouring is a function `c : E → C` and weights are non-zero complex numbers `w : E → ℂ`. Perfect matchings can be represented as subgraphs where every vertex has degree 1. The inherited vertex colouring and its weight are expressed as finite sums and products in `ℂ`. The conjecture asserts that for any loopless multigraph with `Fintype.card V > 4`, the number of feasible monochromatic inherited vertex colourings in any GHZ weighting is at most 2. For any fixed small graph, the existence of weights satisfying the polynomial system can be studied via quantifier elimination or SAT/SMT encodings.

### OP-20 · Optimal metric distortion of randomized ordinal voting rules

- **topic** social_choice · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2111.03694 — *Metric Distortion Bounds for Randomized Social Choice*

Voters $V$ ($|V|=n$) and candidates $C$ ($|C|=m$) lie in a common (pseudo)metric space $d$. Each voter reports a strict ranking of $C$ consistent with $d$ (if $d(v,a)<d(v,b)$ then $v$ ranks $a$ above $b$). A randomized ordinal rule $f$ maps each ranking profile $\sigma$ to a probability distribution over $C$. Social cost: $SC_d(c)=\sum_{v\in V} d(v,c)$. The distortion of $f$ is $\sup_{n,m,\sigma}\ \sup_{d \text{ consistent with } \sigma} \mathbb{E}_{c\sim f(\sigma)}[SC_d(c)] / \min_{c'} SC_d(c')$. Question: determine $\alpha^* = \inf_f \mathrm{dist}(f)$. Known: $2.1126 \le \alpha^* \le 2.13713$ (deterministic rules: optimal value is exactly 3).

*Why:* A natural conjecture that randomized rules achieve distortion 2 was refuted by the lower bound approaching 2.1126 as the number of candidates grows ('Metric Distortion Bounds for Randomized Social Choice', arXiv:2111.03694). The first constant separation from 3 was 2.753 ('Breaking the Metric Voting Distortion Barrier', arXiv:2306.17838). In Aug-Sep 2026 the upper bound dropped rapidly: 5/2 ('An improved bound for the randomized metric distortion problem', arXiv:2608.17863), 2.1441 ('Improving Randomized Metric Distortion to 2.1441', arXiv:2608.29308), and 2.13713 ('Stable Voting Rules on the Edge of Optimal Metric Distortion', arXiv:2609.08259), within 0.025 of the lower bound. The exact optimum, and whether the lower-bound construction is tight, remain open. The m=3 case is resolved exactly in arXiv:2111.03694.

*In Lean:* Use `Fin n` voters, `Fin m` candidates, distances `d : Fin n → Fin m → ℝ≥0` satisfying the quadrilateral/triangle constraints induced by a pseudometric on `Fin n ⊕ Fin m` (or quantify over a `PseudoMetricSpace X` with embeddings). Rule: `f : Profile n m → (Fin m → ℝ)` with nonneg entries summing to 1. Define `distortion f : ℝ≥0∞` as an iSup. Open statement: identify `⨅ f, distortion f`; formalizable sub-goals: `∀ f, 2.1126 ≤ distortion f` type statements for fixed m, or 'there is no rule with distortion < c' for explicit finite instances.

### OP-23 · Do 2-approximately stable committees always exist?

- **topic** social_choice · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:1910.14008, Sec. 5 (Open Questions), last bullet; companion question: exactly stable lotteries (first bullet) — *Approximately Stable Committee Selection*

There are $n$ voters and a finite candidate set $C$ with unit weights; a committee is a subset $S\subseteq C$. Each voter $v$ has a complete transitive (weak) preference $\succeq_v$ over all subsets of $C$ that is monotone: $S_1\subseteq S_2 \Rightarrow S_2\succeq_v S_1$. Fix a size limit $K\ge1$. For $c\ge1$, a committee $S$ with $|S|\le K$ is $c$-approximately stable if for every committee $S'$ (of any size $K'=|S'|$), the number of voters who strictly prefer $S'$ to $S$ is strictly less than $c\,\frac{K'}{K}\,n$. ($c=1$ is the core.) Question: for every such instance, does a 2-approximately stable committee exist? It is known that $c$ cannot be below 2 in general, and that $c=32$ always suffices (16 when exactly stable lotteries exist).

*Why:* Stability (core) is the strongest group-fairness notion for committee selection and covers participatory budgeting, facility location and ranking-based committee voting as special cases. Exactly stable committees can fail to exist (cyclic preferences), and Appendix A of arXiv:1910.14008 shows (2-eps)-stable committees may fail to exist even in the ranking setting with unit weights; the same paper proves an O(1) bound (32, improvable to 16 when exactly stable lotteries exist, e.g. ranking and approval settings via 'Group Fairness in Committee Selection', arXiv:1905.04438) and conjectures 2 is tight. In the approval special case the constant has been driven to 2 ('Sequential Phragmén Guarantees 2-Approximate Core Stability', arXiv:2609.29646) and an exact core is claimed (arXiv:2609.11912), so the open frontier is general monotone and ranking preferences. Related open question from the same section: does an exactly stable lottery exist for all monotone preferences (known only for K <= 3)?

*In Lean:* Candidates `Fin m`, voters `Fin n`, preferences `pref : Fin n → Finset (Fin m) → Finset (Fin m) → Prop` as a total preorder (`IsTotalPreorder`) with monotonicity under `⊆`. `stableApprox c K S := S.card ≤ K ∧ ∀ S', ((univ.filter fun v => strictPref v S' S).card : ℝ) < c * S'.card / K * n`. Conjecture: `∀ inst K, 1 ≤ K → ∃ S, stableApprox 2 K S`. The (2-ε) lower-bound family is an explicit finite construction suitable for a Lean proof.

### OP-21 · Maximum size of a Condorcet domain

- **topic** social_choice · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2601.07336, Introduction (exact maximum only known for n <= 8) — *Improved lower bounds for the maximum size of Condorcet domains*

A Condorcet domain on the alternative set $[n]=\{1,\dots,n\}$ is a set $D$ of linear orders on $[n]$ such that for every finite profile of voters with an odd number of voters, each voter's order taken from $D$, the pairwise strict-majority relation is transitive. Equivalently, for every three alternatives $a,b,c$, the restrictions of the orders in $D$ to $\{a,b,c\}$ satisfy a never-condition: some $x\in\{a,b,c\}$ and some position $p\in\{1,2,3\}$ such that $x$ never appears at position $p$ in any restriction. Let $f(n)$ be the maximum $|D|$. Questions: (a) determine $f(9)$ (known $492 \le f(9)$); (b) determine $\lim_{n\to\infty} f(n)^{1/n}$ (known to be at least $2.198139$ and finite).

*Why:* The maximum size of acyclic sets of linear orders is a classical question going back to the early 1990s literature on Condorcet domains. Exact values are known only up to n=8, where f(8)=224 with a unique extremal domain ('The Largest Condorcet Domains on 8 Alternatives', arXiv:2303.15002). Heuristic and supercomputer searches ('New Record-Breaking Condorcet Domains on 10 and 11 Alternatives', arXiv:2303.06524; arXiv:2601.07336) give f(9)>=492, f(10)>=1104, f(11)>=2452 and an asymptotic lower bound Omega(2.198139^n). An exponential upper bound c^n is known but with an implicit constant that gives no realistic value, so the growth rate is wide open. The n=9 case is a finite but very large search.

*In Lean:* Linear orders on `Fin n` as `Equiv.Perm (Fin n)` (rank functions). `IsCondorcetDomain (D : Finset (Equiv.Perm (Fin n))) : Prop` via the never-condition on every 3-subset (decidable). Define `f n := (Finset.univ.filter IsCondorcetDomain).sup Finset.card` (noncomputable in practice for n=9). Open: `f 9 = ?`; partial statements `492 ≤ f 9` (by explicit certificate) are checkable with `decide`/`native_decide` on an explicit domain.

### OP-96 · Polynomial-Time (8/17)-Approximation for Submodular Maximization under a Matroid Constraint

- **topic** submodular · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.07387, Theorem 1.1; the paper does not ask it — *Stronger Hardness for Submodular Maximization Subject to a Matroid Constraint*

Let α* be the supremum of approximation ratios α ∈ [0, 1] for which there exists a randomized polynomial-time algorithm in the value-oracle model that, given an independence oracle for a matroid M = (N, ℐ) and a value oracle for an arbitrary non-negative submodular function f : 2^N → ℝ_{≥ 0}, outputs an independent set S ∈ ℐ such that 𝔼[f(S)] ≥ α · max_{T ∈ ℐ} f(T). Is α* = 8/17? Equivalently, does there exist, for every ε > 0, a polynomial-time value-oracle algorithm achieving an (8/17 - ε)-approximation for non-negative submodular maximization subject to a matroid constraint?

*Why:* Theorem 1.1 proves that in the value-oracle model, no polynomial-time (or sub-exponential time) algorithm can achieve an approximation ratio exceeding 8/17 for maximizing a non-negative submodular function subject to a matroid constraint (even for cardinality or simplified partition constraints). This improves the 2011 inapproximability bound of approximately 0.478. The current best known polynomial-time algorithm (STOC 2024) achieves an approximation ratio of 0.401. This leaves a gap between 0.401 and 8/17 ≈ 0.471. It is open whether 8/17 is the true approximability threshold, i.e., whether an (8/17 - ε)-approximation can be achieved in polynomial time.

*In Lean:* In Lean 4, one defines a finite set `α`, a valuation `f : Finset α → ℝ`, `Submodular f : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t`, `Nonneg f : ∀ s, 0 ≤ f s`, and a matroid `M : Matroid α` (from `Mathlib.Combinatorics.Matroid.Basic`) with independence predicate `M.Indep`. A value-oracle algorithm is formalized as an oracle Turing machine or query model making at most `p(|α|)` queries for a polynomial `p`. The question asks for the existence of an algorithm guaranteeing expected solution value at least `(8/17 - ε) * max {f s | M.Indep s}`.

### OP-322 · Optimal Approximation Ratio for Non-Monotone DR-Submodular Maximization over Down-Closed Sets

- **topic** submodular · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.21072, Sec. 1, eq. (3) and Abstract — *A 0.4584-approximation for DR-submodular maximization over down-closed convex sets*

Let $K \subseteq [0, 1]^n$ be a non-empty compact convex down-closed set, and let $F : [0, 1]^n \to \mathbb{R}_{\ge 0}$ be a continuously differentiable, $L$-smooth DR-submodular function (i.e., coordinatewise $\nabla F(x) \ge \nabla F(y)$ whenever $x \le y$, and $\|\nabla F(x) - \nabla F(y)\|_2 \le L \|x - y\|_2$). An approximation ratio $\alpha \in [0, 1]$ is achievable if there exists an algorithm accessing $F$ via cube-wide value and full-gradient queries and $K$ via a linear maximization oracle that, for every $\varepsilon, \delta \in (0, 1)$, outputs $\widehat{x} \in K$ satisfying $\mathbb{E}[F(\widehat{x})] \ge (\alpha - \varepsilon) \max_{x \in K} F(x) - \delta L D^2$ (where $D = \operatorname{diam}(K)$) with query complexity polynomial in $n, \varepsilon^{-1}, \delta^{-1}$. Let $\alpha^\star$ be the supremum of achievable approximation ratios. What is the value of $\alpha^\star$, and in particular does there exist a polynomial-query algorithm achieving an approximation ratio $\alpha \ge 0.46$?

> Our guarantee and Aggarwal’s hardness bound [ 1 ]  place the optimal approximation ratio for cube-wide value/full-gradient queries and linear maximization, with additive error $\delta LD^{2}$ , in  $[0.4584,0.4705)$ .

*Why:* The paper improves the algorithmic lower bound for non-monotone DR-submodular maximization over down-closed convex sets from 4/9 ≈ 0.4444 to 0.4584, while the symmetry-gap hardness threshold is β* ≈ 0.470439. This leaves the exact optimal approximation ratio in [0.4584, 0.4705) open.

*In Lean:* Formalizing this in Lean 4 requires defining compact convex down-closed subsets of Euclidean space [0, 1]^n (using Mathlib's `Convex`, `IsCompact`, and order relations), C^1 functions with antitone gradients (DR-submodularity), and L-smoothness (Lipschitz gradients). The achievable ratio is defined with respect to polynomial query complexity in value/gradient and linear maximization oracles. Finite-dimensional approximations and symmetry gaps of explicit instances (such as Aggarwal's three-block partition construction) can be checked computationally or symbolically.

## Formalized (a Lean statement exists, not yet settled) (104)

### OP-100 · Maximal secant variety order testable by linear flattenings in even dimensions

- **topic** algebraic_complexity · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.08504, Sec. 1.2, open question (ii) — *Explicit tensors beyond the linear flattening barrier*

Let $n \ge 4$ be an even integer. For a nonzero linear map $L : (\mathbb{C}^n)^{\otimes 3} \to \mathrm{Mat}_{u,v}(\mathbb{C})$ into complex matrices of arbitrary dimensions $u, v \ge 1$, define $\rho(L) = \max_{x,y,z \in \mathbb{C}^n} \mathrm{rank} L(x \otimes y \otimes z)$ and the potency $\mathrm{Pot}(L) = \frac{\max_{T \in (\mathbb{C}^n)^{\otimes 3}} \mathrm{rank} L(T)}{\rho(L)}$. Let $\Pi(n) = \sup_L \mathrm{Pot}(L)$ be the supremum over all nonzero linear flattenings. For an integer $r \ge 1$, the linear flattening method yields a nontrivial equation for the secant variety $\sigma_r((\mathbb{C}^n)^{\otimes 3})$ if and only if $\mathrm{Pot}(L) > r$ for some linear flattening $L$, which occurs if and only if $r \le \lceil \Pi(n) \rceil - 1$. Since $2n - 2 \le \Pi(n) \le 2n - 2 + \frac{2}{n+1} < 2n - 1$, the maximum such integer $r$ is either $2n - 3$ (if $\Pi(n) = 2n - 2$) or $2n - 2$ (if $\Pi(n) > 2n - 2$). What is this maximum integer $r$ for each even $n \ge 4$; in particular, is $\Pi(n) > 2n - 2$?

> For an even integer $n$ , what is the largest $r$ for which the linear flattening method can yield nontrivial equations for $\sigma_{r}$ ? By Corollary 1.3 , $r\in\{2n-3,2n-2\}$ . For $n=2$ , the answer is $r=1$ because $\sigma_{2}=(\mathbb{C}^{2})^{\otimes 3}$ . For odd $n$ , our results show that $r=2n-2$ , and this is achieved by the central Koszul flattening.

*In Lean:* Can be stated in Lean by defining the tensor space `(Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)`, the evaluation of linear flattenings into `Matrix (Fin u) (Fin v) ℂ`, the maximum rank on elementary tensors, and the optimal potency $\Pi(n)$. For a fixed small even dimension such as $n=4$, determining whether $\Pi(4) > 6$ or $\Pi(4) = 6$ translates into whether there exists a linear flattening achieving potency exceeding 6, which can be investigated via representation theory of $\mathrm{SL}_4^{\times 3}$ and invariant theory.

*Nodes:* `op100_linear_flattening_potency_gt_six_dimension_four` (partial), `linear_flattening_testable_antitone` (partial), `linear_flattening_testable_tensor_rank_gt` (partial), `op100_linear_flattening_potency_gt_even` (statement)

### OP-1 · Existence of a 22-multiplication algorithm for 3x3 matrix multiplication over ℤ

- **topic** algebraic_complexity · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.01639, Sec. 8 — *Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers*

Does there exist an algorithm for 3x3 matrix multiplication with integer constants that can be applied recursively (or equivalently, a bilinear decomposition of the 3x3 matrix multiplication tensor over ℤ) using 22 multiplications, or is 23 multiplications the minimum?

> This proof leaves open the question of whether or not a 22-multiplication algorithm is possible for matrix multiplication.

*Why:* The authors prove a lower bound of 22 multiplications for any recursive 3x3 algorithm with integer constants, improving the previous bound of 21. Laderman's 1976 algorithm provides an upper bound of 23. Whether 22 is achievable over the integers remains unresolved.

*In Lean:* Using the paper's Lean formalization, this is stated as either the existence of `L : Decomposition` with `IsValidDecomposition L ∧ L.length = 22`, or the theorem `RecursiveAlgorithmMultiplicationsAtLeast 23`. In Mathlib, this rests on `Matrix (Fin 3) (Fin 3) ℤ` and tensor rank / bilinear identities. An upper bound of 22 can be verified in Lean by `decide` on a concrete certificate of 22 triples of matrices, while the lower bound requires extending the table search and rank-sum arguments.

*Nodes:* `matrix3_tensor_rank_z_le_22` (statement), `matrix3_tensor_rank_z_ge_22` (partial), `matrix3_tensor_rank_z_le_23` (partial), `matrix3_tensor_rank_z_dichotomy` (partial), `matrix3_tensor_rank_z_22_exact` (partial), `matrix3_tensor_rank_le_23_of_comm_ring` (partial), `matrix3_tensor_rank_ge_of_surjective` (partial), `matrix3_tensor_rank_int_ge_of_zmod2` (partial), `matrix3_tensor_rank_int_le_22` (statement), `matrix3_trace_split_reconstruction` (partial), `matrix3_trace_rank_sum_ge_27` (partial), `matrix3_trace_saturation` (partial), `matrix3_saturated_invertible_length_eq_25` (partial), `matrix3_trace_gram_column_factorization` (partial)

*Note:* arXiv:2610.11823v3 (2026-10-19), The rank of 3x3 matrix multiplication over F2 is 23, reports rank 23 also for integer-coefficient bilinear algorithms. Kernel-only source: https://github.com/tejasvi/rank333-f2-kernel, commit 0c7c6173c3dc91cf63972f1fe8980b726dd6a8e6, theorem R22K.Final.rank_ge_23. Not checked in AFTD: Lean 4.30 upstream versus 4.33.1 here; full source reconstruction is about 529504 CPU-hours. Loading archived public artifacts does not recheck their proof bodies. The integer <=22 claim should be refuted through a portable checked F2 lower bound, not pursued as a witness search. IN-155 is working on portable split-flattening constraints only; they do not certify the global lower bound.

### OP-2 · Tensor rank of 3x3 matrix multiplication over F2

- **topic** algebraic_complexity · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.01639, Sec. 7, Table 1 (row 0); the paper does not ask it — *Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers*

Is the tensor rank of 3x3 matrix multiplication over the finite field F2 equal to 22 or 23? That is, does there exist a set of 22 triad products whose F2-linear combinations compute the product of two arbitrary 3x3 matrices over F2, or is the rank at least 23?

*Why:* The paper proves in Lean that the tensor rank of 3x3 matrix multiplication over F2 is at least 22 (class 495 in Wang's table), improving on the lower bound of 21 from Wang (2026) and Yang et al. (2026). Laderman's 1976 decomposition yields an upper bound of 23 over F2. Thus the exact rank over F2 is either 22 or 23, leaving a gap of exactly one.

*In Lean:* In the paper's Lean framework, element 495 of Wang's table corresponds to unconstrained 3x3 matrix multiplication over ℤ/2ℤ (`Bit3x3Matrix`). The problem is whether `TableAtLeast ((table[495]!).map mask_matrix) 23` holds or whether there exists a valid decomposition over F2 of length 22 (`TableAtMost ((table[495]!).map mask_matrix) 22`). A candidate decomposition of length 22 over F2 is finite and verifiable in Lean by `decide`.

*Nodes:* `matrix3_tensor_rank_f2_le_22` (statement), `matrix3_tensor_rank_f2_ge_22` (partial), `matrix3_tensor_rank_f2_le_23` (partial), `matrix3_tensor_rank_f2_dichotomy` (partial), `matrix3_tensor_rank_not_le_22_iff_ge_23` (partial), `matrix3_tensor_rank_le_of_surjective` (partial), `matrix3_tensor_rank_zmod2_le_of_int` (partial), `matrix3_tensor_rank_zmod2_le_22` (statement), `matrix3_tensor_rank_zmod2_ge_22` (partial)

*Note:* arXiv:2610.11823v3 (2026-10-19), The rank of 3x3 matrix multiplication over F2 is 23, reports R_F2(<3,3,3>) = 23 and supplies a kernel-only Lean 4.30 proof at https://github.com/tejasvi/rank333-f2-kernel, commit 0c7c6173c3dc91cf63972f1fe8980b726dd6a8e6. Not checked in AFTD: this checkout uses Lean 4.33.1 and the upstream source rebuild is about 529504 CPU-hours. Keep distinct from settled_in_lean. The rank <= 22 target should be approached by importing the lower bound and proving its negation, not by seeking a 22-term witness.

### OP-105 · Exponent of log n in the Query Complexity of Tarski Fixed Points on the Grid

- **topic** algorithms · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.07055, Theorem 2 and Theorem 3 (Abstract and Sec. 1); the paper does not ask it — *Tarski Fixed Points in Quasi-FPT Queries*

Let $[n]^k$ denote the grid $\{1, \dots, n\}^k$ with the standard componentwise partial order. Let $\operatorname{Tarski}(n, k)$ denote the deterministic query complexity of finding a fixed point of an unknown monotone function $f: [n]^k \to [n]^k$ accessed via an evaluation oracle. Does there exist a constant $c < 1$ and a function $f: \mathbb{N} \to \mathbb{N}$ such that for all $k \ge 3$ and all $n \ge 2$, $\operatorname{Tarski}(n, k) \le f(k) (\log n)^{c \lceil \log_2 k \rceil}$? In particular, for dimension $k = 5$, is $\operatorname{Tarski}(n, 5) = O(\log^2 n)$?

*Why:* The paper achieves a major breakthrough by showing that $\operatorname{Tarski}(n,k) = (\log n)^{\Theta(\log k)}$ up to the $5^k$ factor, proving an upper bound $O(5^k (\log n)^{\lceil \log_2 k \rceil})$ and a lower bound $\Omega((\log n / \mathrm{polylog}(k))^{\lfloor \log_4(6k+4)\rfloor})$. However, this leaves a factor of 2 gap in the exponent of $\log n$ between $\frac{1}{2}\log_2 k$ and $\log_2 k$. For instance, in dimension $k=5$, the known bounds give $\Omega(\log^2 n) \le \operatorname{Tarski}(n,5) \le O(\log^3 n)$. Determining the exact exponent constant $c \in [1/2, 1]$ is the central remaining open question on the asymptotic query complexity.

*In Lean:* In Lean, the problem is formalized over the poset `Fin k -> Fin n` with the pointwise order `Pi.partialOrder`. An oracle is modeled as a function `(Fin k -> Fin n) -> (Fin k -> Fin n)` that is monotone (`Monotone f`). An adaptive deterministic query algorithm is a decision tree or interactive query protocol of depth $d$ that outputs a point $x$ satisfying $f x = x$. The query complexity $\operatorname{Tarski}(n, k)$ is the minimum depth of such a decision tree that succeeds on all monotone $f$. Small finite cases (e.g. small $n$ for $k=5$) can be analyzed via min-max game search or SAT/SMT formulations of decision trees.

*Nodes:* `tarski_query_complexity_five_le_log_sq` (statement)

### OP-98 · Objective-switching approximation for weighted 4-set packing

- **topic** approximation · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.10036, Sec. 5, Extension to weighted k-Set Packing — *Breaking the $\sqrt{3}$ Barrier for Maximum Weighted $3$-Set Packing*

Let an instance of Maximum Weighted $k$-Set Packing consist of a finite collection $\mathcal{S}$ of sets of cardinality at most $k$ on a ground set $U$, together with a positive weight function $w : \mathcal{S} \to \mathbb{Q}_{>0}$. A packing is a subfamily $A \subseteq \mathcal{S}$ of pairwise disjoint sets, with weight $w(A) = \sum_{S \in A} w(S)$. Can the two-phase framework combining squared-weight potential local search with residual linear-objective claw repairs be extended to $k = 4$ to obtain a polynomial-time approximation algorithm for Maximum Weighted $4$-Set Packing with approximation ratio strictly better than the locality gap of squared-weight local search (or strictly less than $2.5$)?

> Determining whether objective switching can still produce a net improvement is a natural test of the framework beyond $k=3$ .

*Why:* The paper breaks the sqrt(3) barrier for k=3 by combining Phase I (squared-weight local search) with Phase II (linear-objective claw repair via auxiliary 9-set packing). For k >= 4, the layered coefficients change and direct claw repairs may occupy up to k^2 ground elements, leaving open whether objective switching yields a net improvement over the squared-weight locality gap.

*In Lean:* In Lean 4, weighted k-set packing can be formalized using `Finset (Finset α)` with each set having cardinality at most k, and a weight function `w : Finset α → ℚ`. A packing is a sub-collection of pairwise disjoint sets. The question asks whether there exists an approximation factor c strictly below the squared-weight locality gap for k=4 (e.g. c < 2.5) achievable by a polynomial-time algorithm combining squared-weight local search with claw-based repairs. Finite instances with bounded universes can be checked by exhaustive search.

*Nodes:* `claws_from_packing_compatible` (partial), `apply_repairs_is_packing` (partial), `apply_repairs_empty` (partial), `op_98_objective_switching_weighted_four_set_packing` (statement)

### OP-132 · Worst-Case State-Complexity Blow-up for Bipartite Cactus Automata

- **topic** automata · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.11717, Sec. 4 — *Every Regular Language Has a Bipartite Cactus Automaton*

Let L be a regular language over a finite alphabet Σ, and let n be the state complexity of L (the number of states of its minimal DFA). What is the optimal upper bound f(n) on the minimum number of states in an ε-free NFA A such that L(A) = L and the transition graph G(A) is a bipartite cactus? In particular, can f(n) be bounded polynomially in n, or is the worst-case blow-up exponential or super-exponential?

> Determining the smallest possible blow-up, either as a function of the input automata or relative to a minimal DFA, is therefore a natural remaining problem.

*In Lean:* In Lean 4, using Mathlib's `Computability.Language` and `Computability.NFA`, define the transition graph of an NFA `A` as a `SimpleGraph A.σ` with an edge between distinct states `u, v` if `∃ a, (u, a, v) ∈ A.step ∨ (v, a, u) ∈ A.step`. A simple graph is a cactus if every edge belongs to at most one simple cycle, and bipartite if it is 2-colorable (`SimpleGraph.Colorable G 2`). The problem asks for the worst-case growth rate of `min_cactus_nfa_states L` as a function of the minimal DFA size `dfa_complexity L`. For fixed finite alphabets and small `n`, the optimal blow-up for concrete benchmark families can be evaluated computationally.

*Nodes:* `min_bipartite_cactus_nfa_states_empty` (partial), `regular_language_has_bipartite_cactus_nfa` (partial), `min_bipartite_cactus_nfa_states_nonempty` (partial), `bipartite_cactus_nfa_polynomial_blowup` (statement)

### OP-148 · Optimal Asymptotic Base Constant for Ambiguity of Finitely Ambiguous NFAs

- **topic** automata · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.08525, Sec. 5, after Theorem 14; the paper does not ask it — *Stronger bounds on the degree of ambiguity of finite automata*

Let M(n) denote the maximum degree of ambiguity (the maximum number of accepting runs on any word) over all trim finitely ambiguous nondeterministic finite automata with n states. What is the value of the asymptotic base constant c = lim_{n -> infty} M(n)^{1/n}? In particular, is c = 1 + Real.sqrt 2, or does there exist an infinite family of finitely ambiguous NFAs with base constant strictly greater than 1 + Real.sqrt 2?

*Why:* The paper proves that every n-state finitely ambiguous NFA has degree of ambiguity at most 2^{O(n)}, improving the long-standing 2^{O(n log n)} bound, and constructs a family of NFAs with ambiguity at least 2 P_{n-2} = Omega((1+sqrt(2))^n), where log_2(1+sqrt(2)) ≈ 1.27155. The upper bound constant in the exponent is of the order of 12-14. The exact optimal base constant c = lim_{n -> infty} M(n)^{1/n} remains unknown and is the central quantitative question left open.

*In Lean:* Define the class of trim finitely ambiguous NFAs on state space `Fin n` with alphabet `Fin σ`. Define the degree of ambiguity as the supremum over all words of the number of accepting runs. State the question of computing the limit or supremum of `(1/n) * Real.log (M n)` where `M n` is the maximum ambiguity over all such NFAs with `n` states. For small `n`, `M n` is decidable by exhaustive search over transition graphs and words up to the pumping bound.

*Nodes:* `finitely_ambiguous_nfa_pell_lower_bound` (partial), `finitely_ambiguous_nfa_single_state_unambiguous` (partial), `pell_family_asymptotic_base` (partial), `optimal_asymptotic_base_constant_finitely_ambiguous_nfa` (statement), `nfa_max_ambiguity_one_le` (partial), `le_nfa_max_ambiguity` (partial)

### OP-359 · Semilinearity of Reachability Relations in Symmetric Two-Counter Machines

- **topic** automata · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.23495, Sec. 1, Related research — *Symmetric two-counter machines*

Let M = (Q, T) be a symmetric 2-counter machine. For each pair of states q, q' ∈ Q, let R_{q, q'} ⊆ ℕ^2 × ℕ^2 denote the set of pairs of counter vectors (u, v) such that configuration (q', v) is reachable from configuration (q, u) in M. Is R_{q, q'} a semilinear subset of ℕ^4 (that is, a finite union of linear sets, or equivalently, definable in Presburger arithmetic)?

> We do not know the exact complexity of symmetric 2- cm s. Neither do we know if the reachability relation of a symmetric 2- cm is semilinear, but we believe it is so.

*Why:* Effective semilinearity of reachability sets is known for 2-VASS and symmetric 2-VASS, and the paper proves effective semilinearity of certain 1-dimensional boundary reachability slices, but leaves open whether the full 4-dimensional reachability relation is semilinear.

*In Lean:* Define the reachability relation between pairs of counter vectors (u, v) ∈ ℕ^2 × ℕ^2 for fixed control states q, q' of a symmetric 2-counter machine. Define semilinear subsets of ℕ^4 as finite unions of linear sets {b + ∑ k_i p_i}. The question asks whether this relation is always semilinear.

*Nodes:* `op_359_symmetric_two_counter_reachability_semilinear` (statement), `symmetric_two_vass_reachability_semilinear` (partial)

### OP-211 · Eventual parity of Grundy values for three-legged spiders

- **topic** combinatorial_games · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.15145, Conjecture 7.4 — *Nim heaps in the Game of Cycles: the parity conjecture fails on trees*

Let S(x, y, z) denote the 3-legged spider tree with x, y, and z markable edges on its three respective legs (so the paths from the centre have lengths x+1, y+1, z+1). For all positive integers x, y with 1 ≤ x ≤ y such that (x, y) is not of the form (1, 2j) for any integer j ≥ 1, does there exist an integer z₀(x, y) such that for all z ≥ z₀(x, y), the Grundy value in the Game of Arrows satisfies g(S(x, y, z)) = z mod 2?

> Let $1\leq x\leq y$ with $(x,y)$ not of the form $(1,2j)$ . Then $\operatorname{g}(S(x,y,z))=z\bmod 2$ for all sufficiently large $z$ . Consequently, for all sufficiently large $z$ the spider $S(x,y,z)$ satisfies the parity conjecture if $x\equiv y\pmod{2}$ and violates it if $x\not\equiv y\pmod{2}$ .

*In Lean:* Define a 3-legged spider S(x, y, z) as a tree consisting of three paths of lengths x+1, y+1, z+1 joined at a central vertex. In Lean, the game state reduces to spider states parameterized by the status of the legs. The statement is: ∀ x y : ℕ, 1 ≤ x → x ≤ y → ¬(x = 1 ∧ Even y) → ∃ z₀ : ℕ, ∀ z : ℕ, z ≥ z₀ → grundyValue (S(x, y, z)) = z % 2. For any concrete fixed pair (x, y), verification for all z ≥ z₀ reduces to a finite checkable certificate as described in Section 8.

*Nodes:* `spider_eventual_parity` (statement), `spider_eventual_parity_twins` (partial), `spider_eventual_parity_two_three` (partial), `spider_grundy_val_one_two` (partial), `spider_grundy_val_one_one_up_to_five` (partial), `spider_grundy_val_one_three_up_to_three` (partial), `spider_grundy_val_two_two_up_to_two` (partial), `op211_eventual_parity_three_legged_spiders` (statement)

### OP-212 · Parity conjecture for trees with bounded internal and leaf threads

- **topic** combinatorial_games · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.15145, Question 11.4 — *Nim heaps in the Game of Cycles: the parity conjecture fails on trees*

Let T be a finite tree. Decompose T into pieces by removing all pendant edges (edges incident to leaves) and splitting at all special vertices (vertices adjacent to leaves). In each piece, a thread is a maximal path whose interior vertices have degree 2; a thread is internal if both of its endpoints have degree at least 3 in the piece, and a leaf thread otherwise. If every internal thread of every piece of T has at most 2 edges, and every leaf thread has at most 3 edges, does the parity conjecture hold for T, that is, does g(T) = m(T) mod 2, where m(T) is the number of markable edges of T?

> Does the parity conjecture hold when all internal threads have at most two edges and all leaf threads at most three?

*In Lean:* Given a status-labelled forest representing a piece of a tree, define a thread as a maximal path whose interior vertices have degree 2, categorized as internal if both endpoints have degree at least 3, and leaf thread otherwise. The property is: ∀ T : Tree, (∀ Q ∈ pieces T, (∀ p ∈ internalThreads Q, length p ≤ 2) ∧ (∀ p ∈ leafThreads Q, length p ≤ 3)) → grundyValue T = markableEdges T % 2. Small cases up to 22 vertices have been verified by exhaustive computational search over all 19,570 twin-free pieces.

*Nodes:* `arrows_parity_of_internal_threads_le_two_leaf_threads_le_three` (statement), `arrows_parity_of_threads_le_two` (partial)

### OP-73 · The Catch-Up conjecture

- **topic** combinatorial_games · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** Game & Puzzle Design 1(2):38–49 (2015), Sec. 3.1 (Optimal Play); Sec. 2.6 and Appendix 5.1 for the odd case — *Catch-Up: A Game in Which the Lead Alternates*

Catch-Up is played on a finite set S of positive integers: player 1 first removes one number; afterwards players alternate, and on a turn the mover keeps removing numbers (adding them to her score) until her score is at least the opponent's, staying strictly behind before her last pick; if she cannot catch up, she takes all remaining numbers and the game ends. Higher final score wins, equal scores draw. Is Catch-Up on {1, ..., N} a draw under optimal play exactly when N(N + 1)/2 is even (N = 0 or 3 mod 4)?

> We have calculated that these games, up to at least N = 20, are draws for optimal play. We believe that this pattern holds for all n, though we have not been able to prove this and can only offer it as a conjecture.

*Why:* When N(N + 1)/2 is odd no draw is possible, since the totals differ by an odd amount (proved in the source). For even N(N + 1)/2 the source computed optimal play up to N = 20 (all draws) and explored N = 23, 24, 27, 28 by Monte-Carlo tree search without contradiction.

*Nodes:* `catch_up_value_icc_eq_draw_of_even_triangular` (statement), `catch_up_value_icc_ne_draw_of_odd_triangular` (partial), `catch_up_value_icc_eleven` (partial), `catch_up_value_icc_eight` (partial)

### OP-104 · Equality of List Chromatic and Chromatic Numbers for Strongly Base-Orderable Matroids

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.07318, Question 3.2 — *A note on the list chromatic number of two matroids*

Let $M$ be a finite matroid. Recall that $M$ is strongly base-orderable if for every pair of bases $B_1, B_2$ of $M$, there exists a bijection $\varphi: B_1 \to B_2$ such that $(B_1 \setminus X) \cup \varphi(X)$ is a basis of $M$ for every subset $X \subseteq B_1$. For two loopless strongly base-orderable matroids $M_1, M_2$ on a common finite ground set $E$, does the common list chromatic number always equal the common chromatic number, that is, $\chi_{\ell}(M_1, M_2) = \chi(M_1, M_2)$?

> Does $\chi_{\ell}(M_{1},M_{2})=\chi(M_{1},M_{2})$ hold whenever $M_{1}$ and $M_{2}$ are strongly base-orderable?

*Why:* The common chromatic number of two strongly base-orderable matroids equals $\max\{\chi(M_1), \chi(M_2)\}$ by a classical result of 1976. Earlier work proved equality $\chi_\ell = \chi$ for transversal matroids (a subclass of strongly base-orderable matroids). This paper proves that $\chi(M_1, M_2) = 2$ implies $\chi_\ell(M_1, M_2) = 2$ for strongly base-orderable matroids, establishing equality when the common chromatic number is at most 2. The case where $\chi(M_1, M_2) \ge 3$ remains open.

*In Lean:* Formalizable using `Matroid` and `matroid_strongly_base_orderable` (which defines strong base-orderability via bijective exchanges on bases) together with `matroid_common_chromatic_number` and `matroid_common_list_chromatic_number`: `∀ (α : Type) [Finite α] (M₁ M₂ : Matroid α), M₁.Loopless → M₂.Loopless → M₁.E = M₂.E → matroid_strongly_base_orderable M₁ → matroid_strongly_base_orderable M₂ → matroid_common_list_chromatic_number M₁ M₂ = matroid_common_chromatic_number M₁ M₂`. Since $\chi \le \chi_\ell$ holds in general, this is equivalent to $\chi_\ell \le \chi$. For small strongly base-orderable matroids, checking 3-list-colorability from 3-colorability is decidable by exhaustive verification.

*Nodes:* `matroid_sbo_common_list_chromatic_eq` (statement), `matroid_sbo_list_colorable_two_of_colorable_two` (partial), `matroid_sbo_common_list_colorable_two_of_common_colorable_two` (partial), `matroid_sbo_common_list_chromatic_eq_of_le_two` (partial)

### OP-205 · Equivalence covering number of cycle powers for power-of-two bandwidth and even order not divisible by the bandwidth

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15635, Theorem 1.3; the paper does not ask it — *Covering powers of cycles with equivalence subgraphs*

Let $k \ge 1$ be an integer such that $k+1 = 2^m$ for some positive integer $m$. Let $n \ge \max\{2k+2, k^2(k+2)\}$ be an even integer such that $k+1$ does not divide $n$. For the cycle graph $C_n$ on $n$ vertices, let $C_n^k$ denote its $k$th power, where two distinct vertices are adjacent if and only if their shortest-path distance along $C_n$ is at most $k$. An equivalence subgraph of $C_n^k$ is a disjoint union of cliques, and $\operatorname{eq}(C_n^k)$ denotes the minimum number of equivalence subgraphs needed to cover all edges of $C_n^k$. Determine the exact value of $\operatorname{eq}(C_n^k)$ in this case; specifically, does $\operatorname{eq}(C_n^k) = 1 + \lceil\log_2(k+1)\rceil$ or does $\operatorname{eq}(C_n^k) = 2 + \lceil\log_2(k+1)\rceil$? In particular, for $k = 3$ (where $k+1 = 4$) and even $n \ge 45$ not divisible by $4$, is $\operatorname{eq}(C_n^3)$ equal to $3$ or $4$?

*Why:* Theorem 1.3 determines the exact value of eq(C_n^k) for all n >= max{2k+2, k^2(k+2)} whenever k+1 is not a power of 2, or (k+1) divides n, or when k+1 is a power of 2 and n is odd. Theorem 1.4 further restricts eq(C_n^k) to {1 + ceil(log_2(k+1)), 2 + ceil(log_2(k+1))} for large n. This leaves open the exact value when k+1 is a power of 2, n is even, and k+1 does not divide n.

*In Lean:* Defined via `SimpleGraph (ZMod n)` where adjacent vertices have cyclic distance at most `k`. An equivalence subgraph is an equivalence relation on `ZMod n` that is a subgraph of `C_n^k`. The equivalence covering number `eq` is the minimal cardinality of a family of equivalence subgraphs covering all edges. For small parameters such as k = 3 and n = 10, deciding whether eq(C_{10}^3) ≤ 3 can be computed via `decide` on an exhaustive search or Boolean satisfiability encoding.

*Nodes:* `simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd` (statement), `simple_graph_equivalence_covering_number_cycle_power_forty_six_three` (partial), `simple_graph_not_has_equivalence_cover_cycle_power_three_of_not_dvd` (partial), `simple_graph_equivalence_covering_number_cycle_power_three_of_mod_four_eq_two` (partial)

### OP-253 · Glove Number of Complete Graphs

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.17602, Conjecture 2 — *Clean handshake sequences*

Let $K_n$ denote the complete graph on $n$ vertices, and let $\mathrm{gl}(K_n)$ denote its glove number. While it is proved that $\mathrm{gl}(K_n) \le n - 1$ for all $n \ge 2$ and that $\mathrm{gl}(K_n) = n - 1$ holds for $n \in \{2, 3, 4, 5\}$, is it true that $\mathrm{gl}(K_n) = n - 1$ for all integers $n \ge 2$?

> In contrast with 2 , the upper bound in 3 is known to be correct for $n=2,3,4,5$ and we conjecture that this holds for all $n$ .

*In Lean:* Formalized using `SimpleGraph.completeGraph (Fin n)` in Mathlib. Glove number is the minimum cardinality of the glove set admitting a clean handshake sequence covering all edges. The conjecture states $\mathrm{gl}(K_n) = n - 1$ for all $n \ge 2$. Small cases such as $n = 6$ can be tested computationally via SAT encoding or exhaustive search.

*Nodes:* `glove_number_complete_graph_conjecture` (statement), `glove_number_complete_graph_upper_bound` (partial), `glove_number_k2` (partial), `glove_number_k3` (partial), `glove_number_k4` (partial), `glove_number_k5` (partial), `glove_number_complete_graph_no_zero_gloves` (partial), `glove_number_complete_graph_eq_iff_ge` (partial), `glove_number_complete_graph_pos` (partial), `glove_number_complete_graph_open_problem` (statement)

### OP-258 · Coincidence of Triangle-Forcing Density Sequences and Decay-Ramsey Sequences

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.20577, Theorem 1.3; the paper does not ask it — *Decay-Ramsey Sequences*

Let $\mathcal{A}$ be the class of non-increasing sequences $\mathbf{a} = (a_i)_{i \ge 1}$ of positive real numbers with $\sum_{i=1}^\infty a_i > 1$. For an integer $k \ge 2$, write $\mathbf{a} \to K_k$ if for all sufficiently large $n$, every edge-colouring $c: E(K_n) \to \mathbb{N}$ with $|c^{-1}(i)| \le a_i \binom{n}{2}$ for all $i \ge 1$ contains a monochromatic $K_k$. Is it true that for every $\mathbf{a} \in \mathcal{A}$, if $\mathbf{a} \to K_3$, then $\mathbf{a} \to K_k$ for all $k \ge 3$? Equivalently, does there exist a sequence $\mathbf{a} \in \mathcal{A}$ such that $\mathbf{a} \to K_3$ but $\mathbf{a} \not\to K_4$?

*Why:* The paper defines a sequence $\mathbf{a} \in \mathcal{A}$ to be Decay-Ramsey if $\mathbf{a} \to K_k$ for all $k \ge 2$. Both of its main negative results (Theorem 1.3 showing non-Decay-Ramsey for divergent series $\sum a_i = \infty$, and Proposition 1.5 showing non-Decay-Ramsey for exponential sequences $C \beta^i$) actually establish the strictly stronger conclusion that $\mathbf{a} \not\to K_3$. It is left open whether the property $\mathbf{a} \to K_3$ is strictly weaker than being Decay-Ramsey, or whether forcing monochromatic triangles already forces monochromatic cliques of all sizes.

*In Lean:* Stated in Lean 4 using `SimpleGraph.completeGraph (Fin n)` and edge-colourings. The property `DecayRamsey (a : ℕ+ → ℝ) := ∀ k ≥ 2, Arrow a k` versus `Arrow a 3`. Mathlib's `Combinatorics.SimpleGraph.Clique` provides `IsNClique`. Determining whether $\mathbf{a} \to K_3$ implies $\mathbf{a} \to K_4$ for a specific test sequence on small graphs could be explored computationally by bounding the clique numbers of density-constrained edge-colourings.

*Nodes:* `op_258_triangle_forcing_implies_decay_ramsey` (statement), `decay_ramsey_arrow_mono` (partial)

### OP-270 · Exact value of the k-color Ramsey number of the 5-diamond

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.20545, Sec. 1, after Corollary 3 — *The $k$-color poset Ramsey number of the diamond is $2k$*

For an integer $j \ge 2$, let $D_j$ be the $(j+2)$-element poset consisting of a unique minimum element $\hat{0}$, a unique maximum element $\hat{1}$, and an antichain of $j$ elements strictly between $\hat{0}$ and $\hat{1}$. For an integer $k \ge 1$, let $R_k(D_j)$ be the poset Ramsey number of $D_j$, defined as the minimum dimension $d$ such that every $k$-coloring of the Boolean lattice $B_d$ contains a monochromatic induced copy of $D_j$. What is the exact value of $R_k(D_5)$ for all $k \ge 2$, and in particular does $R_k(D_5) = 4k$ or $R_k(D_5) = 5k$?

> The smallest diamond for which the $k$ -color Ramsey number remains open is $D_{5}$ .

*Why:* Theorem 2 proves $R_k(D_j) \le jk$ for all $j \ge 2$, and matching lower bounds $R_k(D_j) \ge jk$ hold for $j \in \{2, 3, 4\}$ via level-set colorings because $B_{j-1}$ contains no copy of $D_j$. However, for $j = 5$, $B_4$ contains $D_5$ because $\binom{4}{2} = 6 \ge 5$, so level-set colorings only show $R_k(D_5) \ge 4k$, leaving a gap between $4k$ and $5k$.

*In Lean:* Define the diamond poset $D_5$ as a 7-element poset with a unique minimum, a unique maximum, and 5 pairwise incomparable middle elements. Define $B_d$ as the Boolean lattice on $d$ elements (`Finset (Fin d)` under inclusion). An induced copy of $D_5$ is an order embedding `D_5 ↪o Finset (Fin d)`. The problem asks for the exact formula for $R_k(D_5)$ as a function of $k$; for any fixed $k$, verifying whether $R_k(D_5) = 4k$ or whether a lower-dimensional coloring exists is a finite combinatorial problem.

*Nodes:* `op_270_five_diamond_poset_ramsey_number` (statement), `diamond_poset_ramsey_number_le` (partial), `five_diamond_poset_ramsey_number_ge` (partial), `five_diamond_poset_ramsey_number_le` (partial)

### OP-275 · Principal isotope avoidance between arbitrary Latin squares

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.20008, Conjecture 4 — *Avoiding a partial Latin square with an isotope of a given Latin square*

Let $n > 1$ be an integer. Let $L$ and $L'$ be Latin squares of order $n$, viewed as functions from $\{1, \dots, n\}^2 \to \{1, \dots, n\}$ whose rows and columns are permutations of $\{1, \dots, n\}$. Does there always exist a principal isotope $L''$ of $L'$ that avoids $L$? That is, do there exist permutations $\pi, \rho \in \mathcal{S}_n$ such that for all $i, j \in \{1, \dots, n\}$, $L'(\pi(i), \rho(j)) \neq L(i, j)$?

> If $L$ and $L^{\prime}$ are any Latin squares of the same order $n>1$ , then there is a principal isotope of $L^{\prime}$ that avoids $L$ .

*In Lean:* In Mathlib, define a Latin square of order n as a map `L : Fin n → Fin n → Fin n` such that each row `L i` and each column `(fun i => L i j)` is a bijection (`Function.Bijective`). A principal isotope is given by row and column permutations `π, ρ : Equiv.Perm (Fin n)`, defined by `L' (π i) (ρ j)`. Avoidance is `∀ i j, L' (π i) (ρ j) ≠ L i j`. Small cases n ≤ 7 have been verified by computer search; the first open case n = 8 is finite and in principle decidable by exhaustive search over principal isotopism class representatives.

*Nodes:* `latin_square_exists_principal_isotope_avoiding` (statement), `latin_square_exists_principal_isotope_avoiding_self` (partial)

### OP-396 · Existence of fractional symmetric chain decompositions for Young lattices and Boolean quotients

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.24148, Section 2.7.4, first open problem — *Strong $\mathfrak{sl}_2$ Actions and Symmetric Chain Decompositions*

For all positive integers $m, n \ge 1$, does the Young lattice $L(m, n)$ (the poset of integer partitions whose Young diagrams fit inside an $m \times n$ bounding box, ordered by inclusion) admit a fractional symmetric chain decomposition? More generally, for any integer $n \ge 1$ and any subgroup $G \subseteq S_n$ acting on the Boolean lattice $\{0, 1\}^n$ by coordinate permutation, does the quotient poset $\{0, 1\}^n / G$ (with orbits ordered by existence of an order relation between representatives) always admit a fractional symmetric chain decomposition?

> Open Problem: Do the Young lattices $L(m,n)$ , and more generally quotients $B_{n}/G$ of the Boolean lattice for $G\subseteq S_{n}$ , always admit fractional SCDs?

*In Lean:* The Young lattice $L(m, n)$ can be formalized in Lean 4 as the poset of partitions bounded within an $m \times n$ rectangle ordered by Young diagram inclusion. A fractional symmetric chain decomposition is formalized as a non-negative function $\tau$ from the set of saturated symmetric chains to $\mathbb{Q}_{\ge 0}$ such that for every element $x$, the sum of $\tau(C)$ over chains $C$ containing $x$ equals 1, or equivalently as a feasible multicommodity flow. For any fixed pair $(m, n)$ or small $n$, existence of a fractional SCD is decidable by linear programming feasibility over $\mathbb{Q}$.

*Nodes:* `open_problem_young_lattice_fractional_scd` (statement), `young_lattice_one_fractional_scd` (partial)

### OP-446 · Partitionability of two-dimensional Cohen-Macaulay simplicial complexes

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.27083, Question 6.2 — *Partitionability is NP-complete*

Let $\Delta$ be a finite, pure 2-dimensional simplicial complex. If $\Delta$ is Cohen-Macaulay (over a field $k$, or over $\mathbb{Z}$), is $\Delta$ necessarily partitionable into boolean intervals $[\phi(\sigma), \sigma]$ indexed by its facets $\sigma$?

> Is every $2$ -dimensional Cohen-Macaulay complex also partitionable?  Of course, a “yes” answer to Question 6.2 would mean that Question 6.1 is only interesting in dimensions $3$ and higher.

*Why:* A non-partitionable Cohen-Macaulay complex was constructed in dimension 3 with 42 tetrahedra (Duval et al. 2016), but no 2-dimensional counterexample is known, and many 2-dimensional CM complexes (such as triangulations of the dunce hat or real projective plane) are known to be partitionable.

*In Lean:* Can be stated purely combinatorially without complexity machinery: a finite pure 2-dimensional simplicial complex $\Delta$ is Cohen-Macaulay over a field $k$ if and only if $\Delta$ is connected, the link of every vertex is connected, and $\tilde{H}_1(\Delta; k) = 0$. Partitionability asserts the existence of a choice function $\phi \colon \mathrm{facets}(\Delta) \to \Delta$ with $\phi(\sigma) \subseteq \sigma$ such that the intervals $[\phi(\sigma), \sigma] = \{ \tau \in \Delta \mid \phi(\sigma) \subseteq \tau \subseteq \sigma \}$ partition the set of all faces of $\Delta$. For a fixed complex, this is an exact cover instance decidable by computation (`decide`).

*Nodes:* `single_facet_is_partitionable` (partial), `tetrahedron_boundary_is_partitionable` (partial), `cohen_macaulay_two_complex_partitionable` (statement)

### OP-449 · Improvement of the Leading Constant in Higher-Dimensional Distinct Subset Sum Bounds

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.26970, Sec. 5, second paragraph — *Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions*

Fix an integer $k \ge 2$, and let $C_k = \sqrt{\frac{2k}{\pi}} \frac{(k+1)^{(k-1)/(2k)}}{\sqrt{\lfloor(k+1)^2/4\rfloor}}$. Does there exist a constant $C > C_k$ such that every admissible sequence $\Sigma = (a_1, \ldots, a_n)$ in $\mathbb{Z}_{\ge 0}^k$ with distinct subset sums satisfies $\max_{1 \le i \le n, 1 \le j \le k} (a_i)_j \ge (C - o(1)) \frac{2^{n/k}}{\sqrt{n}}$ as $n \to \infty$?

> The present argument does not determine whether admissibility constrains $T$ or the subset-sum locations sufficiently to improve the uniform leading constant.

*Why:* Theorem 3.3 shows that C_k is optimal for the quadratic-form family C(A), but whether additional structural constraints on the empirical covariance matrix T of admissible sequences allow an improved uniform leading constant C > C_k remains unsettled.

*In Lean:* State C_k explicitly in terms of Real.sqrt, Real.pi, and Nat.floor. State the theorem that for any C > C_k, there exists an epsilon > 0 such that for all large n, every admissible sequence in (Fin n → Fin k → ℕ) has maximum entry at least (C - epsilon) * 2^(n/k) / Real.sqrt n. Whether this holds or C_k is the optimal uniform constant over all admissible sequences is an open problem.

*Nodes:* `distinct_subset_sums_powers_of_two_upper_bound` (partial), `distinct_subset_sums_improved_leading_constant` (statement), `distinct_subset_sums_constant_one` (partial), `distinct_subset_sums_gaussian_lower_bound` (partial)

### OP-462 · Minimum cardinality of a counterexample to Gale's conjecture in dimension 3

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.28828, Sec. 5, Question 2 — *A counterexample to Gale's conjecture in $\mathbb{R}^3$*

For any finite subset V ⊂ ℝ³ with |V| ≥ 2, let β₄(V) = min { max_{1 ≤ i ≤ 4} diam(V_i) / diam(V) : V₁ ∪ V₂ ∪ V₃ ∪ V₄ = V }. Gale's conjecture in ℝ³ asserted that β₄(V) ≤ sqrt((3+sqrt(3))/6) ≈ 0.888073 for all bounded subsets. What is the minimum positive integer m such that there exists a subset V ⊂ ℝ³ of cardinality m with β₄(V) > sqrt((3+sqrt(3))/6)? In particular, what is the exact minimum in the known range 5 ≤ m ≤ 101?

> What is the smallest $m=m(n)$ for which there exists an $m$ -point set that is a counterexample to Gale’s conjecture in $\mathbb{R}^{n}$ ?

*Why:* The paper establishes that m(3) ≤ 101 by constructing an explicit 101-point set, while m(3) ≥ 5 is trivial. The minimal number of points needed to refute Gale's conjecture in dimension 3 is unknown.

*In Lean:* Stated over `Finset (EuclideanSpace ℝ (Fin 3))` of cardinality m. The property β₄(V) > σ₃ is witnessed by a threshold graph G on V with edges between pairs at distance > σ₃ diam(V) having chromatic number χ(G) ≥ 5. For any concrete finite configuration with rational coordinates, checking non-4-colorability is decidable by exhaustive search or an encoded SAT problem.

*Nodes:* `op_462_not_is_gale_counterexample_three_of_card_le_four` (partial), `op_462_gale_counterexample_card_three_ge_five` (partial), `op_462_gale_counterexample_card_three_le_101` (partial), `op_462_min_gale_counterexample_card_three_in_range` (partial), `op_462_min_gale_counterexample_card_three_lt_101` (partial), `op_462_is_least_iff` (partial), `op_462_five_le_min_gale_counterexample_card_three` (partial), `op_462_min_card_le_of_integer_witness` (partial), `op_462_min_counterexample_card_three_in_range` (partial)

*Note:* The strict-101 bound is now proved in Lean: op_462_min_gale_counterexample_card_three_lt_101 and its six supporting records passed the normal REPL, trusted-axiom and independent module gates. The proof uses the primary repository 65-indexed exact coordinate data, kernel-generated LRAT proof terms and finite integer distance checks; it does not assume the unproved 101-point KB statement. All axioms are Classical.choice, Quot.sound, propext. The exact-minimum question remains open, so this bound is linked as partial. Source: primary repository commit bd6dc9594c589791f599a0bf4685841bcb5b4486, best_known/3d_65p_088808, accompanying arXiv:2610.28828. Experiments 4045 and 4047 and lean/AFTD/Scratch/in110/route.txt keep the provenance. Known example formalization, excluded from research announcements; no new construction or exact minimum is claimed.

### OP-474 · Monotonicity of Latin tableaux count under cell addition to a non-bottom row

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.29291, Conjecture 6.1 — *Counting and constructing Latin tableaux*

Let $\lambda$ and $\mu$ be wide integer partitions of the same length $\ell(\lambda) = \ell(\mu)$. Suppose there exists an index $i \in \{1, \ldots, \ell(\lambda) - 1\}$ such that $\lambda_i = \mu_i + 1$ and $\lambda_j = \mu_j$ for all $j \neq i$ (that is, $\lambda$ is obtained from $\mu$ by adding a single box to a row other than the bottom row). Let $LT(\lambda)$ denote the number of Latin tableaux of shape $\lambda$ and type $\lambda'$. Is it always true that $LT(\lambda) \ge LT(\mu)$?

> If $\lambda$ and $\mu$ are wide partitions where $\lambda_{i}=\mu_{i}+1$ for some $i\in[\ell(\lambda)-1]$ and $\lambda_{j}=\mu_{j}$ when $j\not=i$ , then $LT(\lambda)\geq LT(\mu)$ .

*In Lean:* Given `μ : YoungDiagram`, define `LatinTableaux μ` as the finset of valid fillings, and `LT μ = (LatinTableaux μ).card`. Define `IsWide μ` via dominance of subdiagrams over their transposes. Conjecture 6.1 states: for wide partitions `λ` and `μ` with lengths `ℓ(λ) = ℓ(μ)`, if there exists `i < ℓ(λ) - 1` with `λ.rowLen i = μ.rowLen i + 1` and `λ.rowLen j = μ.rowLen j` for all `j ≠ i`, then `LT μ ≤ LT λ`. Computation of `LT` for small shapes is decidable.

*Nodes:* `latin_tableaux_count_mono_cell_addition_non_bottom` (statement), `latin_tableaux_count_mono_cell_addition_top_row` (partial), `latin_tableaux_count_mono_three_two_one` (partial)

### OP-512 · Exact enumeration of Latin tableaux with a double-three staircase tail

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.29291, Conjecture 6.3

For every integer k ≥ 5, let λ=(k,k-1,…,4,3,3). Is the number LT(λ) of Latin tableaux of shape λ and type λ′ equal to 9·4^(k−3)?

*In Lean:* For k ≥ 5, latin_tableaux_count (latin_double_three_tail_shape k) = 9 * 4^(k-3). The existing YoungDiagram and Latin tableau definitions are used; the family has row lengths max(3,k-i) for i<k-1.

*Nodes:* `latin_double_three_tail_count_formula` (statement), `latin_double_three_tail_four_extensions` (partial), `latin_double_three_tail_shape` (definition)

### OP-529 · Circulant classification of sharp cyclic graph labelings at power-of-two orders

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.31807, Question 12.1 — *Additive energy and Fourier complexity of graphs*

Let $N = 2^r$ for an integer $r \ge 1$, and let $G$ be a finite simple graph on $N$ vertices with at least one edge. A cyclic labeling $\pi : \mathbb{Z}_N \to V(G)$ is sharp if it achieves equality in the graph-energy lower bound for the Fourier ratio, $\operatorname{FR}(G, \pi) = \mathcal{E}(G)/\sqrt{2s}$ (where $s$ is the number of edges and $\mathcal{E}(G)$ is the graph energy), which is equivalent to the Fourier transform $\widehat{M}_\pi$ having at most one nonzero entry in each row and each column. For every power of two $N = 2^r$, must every simple graph admitting a sharp cyclic labeling be a circulant graph (that is, Cayley on $\mathbb{Z}_N$)? If not, what is the minimum power of two $N = 2^r$ admitting a non-circulant sharp graph?

> Can the Boolean constraints in the normal form of Section 4 be replaced by a structural description of all sharp graphs? In particular, what is the classification at powers of two and at orders with several distinct prime divisors?

*Why:* The paper proves that at odd prime-power orders every sharp graph is circulant, but leaves powers of two completely unclassified.

*In Lean:* Can be formalized using Mathlib's `SimpleGraph` on `ZMod N`, matrix Fourier transform on `ZMod N × ZMod N`, and graph energy `∑ i, |eigenvalues M i|`. For small powers of two such as N = 4 or N = 8, the search space of simple graphs and permutations is small and fully decidable by exhaustive computation (`decide`).

*Nodes:* `not_all_sharp_cyclic_graphs_circulant_at_powers_of_two` (negation), `exists_non_circulant_sharp_cyclic_graph_order_eight` (partial), `sharp_cyclic_graph_circulant_order_four` (partial), `circulant_graph_admits_sharp_cyclic_labeling` (partial), `sharp_cyclic_graph_is_regular` (partial)

### OP-392 · Adjacency of consecutive binary necklaces under binary reflected Gray order for primes

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.24758, Conjecture 1 — *Optimal single-track Gray codes from Gray-ordered necklaces*

Let $n > 47$ be an odd prime. Let $D_n$ be the list of all $(2^n-2)/n$ non-constant binary necklaces of length $n$ (equivalence classes of words in $\{0, 1\}^n$ under cyclic shift), ordered by the rank of their first occurrence in the binary reflected Gray code (BRGC) $g(t) = t \oplus \lfloor t/2 \rfloor$ for $t \in \{0, \dots, 2^n-1\}$, where the first occurrence of a necklace is its representative with smallest rank. Are any two consecutive necklaces in $D_n$ adjacent in the necklace graph $Q_n$ (that is, do there exist representatives differing in exactly one bit)?

> For prime $n$ , consecutive necklaces of $D_{n}$ are adjacent in $Q_{n}$ .

*In Lean:* Can be formalized in Lean 4 using `Fin n → Bool` or `Bitvec n` for binary words. Cyclic rotation is an action of `ZMod n`. A necklace is an orbit of this action. The binary reflected Gray code rank function `rk : Fin n → Bool → ℕ` is defined via prefix parities. Necklaces are ordered by `min {rk w | w ∈ N}`. Adjacency in $Q_n$ is the existence of $w_1 \in N_1, w_2 \in N_2$ at Hamming distance 1. For any fixed prime $n$, this condition is finite and decidable by `decide` (as has been checked computationally up to $n=47$).

*Nodes:* `brgc_word` (definition), `bitword_rotate` (definition), `bitword_is_rotation` (definition), `brgc_necklace_first_rank` (definition), `bitword_necklace_adjacent` (definition), `brgc_necklace_order_consecutive_adjacent_of_prime` (statement), `brgc_necklace_order_consecutive_adjacent_five` (partial), `brgc_necklace_order_consecutive_adjacent_seven` (partial)

### OP-501 · Characterization of Triples of Prefix Reversals Generating the Symmetric Group

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.30892, Abstract — *On the generation of the symmetric group by index relations of three prefix reversals*

Let $n \ge 3$ be an integer. For each integer $i$ with $2 \le i \le n$, let $r_i \in S_n$ denote the prefix reversal permutation defined by $r_i(j) = i + 1 - j$ for $1 \le j \le i$ and $r_i(j) = j$ for $i < j \le n$. Determine a complete characterization (necessary and sufficient conditions on the integer parameters $k, m, n$) of which triples of prefix reversals $(r_k, r_m, r_n)$ with $2 \le k < m < n$ generate the full symmetric group $S_n$.

> There is the folllowing open problem: characterize all the sets of three prefix reversals that generate $S_{n}$ .

*In Lean:* In Lean 4, the symmetric group on n elements is formalized as `Equiv.Perm (Fin n)`. A prefix reversal of length i is a permutation reversing 0 through i - 1 and fixing the rest. Generation is expressed as `Subgroup.closure {r k, r m, r n} = ⊤`. For any fixed triple (k, m, n), whether they generate S_n is a finite, decidable property verifiable by computable subgroup orbit exploration.

*Nodes:* `prefix_reversal_group_contains_alternating_of_primitive` (partial)

### OP-179 · Additive Basis Bound for C_p + C_np Sufficient for the Zero-Sum Conjecture

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.13103, Sec. 5, after Conjecture; the paper does not ask it — *Additive bases and the zero-sum invariant $\mathsf{N}(G)$ for groups $C_p\oplus C_{np}$*

Let $p \geq 3$ be a prime and $n \geq 2$ an integer such that the smallest prime divisor of $np$ is $p$ and $p \nmid n$. Let $G = (\mathbb{Z}/p\mathbb{Z}) \oplus (\mathbb{Z}/np\mathbb{Z})$. A sequence (multiset) $S$ over $G$ is called regular if for every proper subgroup $H < G$, the number of terms of $S$ belonging to $H$ is at most $|H| - 1$. The sequence $S$ is an additive basis if every element of $G$ is a sum of a nonempty subsequence of $S$. Let $c_0(G)$ be the minimal integer $l$ such that every regular sequence $S$ over $G$ of length $|S| \geq l$ is an additive basis of $G$. Is $c_0(G) \leq \lceil(4np - 2)/3\rceil$?

*Why:* Theorem 1.4 proves N(C_p ⊕ C_np) = 2np - 1 when p divides n. In Section 5, the author notes that for p not dividing n, the non-regular case in the proof already holds for all sequences with |S| ≥ 2np - 1; by Proposition 4.2, establishing c_0(C_p ⊕ C_np) ≤ ⌈(4np - 2)/3⌉ would immediately complete the proof of the conjecture N(G) = 2np - 1. The best upper bounds proven in the paper (Theorem 1.2 / Lemma 4.1) are ⌈(25np - 20)/6⌉ for p ≥ 5 and ⌈(16np - 12)/5⌉ for p = 3, leaving the tighter bound ⌈(4np - 2)/3⌉ open.

*In Lean:* In Lean 4, let G be `ZMod p × ZMod (n * p)`. A subgroup is `H : Subgroup G`. A sequence `S : Multiset G` is regular if `∀ H : Subgroup G, H < ⊤ → (S.filter (· ∈ H)).card ≤ Nat.card H - 1`. The sub-sumset is the set of `T.sum` for `T ≤ S, T ≠ 0`. S is an additive basis if this sub-sumset equals all of G (`Finset.univ`). The threshold c_0(G) is the least `l` such that every regular S with `S.card ≥ l` is an additive basis. For concrete small values of p and n, this property is finite and decidable by exhaustive computation.

*Nodes:* `additive_basis_bound_cp_cnp_conjecture` (statement), `additive_basis_bound_cp_cnp_of_dvd` (partial), `additive_basis_bound_cp_cnp_of_ge_five` (partial), `additive_basis_bound_c3_cn3_of_not_dvd` (partial)

### OP-314 · Cancellation of higher right-associated exponentiation towers for finite posets

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.20802, Sec. 5, table row on iterated exponentiation; the paper does not ask it — *Two Short Proofs of the $A^A$ Theorem*

For a finite nonempty partially ordered set X, define the sequence of posets inductively by T_1(X) = X and T_{k+1}(X) = X^{T_k(X)} for all integers k ≥ 1, where X^Y denotes the set of order-preserving maps from Y to X ordered pointwise. For each fixed integer k ≥ 3, if A and B are finite nonempty partially ordered sets such that T_k(A) ≅ T_k(B) as partially ordered sets, does it follow that A ≅ B?

*Why:* For k = 1 the claim is trivial, and for k = 2 it is Theorem 1.1 (A^A ≅ B^B implies A ≅ B). For k ≥ 3, the base and exponent differ, so Theorem 1.1 cannot be applied directly. While coordinate methods can handle certain structured families of iterated exponentiations, the general cancellation property for the right-associated towers T_k(X) = X^{T_{k-1}(X)} at height k ≥ 3 remains open.

*In Lean:* Define the tower inductively by `T : ℕ → Type → Type` where `T 1 α = α` and `T (k+1) α = OrderHom (T k α) α` with the pointwise order. For finite posets represented as `[Fintype α] [PartialOrder α] [Nonempty α]`, the question asks whether `Nonempty (T k α ≃o T k β) → Nonempty (α ≃o β)` for each k ≥ 3. For small fixed posets (|A|, |B| ≤ 4), the claim is decidable by exhaustive computation over order-preserving maps.

*Nodes:* `op314_poset_tower_order_iso_converse` (partial), `op314_poset_tower_two_cancellation` (partial), `op314_cancellation_poset_tower_three` (partial), `op314_cancellation_poset_tower` (statement)

### OP-363 · Lower bound on triangle-free blocking number by vertex cover number

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.23130, Sec. 3.4, Conjecture 3.4 — *Online geometric matching and segments block points*

Let L be a finite family of ℓ straight-line segments in ℝ² in general position whose crossing graph G(L) (with edges between segments whose relative interiors intersect) is triangle-free. Let τ(G(L)) denote the minimum vertex cover size of G(L), and let τ(ℓ) = max { τ(G(L)) : |L| = ℓ, G(L) is triangle-free }. Let β_△(L) be the maximum cardinality of a point set P ⊂ ℝ² blocked by L under the triangle-free crossing property (meaning for every pair of distinct points u, v ∈ P, adding segment uv creates a triangle in the crossing graph), and let β_△(ℓ) = max_{|L|=ℓ} β_△(L). Is it true that for every positive integer ℓ, β_△(ℓ) ≥ τ(ℓ)? Furthermore, does β_△(L) ≥ τ(G(L)) hold for every triangle-free family of segments L?

> A stronger conjecture might be true: for every triangle-free-crossing family $\mathcal{L}$ of line segments, $\beta_{\triangle}(\mathcal{L})\geq\tau(\mathcal{L})$ . Our lower bound in Proposition 3.1 implies Conjecture 3.4 holds asymptotically.

*In Lean:* Represent a segment family L as a Finset of segment endpoints. The crossing graph G(L) is a SimpleGraph with vertices L and edges between intersecting open segments. The minimum vertex cover number τ(G(L)) is formalized via Mathlib's graph theory notions. The statement β_△(ℓ) ≥ τ(ℓ) (where τ(ℓ) is the maximum vertex cover number over triangle-free crossing graphs of ℓ segments) and the stronger variant β_△(L) ≥ τ(G(L)) for all triangle-free L can be directly stated in Lean. Small instances can be certified by finite geometric configurations.

*Nodes:* `triangle_free_blocking_ge_vertex_cover` (statement)

### OP-397 · Bounded denominators of rational fractional symmetric chain decompositions

- **topic** combinatorics · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.24148, Section 2.7.4, third open problem — *Strong $\mathfrak{sl}_2$ Actions and Symmetric Chain Decompositions*

Let $P$ be a finite ranked poset that admits a fractional symmetric chain decomposition. Is there an upper bound on the minimum positive integer $D$ such that $P$ admits a fractional symmetric chain decomposition with all chain weights in $\frac{1}{D}\mathbb{Z}_{\ge 0}$, depending only on the number of ranks of $P$ (or the cardinality of $P$)? In particular, for posets with at most $r$ ranks, does there always exist a rational fractional SCD with denominator bounded by a function of $r$?

> Open Problem: For a poset which does admit a fractional SCD, can we bound the minimum denominator needed for a rational solution in terms of the size or number of ranks in the poset?

*In Lean:* In Lean 4, this can be stated using `Fintype α`, a rank function `rank : α → ℤ`, and defining the fractional SCD flow polytope in $\mathbb{Q}^{E \times C}$. Denominator bounding concerns the vertices of this polytope: any basic feasible solution (extreme point) has rational coordinates whose denominators divide subdeterminants of the constraint matrix. One can ask whether every extreme point of the flow polytope has denominator bounded by a function of the number of ranks.

*Nodes:* `fractional_scd_of_with_denominator` (partial), `fractional_scd_with_denominator_one_of_scd` (partial), `fractional_scd_with_denominator_mul` (partial), `open_problem_fractional_scd_bounded_denominator_by_ranks` (statement), `open_problem_fractional_scd_bounded_denominator_by_card` (partial)

### OP-103 · Universal Additive Gap Between List Chromatic Number and Chromatic Number of Two Matroids

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.07318, Question 3.1 — *A note on the list chromatic number of two matroids*

Let $M_1$ and $M_2$ be two loopless matroids on a common finite ground set $E$. A common $k$-coloring is a partition of $E$ into $k$ sets, each independent in both $M_1$ and $M_2$; the common chromatic number $\chi(M_1, M_2)$ is the minimum number of colors in such a coloring. Given an assignment of color lists $L(e)$ of size $k$ for each $e \in E$, a list coloring is a choice of color $c(e) \in L(e)$ for each $e \in E$ such that each monochromatic set is independent in both matroids; the common list chromatic number $\chi_{\ell}(M_1, M_2)$ is the minimum $k$ such that a list coloring exists for every list assignment of size $k$. Is there an absolute constant $C \ge 0$ such that $\chi_{\ell}(M_1, M_2) \le \chi(M_1, M_2) + C$ for every pair of finite loopless matroids $M_1, M_2$ on a common ground set? In particular, does $\chi_{\ell}(M_1, M_2) \le \chi(M_1, M_2) + 1$ always hold?

> Is there a constant $C$ such that $\chi_{\ell}(M_{1},M_{2})\leq\chi(M_{1},M_{2})+C$ for every pair of matroids $M_{1},M_{2}$ ? In particular, does $\chi_{\ell}(M_{1},M_{2})\leq\chi(M_{1},M_{2})+1$ always hold?

*Why:* A multiplicative bound $\chi_{\ell}(M_1, M_2) \le 2\chi(M_1, M_2)$ was previously established for every pair of matroids (Combinatorica 2025). The paper constructs a graphic matroid and a partition matroid with common chromatic number 2 and common list chromatic number 3, demonstrating that an additive gap of 1 is possible. It remains open whether the additive gap $\chi_{\ell} - \chi$ can grow arbitrarily large or is bounded by an absolute constant.

*In Lean:* Can be stated in Lean using Mathlib's `Matroid` structure (in `Mathlib.Data.Matroid.Basic`) and the definitions `matroid_common_chromatic_number` and `matroid_common_list_chromatic_number` as: `∃ C : ℕ, ∀ (α : Type) [Finite α] (M₁ M₂ : Matroid α), M₁.Loopless → M₂.Loopless → M₁.E = M₂.E → matroid_common_list_chromatic_number M₁ M₂ ≤ matroid_common_chromatic_number M₁ M₂ + C`. The $C = 1$ specialization asserts `∀ (α : Type) [Finite α] (M₁ M₂ : Matroid α), M₁.Loopless → M₂.Loopless → M₁.E = M₂.E → matroid_common_list_chromatic_number M₁ M₂ ≤ matroid_common_chromatic_number M₁ M₂ + 1`. For fixed finite matroids of small size, list colorability is decidable by exhaustive search over lists and color assignments.

*Nodes:* `matroid_common_list_chromatic_le_add_const` (statement)

### OP-142 · Quadratic lower bound for sets with no unique sums in finite fields

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.09349, Question 5.1 — *A near-quadratic lower bound for sets with no unique sums*

For an odd prime $p$, let $m(p)$ denote the minimum size of a subset $A \subseteq \mathbb{F}_p$ with $|A| \ge 2$ such that every sum in $A + A$ has at least two distinct representations as an unordered pair $\{a, b\}$ with $a, b \in A$, allowing $a = b$. Does there exist an absolute constant $c > 0$ such that $m(p) \ge c (\log p)^2$ for all sufficiently large primes $p$?

> An affirmative answer, together with Theorem 1.2 , would give $m(p)=\Theta((\log p)^{2})$ . Corollary 1.3  determines the logarithmic exponent but leaves this question open.

*In Lean:* In Lean 4, representing F_p as `ZMod p`, a subset A is `Finset (ZMod p)`. The NUS condition `IsNUS A` states `A.card ≥ 2` and for every `s ∈ A + A`, the fiber over `s` of the addition map on `Sym2 A` has cardinality at least 2. Then `m(p)` is the infimum/minimum of `A.card` over all NUS subsets `A`. The open problem is stated as: `∃ c > 0, ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → (m p : ℝ) ≥ c * (Real.log p)^2`. Small prime values of `m(p)` can be computed by finite search over subsets of `ZMod p`.

*Nodes:* `finset_card_ge_one_add_clog_of_midpoint_balanced` (partial), `nus_min_card_ge_one_add_clog` (partial), `nus_min_card_ge_c_log_sq` (statement)

### OP-191 · Reconstructibility of Finite Posets of Height One

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.12690, Conclusions, Section 9 — *Reconstruction of Finite Posets of Width Three*

Is every finite ordered set of height 1 and cardinality at least 4 reconstructible from its deck of one-element deleted suborders? That is, if P and Q are finite posets of height 1 with |P| ≥ 4 having the same multiset of isomorphism types of one-element deletions, is P isomorphic to Q?

> In particular, the separate reconstruction question for ordered sets of height one and arbitrary width is not addressed here.

*Why:* This problem was originally posed by Schröder (2016) in Ordered Sets (Chapter 2, Remarks and Open Problems, item 9, p. 50). The current paper settles the width-three part of Schröder's problem, explicitly leaving the height-one case open.

*In Lean:* In Lean 4, a finite ordered set is `[PartialOrder α] [Fintype α]`. The height of `α` is the supremum of lengths of chains in `α`, which equals 1 when every chain has at most 2 elements (each element is minimal or maximal, with at least one strict inequality). A card is the induced partial order on the subtype `{y : α // y ≠ x}` for `x : α`. The deck `D(α)` is the multiset of isomorphism classes of cards (as elements of a quotient of partial order types). The question asks: for all finite posets `P, Q` of height 1 with `Fintype.card P ≥ 4`, if `deck P = deck Q`, then `Nonempty (P ≃o Q)`. Small finite cases are decidable by exhaustively enumerating bipartite comparability graphs.

*Nodes:* `poset_height_one_reconstructible` (statement), `poset_hypomorphic_card_lt_pairs_eq` (partial)

### OP-333 · Complete cycle permutations for every $n$

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.08889, follow-up to OP-121 (Sec. 1, after Theorem 1); the paper does not ask it

For an integer $n \ge 1$, arrange a permutation $\sigma(1), \ldots, \sigma(n)$ of $\{1, \ldots, n\}$ cyclically around the $n$-cycle. An arc is a nonempty contiguous segment of the cycle (the whole cycle included); its sum is the sum of its labels. Call $\sigma$ complete if every integer $k \in \{1, \ldots, n(n+1)/2\}$ is the sum of some arc. Is there a complete permutation for every $n \ge 1$?

*Why:* OP-121 asked whether some n >= 8 admits a complete permutation; it is settled in Lean (n = 8; also n = 9 and n = 10). The paper shows the increasing order fails for n = 6 and every n >= 8, while there are n(n-1)+1 arcs for only n(n+1)/2 targets. A computer search (10-09) found complete placements for every n <= 19 and for n = 21 (exhaustively for n <= 10). The Lean conjecture exists_cycle_labeling_complete was retired on 10-17 as out of reach: no general construction is known. A uniform construction, or a family of n with none, would answer it.

*In Lean:* Reuse cycle_labeling_complete (n : ℕ) (L : List ℕ) : Prop (L is a permutation of 1..n and every k in 1..n(n+1)/2 is an arc sum of L ++ L). The question is ∀ n, ∃ L, cycle_labeling_complete n L (the retired exists_cycle_labeling_complete). Single n are decidable by a witness and `decide`; a proof for all n needs an explicit construction, e.g. for an infinite family of n first.

*Nodes:* `cycle_labeling_complete` (definition), `exists_cycle_labeling_complete_ge_eight` (partial), `cycle_labeling_complete_nine` (partial), `cycle_labeling_complete_ten` (partial)

### OP-153 · Sub-exponential difference bounds for general quadratic intersective polynomials

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.07765, Sec. 1, after line 248; the paper does not ask it — *A new bound for the Furstenberg--Sárközy theorem using the van der Corput property*

Let $h \in \mathbb{Z}[X]$ be an intersective polynomial of degree 2, meaning that for every positive integer $m$, there exists $n \in \mathbb{Z}$ such that $h(n) \equiv 0 \pmod m$. Do there exist constants $c > 0$ and $C > 0$ depending only on $h$ such that for all integers $N \ge 3$, every subset $A \subseteq \{1, \dots, N\}$ satisfying $(A - A) \cap \{h(n) : n \in \mathbb{N}_{\ge 1}\} \subseteq \{0\}$ satisfies $|A| \le C N \exp(-c \sqrt{\log N \log \log N})$?

*Why:* The paper obtains the bound $N \exp(-c \sqrt{\log N \log \log N})$ for difference sets avoiding $h(n) = n^2$. For general intersective polynomials of degree at least 2, the best known bound from density-increment methods is $N \exp(-c_h (\log N)^\mu)$ for any fixed $\mu \in (0, 1/2)$. The paper's signed van der Corput construction relies on the explicit structure of quadratic Gauss sums $G_q(a v^2)$ for pure squares. Extending this signed coefficient averaging to arbitrary quadratic intersective polynomials $h(X) \in \mathbb{Z}[X]$ remains open.

*In Lean:* In Mathlib, an intersective polynomial $h$ can be defined using `Polynomial ℤ`: `h.degree = 2 ∧ ∀ m : ℕ, m > 0 → ∃ n : ℤ, (h.eval n) ≡ 0 [ZMOD m]`. The forbidden difference property for $A \subseteq \mathrm{Finset.Icc}\ 1\ N$ is `∀ a b ∈ A, a ≠ b → ¬ ∃ n : ℕ, n > 0 ∧ (a : ℤ) - b = h.eval n`. The bound is expressed with real constants $c, C > 0$ and real exponential and logarithm functions in Mathlib. Small cases for fixed polynomials are decidable by computation.

*Nodes:* `op_153_quadratic_intersective_subexp_bound` (statement), `op_153_squares_subexp_bound` (partial), `op_153_square_diff_free_three_card_le_two` (partial), `op_153_quadratic_intersective_density_increment_bound` (partial), `op_153_subexp_bound_intersective_quadratic` (statement), `op_153_card_le_of_avoiding_diff` (partial), `op_153_card_le_of_poly_diff_free` (partial), `op_153_square_diff_free_four_card_le_two` (partial), `op_153_square_diff_free_five_card_le_two` (partial)

### OP-197 · Davenport Constant of Two-Dimensional Integer Symmetric Boxes

- **topic** elementary_number_theory · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.16562, Conjecture 1 — *The Davenport constant of low-dimensional boxes*

Let $m \ge 2$ be an integer. Let $B_m = \llbracket -m, m \rrbracket^2 = \{ (x, y) \in \mathbb{Z}^2 : -m \le x \le m, -m \le y \le m \}$. A zero-sum sequence over $B_m$ is a finite multiset $S$ of elements of $B_m$ whose sum is $(0, 0)$. It is minimal if no non-empty proper submultiset has sum $(0, 0)$. The Davenport constant $\mathsf{D}(B_m)$ is the maximal length of a minimal zero-sum sequence over $B_m$. Let $q(m)$ be the smallest prime number not dividing $m$. Is it true that for every integer $m \ge 2$, $\mathsf{D}(B_m) = 4m^2 - q(m)$, and furthermore, up to the eight symmetries of the square $[-m, m]^2$ and permutation of terms, the unique minimal zero-sum sequence achieving this maximal length is the sequence $S(m)$ consisting of $q(m)(m-1)+m$ copies of $(m, m)$, $2m^2 - mq(m)$ copies of $(-m, m-1)$, and $2m^2 - m$ copies of $(m - q(m), -m)$?

> Moreover, up to symmetries and reordering of terms, $S(m)$ is the only minimal zero-sum sequence of maximal length over $\llbracket-m,m\rrbracket^{2}$ .

*In Lean:* Can be formalized using Mathlib's `Multiset (Fin 2 → ℤ)`. Define `IsZeroSum (s : Multiset (Fin 2 → ℤ)) : Prop := s.sum = 0`, and `IsMinimalZeroSum (s : Multiset (Fin 2 → ℤ)) : Prop := s ≠ 0 ∧ IsZeroSum s ∧ ∀ t < s, t ≠ 0 → ¬ IsZeroSum t`. The box is `box m := Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m`. The Davenport constant `davenportConst (X : Finset (Fin 2 → ℤ))` is the supremum of `Multiset.card s` over minimal zero-sum sequences with `∀ x ∈ s, x ∈ X`. The function `q(m)` is the smallest prime `p` with `¬ (p ∣ m)`. Finite instances for small `m` (e.g. m=2, 3) are decidable by bounded combinatorial search using `decide`.

*Nodes:* `davenport_constant_int_box_two_eq` (statement), `davenport_constant_int_box_two_ge` (partial)

### OP-282 · Optimality of Defect Bound for Seven-Rectangle Mondrian Dissections

- **topic** elementary_number_theory · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.19193, Sec. 4, Conjecture 1 — *A Bounded-Defect Construction for the Mondrian Art Problem*

Let M₇(n) denote the minimum defect among all admissible Mondrian partitions of the n × n square into exactly 7 pairwise noncongruent integer-sided rectangles. Is it true that liminf_{n → ∞} M₇(n) = 280? That is, can any sequence of 7-rectangle Mondrian partitions achieve an asymptotic defect strictly less than 280?

> We conjecture that our construction possesses the lowest defect that one can hope to achieve, among dissections of the same type.

*In Lean:* Define M₇(n) as the infimum of the defect over all admissible Mondrian partitions of the n × n square into exactly 7 pairwise noncongruent integer-sided rectangles. The conjecture asserts `Filter.liminf (fun n : ℕ => (M₇ n : ℝ)) Filter.atTop = 280`. Formalizing this requires defining 7-rectangle partitions, using Mathlib's `Filter.liminf`, and analyzing the modular obstructions on Pell-type parameterizations of 7-rectangle dissections.

*Nodes:* `mondrian_seven_rects_defect_ge` (partial), `mondrian_liminf_min_defect_seven_le` (partial), `mondrian_liminf_min_defect_seven_eq` (statement)

### OP-259 · Equality of Zero-Sum Constant to Linear Dimension Lower Bound

- **topic** elementary_number_theory · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.19965, Question 3.1 — *Proofs and disproofs of some conjectures on zero-sum problems of new types*

Let $r \ge 1$ and $n > 1$ be integers. An integer vector sequence $A = (\mathbf{a}_1, \dots, \mathbf{a}_N)$ in $\mathbb{Z}^r$ is admissible if $\mathbf{a}_i \not\equiv \mathbf{0} \pmod n$ for every $i \in \{1, \dots, N\}$. Let $w_r(n)$ denote the least positive integer $N$ such that every admissible sequence of length $N$ in $\mathbb{Z}^r$ contains a nonempty subsequence whose sum is $\mathbf{0} \pmod n$ but not $\mathbf{0} \pmod{n^2}$. Is it true that $w_r(n) = 2r(n-1) + 1$ for all integers $r \ge 1$ and $n > 1$?

> Does $w_{r}(n)=2r(n-1)+1$ hold for every $r\geq 1$ and $n>1$ ?

*Why:* The authors prove the lower bound $w_r(n) \ge 2r(n-1)+1$ for all $r \ge 1, n > 1$. Equality is known for $r=1$ (all $n$), $n=2$ (all $r$), and $r=2$ when $n = 2^k 3^\ell p$. The authors pose whether equality holds universally.

*In Lean:* In Mathlib, with vectors represented as `Fin r → ℤ`, an admissible sequence is a `Multiset (Fin r → ℤ)` where each vector is nonzero modulo `n`. A subsequence is a submultiset `T ≤ S` with `T ≠ ∅`. The property that `∑ v ∈ T, v ≡ 0 (mod n)` and `∑ v ∈ T, v ≢ 0 (mod n^2)` coordinatewise can be defined as a predicate `HasNonzeroModSqSum S n`. Then `w_r(n)` is the minimal cardinality `N` such that every admissible sequence of length `N` satisfies `HasNonzeroModSqSum S n`. For fixed small `r` and `n` (e.g. `r = 2, n = 5`), the condition is decidable over `(ZMod (n^2))^r` by exhaustive search or SAT encoding.

*Nodes:* `zero_sum_w_two` (partial), `zero_sum_w_eq_question` (statement)

### OP-44 · Weakly consecutive sequences begin or end with 1

- **topic** elementary_number_theory · **origin** stated · **tractability** 3/5 · **interest** 2/5
- **source** arXiv:2401.09497, Conjecture 5.2 (Sec. 5) — *Weakly Consecutive Sequences*

A permutation sigma of {1, ..., k} is weakly consecutive if for all positions i, j and all integers m, whenever m divides sigma(i) and m divides i - j, then m divides sigma(j). Does every weakly consecutive sequence satisfy sigma(1) = 1 or sigma(k) = 1?

> Conjecture 5.2. Any WCS either begins or ends with the term 1 (in other words, σ(1) = 1 or σ(k) = 1).

*Why:* The paper generates weakly consecutive sequences from four starting sequences by three rules and conjectures that these produce every such sequence (Conjecture 5.1), which would imply this statement; the authors report that they could not prove it directly from the definition.

*Nodes:* `weakly_consecutive_one_at_end` (statement), `weakly_consecutive_one_at_end_of_isPrimePow` (partial)

### OP-280 · Nonexistence of Perfect Mondrian Partitions

- **topic** elementary_number_theory · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.19193, Sec. 1, below (1.1) — *A Bounded-Defect Construction for the Mondrian Art Problem*

Does there exist an integer n ≥ 3 such that the n × n square admits an admissible Mondrian partition with defect 0? That is, does there exist an integer n ≥ 3 admitting a partition into two or more axis-aligned integer-sided rectangles that are pairwise noncongruent (no two share the same unordered pair of side lengths) and all have equal area?

> Again, it is still an open problem whether $M(n)=0$ for some $n$ , though it is conjectured that no such $n$ exists.

*In Lean:* In Lean 4, define an axis-aligned integer rectangle as a quadruple (x₁, y₁, x₂, y₂) of natural numbers with x₁ < x₂ ≤ n and y₁ < y₂ ≤ n. An admissible Mondrian partition of the n × n square is a finite set 𝒫 of at least 2 such rectangles with disjoint interiors whose union equals [0, n]², such that for distinct R, R' ∈ 𝒫, their unordered dimension multisets {x₂ - x₁, y₂ - y₁} and {x'₂ - x'₁, y'₂ - y'₁} are distinct. The defect is the difference between maximum and minimum rectangle area in 𝒫, and M(n) is the minimum defect over all admissible partitions. The statement M(n) = 0 asserts the existence of an admissible partition where all rectangles have equal area n² / |𝒫|. For any fixed n, this property is a bounded finite search and is decidable by computation (`decide` on a finitary model); nonexistence has been verified by SAT solvers up to n = 1000.

*Nodes:* `mondrian_no_perfect_partition` (statement), `mondrian_no_perfect_prime_power` (partial), `mondrian_large_prime_descent` (partial), `mondrian_perfect_partition_large_prime_iff` (partial), `mondrian_no_perfect_six_mul_prime_pow` (partial), `mondrian_perfect_prime_free_side_counts` (partial), `mondrian_perfect_min_width_layer_count` (partial), `mondrian_no_perfect_prime_mul_prime_pow` (partial), `mondrian_no_perfect_two_prime_powers` (partial), `mondrian_no_perfect_prime_power_area` (partial), `mondrian_no_perfect_two_prime_area` (partial), `mondrian_perfect_area_three_prime_factors` (partial), `mondrian_no_perfect_three_prime_area_one_factor` (partial)

### OP-89 · Existence of an optimal coloring that is a strong equilibrium in unweighted Max-k-Cut games

- **topic** equilibria · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.04948, Sec. 4 (Concluding remarks)

Let $G=(V,E)$ be a finite simple unweighted graph and $k\ge 3$. In the unweighted Max-$k$-Cut game each vertex picks a color in $\{1,\dots,k\}$ and its utility is the number of neighbours with a different color; a coloring is optimal if it maximizes the total utility (equivalently, the cut value), and a strong equilibrium if no nonempty coalition can jointly recolor so that every member strictly gains. Does every such game admit an optimal coloring that is a strong equilibrium? (Not every optimal coloring is one: arXiv:2610.04948, Theorem 2.)

> The counterexample leaves two distinct questions open: does every unweighted Max- k -Cut game admit a strong equilibrium, and does it always admit an optimal coloring that is a strong equilibrium?

*Why:* A positive answer implies existence of strong equilibria (OP-85); the paper's counterexample (Remark 6) does not rule out another, stable optimum on its graph. Optimal colorings are strong equilibria when the maximum degree is at most 2k-1.

*Nodes:* `maxcut_game_optimal_strong_equilibrium_exists` (statement), `maxcut_op89_optimal_strong_equilibrium_exists` (statement), `maxcut_op89_exists_of_max_degree_le` (partial), `maxcut_op89_exists_of_max_degree_five` (partial), `maxcut_op89_exists_of_card_le` (partial), `maxcut_anchor_three_coloring_strong` (partial)

### OP-86 · Maximum Degree Threshold for Coalitional Stability of Optimal Colorings

- **topic** equilibria · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.04948, Cor. 9; the paper does not ask it — *Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-k-Cut Games*

For an integer $k \ge 3$, let $\Delta^*(k)$ denote the largest integer $D$ such that for every finite simple unweighted graph $G = (V, E)$ with maximum degree $\Delta(G) \le D$, every cut-maximizing coloring $\sigma: V \to \{1, \dots, k\}$ in the unweighted Max-$k$-Cut game is a strong equilibrium. It is known that $\Delta^*(k) \ge 2k - 1$ (which gives $\Delta^*(3) \ge 5$). What is the exact value of $\Delta^*(k)$ for each $k \ge 3$, and in particular, what is the exact value of $\Delta^*(3)$?

*Why:* Corollary 9 shows that every optimal coloring is a strong equilibrium whenever the maximum degree satisfies $\Delta(G) \le 2k - 1$ (recovering a known bound), while Theorem 2 provides a counterexample where $\Delta(G) > 2k - 1$. The paper leaves open the sharp maximum degree threshold separating graphs where all optimal colorings are coalitionally stable from those admitting unstable optima.

*In Lean:* In Lean 4 using Mathlib's `SimpleGraph`, the maximum degree is `G.maxDegree`. The threshold property for a given bound $D$ is `∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k), G.maxDegree ≤ D → ∀ σ : V → Fin k, IsMaxCut G σ → IsStrongEquilibrium G σ`. The exact threshold $\Delta^*(k)$ can be investigated computationally for small values of $k$ and small degrees by exhaustively checking small graphs.

*Nodes:* `maxcut_optimal_strong_of_degree_le` (partial), `maxcut_optimal_not_strong_degree_66` (partial)

### OP-85 · Existence of a Strong Equilibrium in Unweighted Max-k-Cut Games

- **topic** equilibria · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.04948, Sec. 4, para. 3 — *Social Optimality Does Not Imply Coalitional Stability in Unweighted Max-k-Cut Games*

Let $G = (V, E)$ be a finite simple unweighted graph and let $k \ge 3$ be an integer. In the unweighted Max-$k$-Cut game on $(G, k)$, each player $v \in V$ chooses a strategy $\sigma(v) \in \{1, \dots, k\}$, and player $v$'s utility is $u_v(\sigma) = |\{w \in N(v) : \sigma(w) \neq \sigma(v)\}|$, where $N(v)$ denotes the open neighborhood of $v$ in $G$. A strong deviation from a strategy profile $\sigma: V \to \{1, \dots, k\}$ is a non-empty coalition $S \subseteq V$ and a profile $\tau: V \to \{1, \dots, k\}$ such that $\tau(v) = \sigma(v)$ for all $v \in V \setminus S$ and $u_v(\tau) > u_v(\sigma)$ for all $v \in S$. A profile $\sigma$ is a strong equilibrium if it admits no strong deviation. Does every finite simple unweighted graph admit a strong equilibrium in the Max-$k$-Cut game for every $k \ge 3$?

> The counterexample leaves two distinct questions open: does every unweighted Max- $k$ -Cut game admit a strong equilibrium, and does it always admit an optimal coloring that is a strong equilibrium?

*Why:* While the paper exhibits an unweighted graph where an optimal coloring admits a profitable coalitional deviation, the coalition deviates to another optimal coloring that may itself be stable, leaving the universal existence of strong equilibria unresolved.

*In Lean:* In Lean 4 with Mathlib, represent the graph as `G : SimpleGraph V` on `[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`. A coloring is `σ : V → Fin k`. The utility of `v` under `σ` is `Fintype.card {w : G.neighborSet v // σ w ≠ σ v}`. A coalition deviation is a subset `S : Finset V` with `S.Nonempty` and a coloring `τ` agreeing with `σ` outside `S` such that `∀ v ∈ S, utility v τ > utility v σ`. The coloring `σ` is a strong equilibrium if no such `(S, τ)` exists. The question asks whether `∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k), ∃ σ : V → Fin k, IsStrongEquilibrium G σ`. For any fixed finite graph and fixed k, this is a finite check decidable by `decide`.

*Nodes:* `maxcut_strong_equilibrium_exists_of_card_le` (partial), `maxcut_game_strong_equilibrium_exists` (statement)

### OP-64 · Linear-in-s approximation for pure equilibria of anonymous games

- **topic** equilibria · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:0710.5582, Sec. 4 (Open Problems); also Sec. 1 ("We conjecture that the dependence on s can be improved to s lambda") — *Computing Equilibria in Anonymous Games*

In an anonymous game with n players and s strategies, each player's payoff depends on her own strategy and on how many others play each strategy; payoffs are in [0, 1] and lambda-Lipschitz in that count vector. The source shows that a pure f(s) lambda-approximate Nash equilibrium always exists, with f quadratic in s, and that epsilon < lambda is impossible in general. Can the bound be improved to linear in s, and is s lambda a lower bound (some game has no pure epsilon-equilibrium for epsilon < s lambda)?

> Can the quadratic, in s, approximation bound of our pure Nash equilibrium algorithm be improved to linear? We believe so, and we conjecture that sλ is a lower bound.

*Why:* Every lambda-Lipschitz anonymous game has a pure f(s) lambda-approximate equilibrium with f(s) quadratic in s (proof via Brouwer on an interpolated best-response map); matching pennies shows epsilon cannot go below lambda.

*Nodes:* `ag_two_exact` (partial), `ag_three_lower` (partial), `ag_four_lower` (partial)

### OP-87 · Tight asymptotic threshold for MMS allocations with monotone goods

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.06125, Sec. 3 — *On MMS allocations with few items*

Let M be a set of m indivisible items and N = {1, ..., n} a set of n ≥ 2 agents. Each agent i ∈ N has a monotone valuation function v_i : 2^M → ℝ with v_i(∅) = 0 and v_i(S) ≤ v_i(T) whenever S ⊆ T ⊆ M. The maximin share of agent i is MMS(M, v_i, n) = max_{P} min_{j ∈ [n]} v_i(P_j), where the maximum is over all partitions P = (P_1, ..., P_n) of M into n bundles. An allocation A = (A_1, ..., A_n) of M is an MMS allocation if v_i(A_i) ≥ MMS(M, v_i, n) for all i ∈ N. Define μ(n) to be the largest integer m such that every instance with n agents, at most m goods, and monotone valuations has an MMS allocation. Is μ(n) = n + log_2 n + o(log_2 n) as n → ∞?

> It is an interesting open question whether for monotone valuations over goods, $\mu(n)=n+\log n+o(\log n)$ . This relates to tightening the bounds on $\alpha(q)$ from Definition 11 .

*Why:* The paper establishes that μ(n) = n + Θ(log n), showing the upper bound μ(n) ≤ n + log_2 n + O(log log n) in Theorem 6 and the lower bound μ(n) ≥ n + c log_2 n for c ≈ 0.93 in Lemma 9 and Lemma 8. Closing the gap to determine whether the leading constant is 1 remains open.

*In Lean:* Allocations can be modeled as partitions of `Fin m` into `Fin n`. Agent valuations are functions `Finset (Fin m) → ℝ` satisfying `v ∅ = 0` and monotonicity `∀ S T, S ⊆ T → v S ≤ v T`. Maximin share is defined in the knowledge base as `maximin_share`. The threshold `μ n` is defined as the maximum `m` for which every monotone profile on `m` goods admits an MMS allocation. The asymptotic equality is expressed via `Asymptotics.IsLittleO` with the `atTop` filter on `ℕ`: `(fun n ↦ (μ n : ℝ) - n - Real.log n / Real.log 2) =o[atTop] (fun n ↦ Real.log n / Real.log 2)`. Small cases of `μ n` for specific n are finite and decidable by exhaustion over valuation profiles and allocations.

*Nodes:* `mms_threshold_monotone_asymptotic` (statement), `mms_two_agents_four_goods_not_exists` (partial), `mms_exists_monotone_of_le` (partial), `mms_threshold_monotone_two` (partial)

### OP-339 · Convergence of iterated Round Robin under adjacent swaps for two agents

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.23040, Conjecture 3.14 — *On the Convergence of Iterated Round Robin*

Let there be n = 2 agents and m >= 5 items allocated using the Round Robin sequence pi = (1, 2, 1, 2, ...). Each agent has an additive utility function consistent with a strict linear order over the items. In iterated Round Robin starting from truthful preferences, at each step an agent who can strictly improve their utility by exchanging two adjacent items in their reported ranking performs a best-response adjacent swap. Does this iterated Round Robin dynamic always converge to a pure Nash equilibrium under adjacent swaps for all m >= 5, or can it enter a cycle?

> Though we did not manage to prove it, we are fairly certain that $\mathrm{IRR}$ actually converges under adjacent swaps for $n=2$ and any $m$ , and leave it as a conjecture.

*Why:* The paper proves that iterated Round Robin under adjacent swaps converges to a pure Nash equilibrium for n = 2 and m = 4, but may cycle for n = 3 and m = 5; it conjectures that for n = 2, convergence holds for all m.

*In Lean:* In Mathlib, define reported rankings as permutations (Equiv.Perm (Fin m) or linear orders), adjacent transpositions as Equiv.swap i (i + 1), the Round Robin allocation mechanism via sequential greedy choices according to the sequence (1, 2, 1, 2, ...), and the transition relation of adjacent-swap best responses. For any fixed small m (e.g. m = 5), existence of cycles is a finite reachability problem on a state graph of size (m!)^2, which is decidable by exhaustive computation or SAT encoding.

*Nodes:* `iterated_round_robin_two_agents_adjacent_swaps_converges` (statement)

### OP-437 · Sufficiency of two straight-line cuts for three agents in the plane

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.27956, Conjecture 2 — *Splitting Planar Necklaces with Few Straight Cuts*

Let P ⊂ ℝ² be a finite set of m points in the plane, colored red and blue, such that the number of red points and the number of blue points are both multiples of 3. Do there always exist two straight lines in ℝ² and an allocation of the regions formed by the two lines among 3 agents (where points on lines may be assigned to either adjacent region) such that each agent receives exactly one-third of the red points and one-third of the blue points?

> If $k=3$ , there is always an exact solution consisting of two cuts.

*In Lean:* Two lines in ℝ² define at most 4 convex regions. Allocating these regions among 3 agents means assigning one agent two regions (such as opposite vertical sectors) and the other two agents one region each. In Lean, lines can be represented as two affine linear maps f₁, f₂ : ℝ² → ℝ. A finite point set P = R ∪ B with |R|, |B| ∈ 3ℕ is partitioned into three subsets A₁, A₂, A₃ with |A_i ∩ R| = |R|/3 and |A_i ∩ B| = |B|/3, each subset contained in the closure of its allocated regions. Rational instances for small m can be verified by exhaustive enumeration of the O(m⁴) cell combinatorics.

*Nodes:* `planar_necklace_three_agents_three_cuts` (partial), `not_is_straight_line_cut_consistent_singleton_of_three_agents` (partial), `planar_necklace_three_agents_two_cuts_conjecture` (statement), `is_straight_line_cut_consistent_mono` (partial), `is_straight_line_cut_consistent_of_parallel_cuts` (partial), `planar_necklace_three_agents_two_cuts` (statement), `planar_necklace_two_cuts_six_points` (partial), `planar_necklace_three_agents_cuts_ge_two` (partial)

### OP-53 · Existence of PROPm orientations

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2602.18098, Sec. 6 (Conclusion) — *Fair Orientations: Proportionality and Equitability*

In the orientation model, items (goods) are edges of a multigraph whose vertices are the agents, each item is relevant only to its two endpoints and must be given to one of them. An agent's proportional share is the sum over relevant items e of v_i(e)/n_e, where n_e = 2 is the number of agents to whom e is relevant. PROPm relaxes proportionality by the minimax-item slack (between PROP1 and PROPX). Does every instance with nonnegative additive valuations admit a PROPm orientation?

> a notion lying between PROP1 and PROPX, and to investigate whether PROPm orientations always exist. The non-existence example for PROPX presented in this paper does not imply the non-existence of PROPm orientations.

*Why:* PROP1 orientations always exist for goods on multigraphs, while PROPX orientations need not exist and deciding their existence is NP-complete (results of the source).

*Nodes:* `propm_orientation_exists_of_le_five` (partial), `propm_orientation_of_out_degree_two` (partial)

### OP-340 · Polynomial bound on convergence of iterated Round Robin under item-preserving swaps

- **topic** fair_division · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.23040, Theorem 3.13; the paper does not ask it — *On the Convergence of Iterated Round Robin*

Let n >= 3 be a fixed number of agents, and let m items be allocated via the Round Robin sequence pi = (1, 2, ..., n, 1, 2, ...). Agents have additive valuations consistent with strict linear preference rankings over items. In iterated Round Robin starting from truthful preferences, at each step an agent performs a strictly profitable item-preserving swap (exchanging two items in their reported ranking such that an item initially allocated to the agent is demoted yet remains allocated to that agent after the swap). Is the maximum number of manipulations in any such execution bounded by a polynomial in m, or can it be superpolynomial in m?

*Why:* Theorem 3.13 proves that iterated Round Robin under item-preserving swaps converges to a pure Nash equilibrium for any n >= 2 and m items within m! - 1 steps. For n = 2, Theorem 3.12 proves convergence in at most m(m-1)/2 steps via a potential function based on Kendall tau distance. The authors note that the Kendall tau argument does not extend to n >= 3 (the sum of pairwise Kendall tau distances can increase), leaving a large gap between the O(m^2) bound for two agents and the O(m!) bound for three or more agents.

*In Lean:* Stated via the Round Robin simulator on Fin n and Fin m with additive utility profiles. The mathematical question asks whether the length of any chain of strictly profitable item-preserving swaps starting from the truthful profile is bounded by C * m^k for constants C, k depending only on n, or whether superpolynomial lower bounds exist. Small cases can be explored by searching for the longest chain in the finite state transition graph.

*Nodes:* `round_robin_item_preserving_swaps_polynomial_convergence` (statement), `iterated_round_robin_item_preserving_swaps_factorial_bound` (partial), `iterated_round_robin_item_preserving_swaps_zero_of_card_le` (partial), `round_robin_item_preserving_swaps_three_agents_four_items_le_one` (partial)

### OP-345 · Equivalence of EF1 guarantees for Round-Robin and recursively balanced sequences

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.23686, Sec. 6, second paragraph — *Revisiting the Fairness of Pure Nash Equilibria of Round-Robin*

Let alpha_RR be the largest universal EF1 approximation factor guaranteed at every pure Nash equilibrium of every Round-Robin instance with additive valuations, and let alpha_RB be the corresponding factor for all fixed recursively balanced picking sequence mechanisms. Does allowing the agent picking order to vary across rounds strictly decrease the worst-case EF1 guarantee, i.e., is alpha_RB < alpha_RR, or is alpha_RB = alpha_RR?

> In particular, does allowing the order to change between rounds affect the sharp guarantee? The lower-bound proof uses only that no agent is more than one turn ahead of another, whereas the upper-bound construction uses the same order in every round.

*Why:* The lower bound of 1/2 applies to all recursively balanced picking sequences, while the upper-bound construction of 2/3 uses standard Round-Robin where the order of agents is identical in every round. Whether varying the order between rounds can strictly degrade the worst-case EF1 factor is open.

*In Lean:* Define alpha_RB as the infimum of the guaranteed EF1 approximation factor over all fixed recursively balanced picking sequence mechanisms, additive valuations, and pure Nash equilibria. The question asks whether alpha_RB = alpha_RR. In Lean, this is formalised as an equality of two infima over subsets of picking sequences.

*Nodes:* `round_robin_sequence_is_recursively_balanced` (partial), `recursively_balanced_alpha_le_round_robin_universal_alpha` (partial), `recursively_balanced_alpha_eq_round_robin_universal_alpha` (statement)

### OP-346 · Best guaranteed EF1 factor for Round-Robin pure Nash equilibria with three agents

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.23686, Sec. 6, third paragraph — *Revisiting the Fairness of Pure Nash Equilibria of Round-Robin*

For fair division with indivisible goods and additive valuations allocated via the Round-Robin mechanism with n = 3 agents, what is the supremum alpha_RR(3) of factors alpha in [0, 1] such that every pure Nash equilibrium induces an alpha-EF1 allocation? In particular, is alpha_RR(3) equal to 15/16 (the bound from the 8-good counterexample), or does it decrease towards 2/3 as the number of goods grows?

> Determining the best guaranteed factor for each fixed number of agents could distinguish which part of the gap comes from additional strategic interaction and which part comes from the number of rounds.

*Why:* For two agents, every pure Nash equilibrium of Round-Robin is 1-EF1. For three agents, Proposition 1 shows that 1-EF1 fails and yields an upper bound of 15/16 with 8 goods. It is open whether 15/16 is the tight worst-case factor for three agents or whether the guarantee decreases as the number of rounds grows.

*In Lean:* Restricting the number of agents to n = 3, define alpha_RR(3) as the infimum of the EF1 ratio over all 3-agent additive instances and pure Nash equilibria of Round-Robin. For small numbers of goods (e.g., m <= 9), whether an instance has an equilibrium violating a given threshold can be verified by computational search (`decide`).

*Nodes:* `round_robin_three_agents_pne_not_alpha_ef1_of_three_quarters_lt` (partial), `round_robin_alpha_three_eq_two_thirds` (statement), `not_is_guaranteed_round_robin_ef1_factor_three_fifteen_sixteenths` (partial), `not_is_guaranteed_round_robin_ef1_factor_three_of_three_quarters_lt` (partial), `is_guaranteed_round_robin_ef1_factor_three_half` (partial)

### OP-66 · Best approximation ratio for temporal EFX under identical days

- **topic** fair_division · **origin** stated · **tractability** 3/5 · **interest** 2/5
- **source** arXiv:2607.17224, Sec. 7 (Discussion and Future Works); Theorems 2 and 3 — *Temporal Fair Division of Indivisible Goods with Structured Constraints*

Goods arrive over rounds t = 1..T and are allocated irrevocably. An allocation sequence is alpha-TEFX if after every round the cumulative allocation is alpha-EFX: v_i(A_i) >= alpha v_i(A_j minus g) for all agents i, j and goods g in A_j. Under identical days the same multiset of goods (same values for every agent) arrives each round. What is the largest alpha such that an alpha-TEFX allocation always exists under identical days (for two agents, and in general)?

> One problem is the approximation ratio for TEFX under identical days. The result we have given in this paper is weak.

*Why:* Exact TEFX can fail under identical days when T > 2, even for two agents with identical valuations (Theorem 2); a 1/2-TEFX allocation exists and is computable in polynomial time for two agents (Theorem 3).

*Nodes:* `tfx_identical_days_upper_bound` (partial)

### OP-51 · Exact subsidy for envy-free orientations of multigraphs

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 2/5
- **source** arXiv:2502.13671, Sec. 1.1 (Table 1) and Sec. 7, first open problem — *On the Subsidy of Envy-Free Orientations in Graphs*

Agents are the vertices of a multigraph and items are its edges; each edge can only go to one of its two endpoints (an orientation). Valuations are monotone, an agent values only edges incident to her, and the largest marginal value of any edge is at most 1. What is the worst-case minimum total subsidy needed to make some orientation envy-free, as a function of the number n of agents? The known bounds are n - 2 (lower) and n - 1 (upper).

> Firstly, there is a constant additive gap between the upper and lower bounds in the general case of multigraph and monotone valuations. Closing this gap is an intriguing theoretical problem.

*Why:* A total subsidy of n - 1 always suffices (Theorem 9), and a simple-graph instance needs n - 2 (Example 20), which is tight for simple graphs (Theorem 21). For additive valuations on multigraphs the answer is n/2.

*Nodes:* `multigraph_orientation_subsidy_three_halves` (partial), `multigraph_orientation_subsidy_four_agents` (partial)

### OP-72 · Banzhaf veto distortion at simple majority with strict quota

- **topic** general_equilibrium · **origin** stated · **tractability** 3/5 · **interest** 2/5
- **source** How Banzhaf Makes a Victor: Curing a Distortion Paradox in Weighted Voting (EC 2026), Sec. 5 (Veto Distortion), after Theorem 5.2 — *How Banzhaf Makes a Victor: Curing a Distortion Paradox in Weighted Voting*

Inverse power problem: given a target distribution m over players and quota q, choose voting weights whose p-propensity Banzhaf power is closest to m. The veto distortion of an instance is max{(1 - q) / (smallest m_i of a player who is a veto player under some optimal weights), 1}, and the veto distortion at quota q is its supremum over m. For q > 1/2 it is unbounded and for q = 1/2 with non-strict quota it equals 1. What is the veto distortion at q = 1/2 with strict quota (weights > 1/2 win); in particular, is it bounded?

> There remains the case 𝑞 = 1/2 with strict quota (i.e., weights > 𝑞 are winning).

*Why:* Theorem 5.1: for every q in (1/2, 1) and every propensity p the veto distortion is unbounded; Theorem 5.2: with non-strict quota at q = 1/2 there is no distortion. For strict quota 1/2 the target (5/12, 5/12, 2/12) gives distortion at least 6/5.

*Nodes:* `banzhaf_strict_majority_veto_distortion_ge_five_thirds` (partial)

### OP-119 · Exact value of optimal oriented diameter for diameter 4 graphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.09648, Section 1 — *An asymptotically tight bound on oriented diameter*

Let f(4) be the smallest integer such that every finite connected bridgeless simple graph of diameter 4 admits a strong orientation of directed diameter at most f(4). Determine the exact value of f(4) within the known range {12, 13, 14, 15, 16}, and in particular whether f(4) = 12.

> Feng, Lei, Lian and Ren [ 11 ] proved $f(4)\leq 16$ . Together with the general lower bound, this gives $12\leq f(4)\leq 16$ , leaving the exact value undetermined.

*In Lean:* In Lean 4, this specializes the definition of oriented diameter to graphs of diameter 4. Since diameter 4 graphs with small vertex counts can be exhaustively generated and their orientations checked, small counterexamples or verification for bounded orders could be carried out computationally via `decide` or boolean satisfiability encoding.

*Nodes:* `oriented_diameter_four_lower_bound` (partial), `op_119_oriented_diameter_four_eq_twelve` (statement)

### OP-123 · Existence of an 8-regular triangle-distinct graph

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.08478, Section 1, paragraph 2; the paper does not ask it — *Regular $K_3$-Irregular Graphs of Every Regularity at Least Nine*

Does there exist a finite simple 8-regular triangle-distinct graph? That is, does there exist a finite simple graph $G = (V, E)$ such that every vertex $v \in V$ has degree $\deg_G(v) = 8$, and the triangle-degrees $\operatorname{td}_G(v) = |\{ \{u, w\} \subseteq V \setminus \{v\} : \{u, v\}, \{w, v\}, \{u, w\} \in E \}|$ are pairwise distinct for all $v \in V$?

*Why:* Hak, Kozerenko, and Serdiuk (arXiv:2507.18776) showed that no r-regular triangle-distinct graph exists for r <= 7, and narrowed the possible orders of an 8-regular triangle-distinct graph to six candidate values. The present paper establishes existence for all regularities r >= 9. Consequently, r = 8 is the sole remaining regularity whose status is open.

*In Lean:* In Lean 4, using `SimpleGraph`:
```lean
def IsTriangleDistinct {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Function.Injective (fun v : V =>
    (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2)).card)

def Exists8RegularTriangleDistinct : Prop :=
  ∃ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 8) ∧ IsTriangleDistinct G
```
Because prior work narrowed the candidate orders of an 8-regular triangle-distinct graph to at most six specific integers, each finite candidate order can in principle be verified or refuted computationally.

*Nodes:* `card_le_twenty_nine_of_regular_eight_triangle_distinct` (partial), `exists_nonempty_regular_eight_triangle_distinct` (statement), `regular_eight_triangle_distinct_card_ge_fifteen` (partial)

### OP-134 · Local average order of dominating sets containing a stem

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.11446, Conjecture 6.1 — *On the local average order of dominating sets*

Let $G$ be a finite simple graph of order $n \ge 2$ without isolated vertices. A vertex $u \in V(G)$ is a leaf if $\deg(u) = 1$, and an $l$-stem if it has exactly $l$ leaf neighbors. A graph is star-like if every vertex is either a leaf or an $l$-stem with $l \le 2$. For any vertex $v \in V(G)$, let $\mathcal{D}_v(G)$ be the set of dominating sets of $G$ containing $v$, and let $avd_v(G) = \frac{1}{|\mathcal{D}_v(G)|} \sum_{S \in \mathcal{D}_v(G)} |S|$ be the local average order of dominating sets containing $v$. If $v$ is an $l$-stem with $l \ge 1$, is it always true that $avd_v(G) \le \frac{4n+1}{6}$, with equality if and only if $l = 1$ and $G$ is star-like?

> Let $G$ be a graph of order $n\geq 2$ without isolated vertices, and let $v$ be an $l$ -stem of $G$ , where $l\geq 1$ . Then    $avd_{v}(G)\leq\frac{4n+1}{6},$    with equality if and only if $l=1$ and $G$ is star-like.

*In Lean:* Given `(G : SimpleGraph V)` with `[Fintype V]` and `[DecidableRel G.Adj]`, define `IsDominating (S : Finset V) : Prop := ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v`. Let `localDomSets (v : V) : Finset (Finset V)` be `{S : Finset V | IsDominating S ∧ v ∈ S}`. Define `avd_v (v : V) : ℚ := (∑ S ∈ localDomSets v, (S.card : ℚ)) / (localDomSets v).card`. An $l$-stem is a vertex whose `neighborFinset` contains exactly $l$ vertices of degree 1. The conjecture is a universal statement over finite graphs, decidable by exhaustive enumeration for small orders.

*Nodes:* `simple_graph_local_avg_dominating_order_stem_le` (statement), `simple_graph_local_avg_dominating_order_lt_of_two_le_stem` (partial)

### OP-144 · Equality of tree stacking number and the tree estimate

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.09650, Conjecture 5.6 — *The Almost Stacked Hypothesis: A Conjectural Analogue of Sjöstrand's Cover Pebbling Theorem*

Let $T$ be any finite tree. The stacking number $\operatorname{stack}(T)$ is the minimum integer $t \ge 2$ such that every configuration of $t$ pebbles on $T$ can be transformed, by standard pebbling steps (removing 2 pebbles from a vertex and placing 1 on an adjacent vertex), into a configuration supported on a single vertex. For a vertex $r \in V(T)$, let $\operatorname{leaf}_T(r)$ be the number of leaves of $T$ distinct from $r$, and let $\rho_T(r) = \sum_{v \in V(T),\, v = r \text{ or } \deg(v) > 1} \deg(v) \cdot 2^{\operatorname{dist}_T(r, v)}$. Define $\operatorname{estim}(T) = \max\left\{2,\, 1 + \max_{r \in V(T)} (\rho_T(r) + \operatorname{leaf}_T(r))\right\}$. Does the equality $\operatorname{stack}(T) = \operatorname{estim}(T)$ hold unconditionally for every finite tree $T$?

> We prove unconditionally that  $\operatorname{stack}(T)\geq\operatorname{estim}(T)$ and prove the reverse inequality under ASH. Consequently, ASH yields $\operatorname{stack}(T)=\operatorname{estim}(T)$ , and we conjecture that this equality holds unconditionally.

*Why:* The paper proves the lower bound unconditionally (Theorem 5.2) and the upper bound assuming the Almost Stacked Hypothesis (Theorem 5.4), but the unconditional equality for arbitrary configurations remains open.

*In Lean:* Represent a finite tree as a `SimpleGraph V` on `[Fintype V]` that is connected and acyclic. Define a configuration as `c : V → ℕ`, with pebbling moves defined as an inductive reachability relation. Define `stack T` as the least integer `t ≥ 2` such that every configuration of size `t` is stackable. Define `estim T` via graph distance `dist r v`, degrees, and leaf counting. The statement is `∀ (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj], T.Connected → T.IsTree → stack T = estim T`. Small cases for trees up to 10 vertices are decidable by finite state space exploration (`decide`).

*Nodes:* `simple_graph_is_tree_stacking_number_eq_tree_estimate` (statement), `simple_graph_is_tree_tree_estimate_le_stacking_number` (partial), `path_graph_two_stacking_number_eq_tree_estimate` (partial), `path_graph_three_stacking_number_eq_tree_estimate` (partial), `star_graph_four_stacking_number_eq_tree_estimate` (partial), `star_graph_one_stacking_number_eq_tree_estimate` (partial), `op144_tree_stacking_number_eq_tree_estimate` (statement)

### OP-193 · k-tightness of a cycle plus an isolated vertex

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.17884, Sec. 1, after Conjecture 1.3 — *The chromatic number of $G$-stable Kneser graphs*

Let $k \ge 3$ and $m \ge 4k - 3$ be integers. Let $G = C_m \sqcup K_1$ be the disjoint union of an $m$-cycle and an isolated vertex (so $G$ has $n = m+1$ vertices). Is $G$ always $k$-tight; that is, does the $G$-stable Kneser graph $\operatorname{KG}(C_m \sqcup K_1, k)$ have chromatic number $(m+1) - 2k + 2 = m - 2k + 3$?

> even the simplest case not covered by Schrijver’s theorem, a cycle of length at least $4k-3$ together with an isolated vertex, is open; we were only able to prove it asymptotically.

*In Lean:* Stated in Lean by taking $G$ to be the disjoint union of `SimpleGraph.cycleGraph m` and a singleton graph `⊥ : SimpleGraph Unit`. The statement is `(GStableKneser G k).chromaticNumber = m - 2 * k + 3`. For specific small values, such as $k=3$ and $m=9$ on 10 vertices, this is decidable by computation on finite graphs.

*Nodes:* `op_193_cycle_isolated_vertex_k_tight` (statement), `op_193_cycle_isolated_vertex_k3_m9` (partial), `op_193_asymptotic_k_tightness` (partial), `op_193_cycle_isolated_vertex_chromatic_le` (partial), `op_193_cycle_isolated_vertex_k_tight_iff_ge` (partial), `is_k_tight_cycle_sum_unit_iff` (partial)

### OP-216 · Strong chromatic-choosability of odd antiholes

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.14241, Conjecture 9 — *Restricting Odd Antiholes in Critical Graphs via List Coloring*

For every integer $\ell \ge 3$, is the odd antihole $\overline{C_{2\ell-1}}$ (the complement of the cycle of length $2\ell-1$) strongly $\ell$-chromatic-choosable? That is, since $\chi(\overline{C_{2\ell-1}}) = \ell$, does every list assignment $L$ assigning a list of size $\ell-1$ to each vertex of $\overline{C_{2\ell-1}}$ admit a proper list coloring unless all vertices are assigned the identical list of colors?

> For every integer $\ell\geq 3$ , the odd antihole $\overline{C_{2\ell-1}}$ is strongly $\ell$ -chromatic-choosable.

*Why:* Theorem 8 establishes list-colorability for complements of hypomatchable graphs under a common palette assumption. Removing the common palette assumption yields Conjecture 9, which the authors prove implies the full extremal antihole characterization (Conjecture 3) for all critical graphs. The case ell = 3 is classical and ell = 4 is known, leaving ell >= 5 open.

*In Lean:* A graph $G$ on vertex set $V$ has list-assignment $L : V \to \text{Finset } C$. An $L$-coloring is a proper coloring $\varphi : V \to C$ with $\varphi(v) \in L(v)$ for all $v$. A graph with $\chi(G) = \ell$ is strongly $\ell$-chromatic-choosable if for every assignment $L$ with $|L(v)| = \ell - 1$ for all $v$, $G$ is $L$-colorable unless $L(u) = L(v)$ for all $u, v \in V$. The complement of an odd cycle $\overline{C_{2\ell-1}}$ can be defined directly via `SimpleGraph.compl (SimpleGraph.cycleGraph (2 * \ell - 1))`. For each fixed small $\ell$ (e.g. $\ell = 5$, i.e. $\overline{C_9}$), strong 5-chromatic-choosability is a finite combinatorial problem over list colorings, verifiable by computational list-coloring checkers.

*Nodes:* `odd_antihole_not_colorable_of_identical_lists` (partial), `odd_antihole_colorable_of_common_palette` (partial), `odd_antihole_chromaticNumber` (partial), `odd_antihole_strongly_chromatic_choosable` (statement), `cycle_five_compl_strongly_chromatic_choosable` (partial), `cycle_nine_compl_strongly_chromatic_choosable` (partial), `cycle_eleven_compl_strongly_chromatic_choosable` (partial)

### OP-223 · Poset connectivity of sustainable and non-sustainable trees under generalized tree shifts

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.17078, Open Problem 6.1 — *Sustainable trees*

Let $T$ be a tree on $n$ vertices. A tree $T'$ is obtained from $T$ by a generalized tree shift (GTS) from candidate $v$ to beneficiary $u$ if all internal vertices of the path connecting $u$ and $v$ in $T$ have degree 2, $w$ is the neighbour of $v$ on this path, and $T'$ is formed by removing every edge $vz$ for $z \in N(v) \setminus \{w\}$ and adding the edge $uz$. An edge $e$ of a tree $T$ is sustainable if there exists a non-edge $f$ such that $T - e + f$ is a tree and $\lambda_1(T - e + f) \ge \lambda_1(T)$, where $\lambda_1$ is the adjacency spectral radius; $T$ is sustainable if every edge of $T$ is sustainable, and non-sustainable otherwise.
Under the partial order on trees of order $n$ generated by generalized tree shifts (with minimum element $P_n$ and maximum element $K_{1, n-1}$):
(1) For every sustainable tree $X$ on $n$ vertices, does there exist a sequence of sustainable trees $X_1, X_2, \dots, X_k$ such that $X_1 \cong P_n$, $X_k \cong X$, and each $X_{i+1}$ is obtained from $X_i$ by a generalized tree shift?
(2) For every non-sustainable tree $X$ on $n$ vertices, does there exist a sequence of non-sustainable trees $X_1, X_2, \dots, X_k$ such that $X_1 \cong X$, $X_k \cong K_{1, n-1}$, and each $X_{i+1}$ is obtained from $X_i$ by a generalized tree shift?

> Equivalently, this problem asks whether the sustainable trees form a connected subposet containing $P_{n}$ , and whether the non-sustainable trees form a connected subposet containing $K_{1,n-1}$ , when one restricts the tree-shift order to each class.

*In Lean:* Can be formalized using Mathlib's `SimpleGraph` and `IsTree`. A generalized tree shift can be defined as an inductive transition relation between trees on a `Fintype` vertex set. The adjacency matrix is provided by `SimpleGraph.adjMatrix ℝ`, and its spectral radius is the operator norm or supremum of eigenvalues of the symmetric matrix. Small cases ($n ≤ 8$) have very few trees and are fully decidable by exhaustive computation (`decide` on finite graph structures and rational/algebraic approximations of the spectral radius).

*Nodes:* `op223_poset_connectivity` (statement), `op223_path_is_sustainable` (partial), `op223_star_is_nonsustainable` (partial), `op223_gts_is_tree` (partial), `op223_poset_connectivity_conjecture` (statement), `op223_gts_spectral_radius_le` (partial), `op223_no_nonsustainable_tree_fin_three` (partial), `op223_sustainable_tree_fin_four` (partial), `op223_nonsustainable_tree_fin_four` (partial)

### OP-250 · Exact order of (1, z, g)-mixed cages

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.14110, Conjecture 2 — *New mixed cages, bounds and computational results*

Let $z \geq 1$ and $g \geq 3$ be integers. Is the minimum order $n(1,z,g)$ of a mixed graph that is 1-regular in edges and $z$-regular in arcs with girth $g$ equal to $N(z,g)$, where $N(z,g) = z(g-1) + 2$ when $z$ is even, and $N(z,g) = (z+1)(g-1)$ when $z$ is odd?

> We already mentioned that all our computational results suggest that this bound is sharp. Considering all of this, we propose the following:  ### Conjecture 2 .    $n(1,z,g)=N(z,g)=\begin{cases}z(g-1)+2&\textup{$z$ even,}\\ (z+1)(g-1)&\textup{$z$ odd.}\\ \end{cases}$

*Why:* The authors prove the upper bound n(1,z,g) <= N(z,g) for all z >= 1 and g >= 3 by constructing the circulant mixed graphs M(z,g), and conjecture sharpness based on exhaustive computational searches matching N(z,g) for all tested parameters.

*In Lean:* Define mixed graphs as a structure with a vertex type and two relations: an irreflexive symmetric edge relation, and an irreflexive asymmetric arc relation, disjoint from each other. Define regularities: edge degree r = 1, out-degree z, in-degree z. Define girth as the minimum length of a cycle (with directed arcs or undirected edges). Define n(1,z,g) as the infimum (or minimum) of the cardinality of the vertex set among all (1,z,g)-mixed graphs. State that n(1,z,g) = N(z,g) where N(z,g) is z*(g-1)+2 for even z and (z+1)*(g-1) for odd z. For any fixed small z and g, n(1,z,g) is decidable by exhaustive search on graphs of order up to N(z,g).

*Nodes:* `mixed_cage_order_one_eq` (statement), `mixed_cage_order_one_girth_three` (partial)

### OP-306 · Sharpness of the wild number lower bound for minimum proper colorings of complete graphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.22142, Section 6, Conjecture — *Wild number for spanning trees in complete and complete bipartite graphs*

Let $n \ge 3$ be an integer, and let $K_n$ be the complete graph on $n$ vertices. For every minimum proper edge coloring $\rho$ of $K_n$ (using $\chi'(K_n)$ colors, where $\chi'(K_n) = n$ if $n$ is odd and $n-1$ if $n$ is even), is the wild number $\operatorname{wld}_\rho(K_n)$ equal to $\lfloor \frac{4\lceil n/2\rceil}{3} \rfloor$?

> Theorem 3.5 shows that the wild number for $K_{n}$ with a minimum proper coloring is exactly the lower bound for $3\leq n\leq 12$ . These results lead to the following conjecture.

*Why:* The paper proves the lower bound for all n >= 3 (Theorem 3.4) and proves it is sharp for 3 <= n <= 12 (Theorem 3.5), but sharpness for all n >= 13 remains open.

*In Lean:* Given a SimpleGraph V with edge coloring c : Sym2 V -> C, a color-connecting set W : Finset (Sym2 V) is one where for every color k, the subgraph with edges c^{-1}(k) \cup W is connected. The wild number wld is the minimum cardinality of such W. The conjecture states that for complete graphs on n vertices with a proper edge coloring using the chromatic index number of colors, wld is identically floor(4*ceil(n/2)/3). For small n, this can be verified by exhaustive search or SAT/SMT deciders.

*Nodes:* `wild_number_complete_graph_min_proper_coloring_ge` (partial), `wild_number_complete_graph_min_proper_coloring_eq` (statement), `wild_number_complete_three_min_proper_coloring_eq` (partial), `wild_number_complete_graph_279_min_proper_coloring_eq` (partial)

### OP-310 · Rich-neighbor 5-edge-coloring of subcubic graphs with Delta(G[V3]) at most 2

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.21868, Sec. 4 — *Rich-neighbor 5-edge-colorings of subcubic graphs whose 3-vertices induce a matching*

Let $G$ be a finite simple graph with maximum degree at most 3. Let $V_3 = \{v \in V(G) : d_G(v) = 3\}$ be the set of vertices of degree 3 in $G$, and let $G[V_3]$ denote the induced subgraph on $V_3$. Suppose that $\Delta(G[V_3]) \le 2$. Does $G$ admit a rich-neighbor 5-edge-coloring?

> A natural next step is to consider graphs satisfying  $\Delta(G[V_{3}])\leq 2$ . In that setting, the length-one threads need not form a matching, so the matching argument for the singleton lists in $Q$ no longer applies directly.

*Why:* The authors state this as the natural next step beyond their theorem Delta(G[V_3]) <= 1 towards the full subcubic conjecture. Note that K_4 has Delta(K_4[V_3]) = 3, so any graph with Delta(G[V_3]) <= 2 automatically excludes K_4.

*In Lean:* In Lean 4, using `SimpleGraph V` with `[Fintype V]`. The set of vertices of degree 3 is `V3 = {v : V | G.degree v = 3}`, and `G.induce V3` is its induced subgraph. The hypothesis is `∀ v ∈ V3, (G.induce V3).degree v ≤ 2`. The rich-neighbor 5-edge-coloring property is defined as in the subcubic conjecture. For small graphs, existence is decidable by `decide`.

*Nodes:* `subcubic_three_vertices_max_degree_le_one_exists_rich_neighbor_five_coloring` (partial), `subcubic_three_vertices_max_degree_le_two_exists_rich_neighbor_five_coloring` (statement), `subcubic_subgraph_three_vertices_max_degree_le_two` (partial), `maxDegree_induce_V3_le_two_iff` (partial), `subcubic_maxDegree_induce_V3_le_two_exists_rich_neighbor_five_coloring` (statement), `subcubic_induce_V3_maxDegree_le_one_exists_rich_neighbor_five_coloring` (partial), `complete_four_not_induce_V3_maxDegree_le_two` (partial), `op_310_subcubic_degree_three_induce_le_two_exists_rich_neighbor_five_coloring` (statement), `maxDegree_induce_V3_le_two_of_card_le_three` (partial)

### OP-320 · Directed cuts of size at least ceil((d-1)m/(2(2d-1))) for digraphs of minimum outdegree d

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.21381, Conjecture 6.1 — *Optimally large cuts in both directions*

Let $d \ge 2$ be an integer, and let $G$ be a finite directed graph with $m$ edges and minimum outdegree at least $d$ (that is, every vertex $v \in V(G)$ satisfies $d^+(v) \ge d$). Is there a vertex partition $V(G) = A \mathbin{\dot{\cup}} B$ such that $e_G(A,B) \ge \left\lceil \frac{d-1}{2(2d-1)}m \right\rceil$ and $e_G(B,A) \ge \left\lceil \frac{d-1}{2(2d-1)}m \right\rceil$?

> Let $d\geq 2$ be an integer, and let $G$ be a digraph with $m$ edges and minimum outdegree at least $d$ . Then there is a partition $V(G)=A\mathbin{\dot{\cup}}B$ such that

*Why:* Scott (2005) asked for the maximum fraction of edges in directed cuts in both directions. Lee, Loh, and Sudakov conjectured the asymptotic coefficient (d-1)/(2(2d-1)). This paper proves that bound with the optimal additive constant for large m, and proves the linear bound ceil(m/6) for all m when d = 2. Conjecture 6.1 asks whether ceil((d-1)m / (2(2d-1))) holds for all m and all d >= 2.

*In Lean:* In Lean 4, a digraph on a finite type `V` can be represented as `G : Digraph V` or using a relation `Adj : V → V → Prop` with `[DecidableRel Adj]`. The edge set `E(G)` is the subtype of pairs `(u, v)` with `Adj u v`. Outdegree of `u` is the cardinality of `{v : V | Adj u v}`. A partition is a pair of subsets `A, B : Finset V` with `Disjoint A B` and `A ∪ B = Finset.univ`. The cut `e(A, B)` is the cardinality of pairs `(u, v) ∈ A ×ˢ B` with `Adj u v`. For any fixed small `d` (e.g. `d = 3`) and small `m`, the statement is decidable by exhaustive search over all digraphs and all bipartitions.

*Nodes:* `digraph_exists_bipartition_both_cuts_ge_ceil_div_six` (partial), `digraph_exists_bipartition_both_cuts_ge_min_outdegree_bound` (statement), `digraph_conjecture_six_one` (statement), `digraph_apex_over_bidirected_complete_three_has_bipartition` (partial), `digraph_apex_over_bidirected_complete_two_has_bipartition` (partial)

### OP-380 · Edge-connectivity threshold for modulo-7 orientations and strong Z_7-connectivity

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.07034, Sec. 4.3, after Prop. 4.5 — *Graphic additive bases and graph flows*

Is the minimum edge-connectivity guaranteeing that every graph has a modulo-7 orientation (an orientation where every vertex outdegree is congruent to indegree modulo 7) equal to 13 or 14? Equivalently, does every 13-edge-connected graph admit a modulo-7 orientation?

> The $4k$ -edge-connected counterexamples in [ 13 ] show that for $k=3,4$ the exact modulo-orientation and strong $\mathbb{Z}_{2k+1}$ -connectivity threshold is either $4k+1$ or $4k+2$ .

*Why:* For k = 3 (modulus 7), 12-edge-connected counterexamples are known and the paper proves sufficiency of (4k+2) = 14-edge-connectivity. It remains open whether the sharp threshold is 13 or 14.

*In Lean:* Represent G by a multigraph or simple graph type. The property of having a modulo-7 orientation means there is an orientation where outdegree minus indegree at every vertex is 0 modulo 7. The question is whether every 13-edge-connected graph has such an orientation, or whether there exists a 13-edge-connected graph with no modulo-7 orientation. Small multigraph counterexamples could be checked by SAT or integer programming solvers on finite graphs.

*Nodes:* `op_380_thirteen_edge_connected_has_modulo_seven_orientation` (statement), `fourteen_edge_connected_has_modulo_seven_orientation` (partial), `complete_twelve_no_modulo_seven_orientation` (partial)

### OP-404 · Nearly doubly regular property of arborescence-maximizing regular tournaments of order 4k + 1

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.25886, Conjecture 6.1 — *Extremal arborescences in graph orientations*

Let $k \ge 1$ be an integer and let $n = 4k + 1$. A tournament $T$ on $n$ vertices is regular if every vertex has outdegree $2k$. For two distinct vertices $i \neq j$, let $c_{ij} = |N_T^+(i) \cap N_T^+(j)|$ denote the number of common outneighbors of $i$ and $j$. The tournament $T$ is called nearly doubly regular if $c_{ij} \in \{k-1, k\}$ for all pairs of distinct vertices $i \neq j$. Is it true that every regular tournament of order $4k+1$ that maximizes the total number of arborescences $\tau(T)$ among all regular tournaments of order $4k+1$ is nearly doubly regular?

> For every $k\geq 1$ , every regular tournament of order $4k+1$ that maximizes the number of arborescences is nearly doubly regular.

*Why:* At order $n \equiv 3 \pmod 4$, arborescence maximizers among regular tournaments are known to be doubly regular tournaments. At order $n = 4k+1$, doubly regular tournaments cannot exist due to non-integrality of common outneighbor counts, and nearly doubly regular (NDR) tournaments are the nearest-integer analogue. The conjecture is verified computationally for orders 5, 9, 13, and 17.

*In Lean:* A tournament on `Fin n` is represented by an antisymmetric boolean matrix or directed graph. The arborescence count $\tau(T)$ is obtained via the matrix-tree theorem from the Laplacian cofactors (`Matrix.det`). The condition $c_{ij} \in \{k-1, k\}$ is a statement about intersection sizes of out-neighborhoods. Small cases $k=1$ ($n=5$) and $k=2$ ($n=9$) can be verified by exhaustive computation (`decide`).

*Nodes:* `digraph_common_out_count` (definition), `digraph_out_count` (definition), `digraph_arborescence_count_at` (definition), `digraph_arborescence_count` (definition), `regular_tournament_arborescence_max_nearly_doubly_regular` (statement), `regular_tournament_five_nearly_doubly_regular` (partial)

### OP-442 · Achromatic number of cubic Paley graphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.27510, after Theorem 1.4 — *The achromatic number of Paley graphs, Peisert graphs, and related Cayley graphs*

Let $q$ be a prime power satisfying $q \equiv 1 \pmod 6$, and let $G_3(q)$ denote the cubic Paley graph, whose vertices are the elements of $\mathbb{F}_q$ and where two distinct vertices $x, y \in \mathbb{F}_q$ are adjacent if and only if $x - y \in (\mathbb{F}_q^\times)^3$. Is it true that for all sufficiently large $q$, the achromatic number of $G_3(q)$ equals $\frac{q+2}{3}$?

> In the special case of cubic Paley graphs ( $k=3$ , $t=1$ ), for sufficiently large $q$ the bounds are $\frac{q+2}{3}\leq\chi_{a}(G_{3}(q))\leq\frac{q-1}{2}$ . We conjecture that for large enough $q$ , the lower bound is correct.

*In Lean:* In Lean 4, formalize the cubic Paley graph over `ZMod q` (for prime q) or `GaloisField p m` with `q ≡ 1 [MOD 6]` as a `SimpleGraph` whose edges are pairs with difference in the set of non-zero cubes. Define `SimpleGraph.achromaticNumber` as the maximum cardinality of the color type in an achromatic coloring. The conjecture is expressed as `∃ q₀ : ℕ, ∀ (q : ℕ) [Fact (Nat.Prime q)] (hq6 : q ≡ 1 [MOD 6]) (hq : q ≥ q₀), SimpleGraph.achromaticNumber (cubicPaleyGraph q) = (q + 2) / 3`. For small primes q = 7, 13, 19, the value of the achromatic number is decidable by `decide`.

*Nodes:* `simple_graph_coloring_is_achromatic` (definition), `simple_graph_achromatic_number` (definition), `cubic_paley_graph` (definition), `simple_graph_achromatic_number_le_max_degree_or_half` (partial), `cubic_paley_graph_achromatic_number_eventually_eq` (statement), `cubic_paley_graph_zmod_thirteen_achromatic_number` (partial), `cubic_paley_graph_zmod_nineteen_achromatic_number` (partial), `cubic_paley_graph_zmod_thirty_one_achromatic_number` (partial), `cubic_paley_graph_zmod_prime_achromatic_number_gt` (partial)

### OP-465 · Validity of the polygon conjecture for standardized Laplacians of order 4

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.14100, Sec. 7.3, Question 1 — *Digraph Laplacian spectra: The 2005 polygon conjecture fails for all orders above four*

Let $\mathcal{L}_4$ be the set of all real $4 \times 4$ matrices $\widetilde{L} = (\ell_{ij})_{i,j=1}^4$ such that $\sum_{j=1}^4 \ell_{ij} = 0$ for each $i \in \{1, 2, 3, 4\}$ and $-\frac{1}{4} \le \ell_{ij} \le 0$ for all $i \ne j$. Let $\Lambda_4 \subset \mathbb{C}$ be the set of all complex eigenvalues of matrices in $\mathcal{L}_4$. Let $S_4 \subset \mathbb{C}$ be the convex polygon with vertices $\lambda_k$ and $\bar{\lambda}_k$ for $0 \le k \le 3$, where $\lambda_k = \frac{1}{4} \sum_{m=1}^k (1 - (-i)^m)$ (with $i^2 = -1$). Is $\Lambda_4 = S_4$? Equivalently, is $\sup \{ |\operatorname{Im} \lambda| : \lambda \in \Lambda_4 \} = \frac{1}{4}$?

> Is $\Lambda_{4}=S_{4}?$ Proposition 17 reduces this to matrices with at most two fractional entries per row.

*Why:* The 2005 polygon conjecture by Agaev and Chebotarev was proven for n <= 3 and disproven in this paper for all n >= 5. Order 4 is the unique remaining case.

*In Lean:* In Lean 4, define `is_standardized_laplacian (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)` as having zero row sums and off-diagonal entries in `Set.Icc (-1/n) 0`. Define `S₄ : Set ℂ` as the convex hull of `λ_k` and their complex conjugates for `k ∈ Fin 4`, where `λ_k = (1/4) * ∑ m in Finset.range (k + 1), (1 - (-I) ^ m)`. The conjecture is stated as `∀ (L : Matrix (Fin 4) (Fin 4) ℝ), is_standardized_laplacian 4 L → ∀ z ∈ spectrum ℂ (L.map (algebraMap ℝ ℂ)), z ∈ S₄`. By Proposition 17, it suffices to check matrices with at most two non-extremal entries per row, making the problem amenable to cylindrical algebraic decomposition or interval branch-and-bound.

*Nodes:* `standardized_laplacian_order_four_zero_mem_spectrum` (partial), `standardized_laplacian_order_four_polygon_conjecture` (statement), `zero_mem_standardized_laplacian_polygon_four` (partial), `real_eigenvalue_unit_interval_mem_standardized_laplacian_polygon_four` (partial), `op_465_standardized_laplacian_order_four_polygon_conjecture` (statement), `standardized_laplacian_order_four_reduction_to_two_fractional` (partial), `standardized_laplacian_order_four_mem_polygon_of_sector_and_im_bounds` (partial)

### OP-309 · Rich-neighbor 5-edge-coloring of connected subcubic graphs other than K4

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** arXiv:2610.21868, Conjecture 1.1 — *Rich-neighbor 5-edge-colorings of subcubic graphs whose 3-vertices induce a matching*

Let $G$ be a finite connected simple graph with maximum degree at most 3 that is not isomorphic to the complete graph $K_4$. Does $G$ admit a rich-neighbor 5-edge-coloring, that is, a proper edge-coloring $\varphi : E(G) \to \{1, 2, 3, 4, 5\}$ such that every non-isolated edge is adjacent to a rich edge (an edge all of whose adjacent edges have pairwise distinct colors)?

> Every connected subcubic graph other than $K_{4}$ admits a rich-neighbor  $5$ -edge-coloring.

*Why:* The central conjecture of Petruševski and Škrekovski (2024), confirmed here for graphs with Delta(G[V_3]) <= 1 and previously for edgeless G[V_3].

*In Lean:* In Lean 4, a graph is modeled as `SimpleGraph V` with `[Fintype V]` and `[DecidableRel G.Adj]`. The subcubic condition is `∀ v : V, G.degree v ≤ 3`. A proper edge coloring is a map `c : G.edgeSet → Fin 5` such that incident edges receive distinct colors. An edge `e` is rich if `c` is injective on the set of edges adjacent to `e` in the line graph. A coloring is rich-neighbor if every non-isolated edge is adjacent to a rich edge. For any fixed subcubic graph, checking the existence of a rich-neighbor 5-edge-coloring is decidable by `decide`.

*Nodes:* `subcubic_connected_ne_complete_four_exists_rich_neighbor_five_coloring` (statement), `cyclic_four_block_graph_exists_rich_neighbor_five_coloring` (partial)

### OP-80 · Exploration time lower bound for temporal graphs with path snapshots

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.06228, Sec. 7, under "The role of the hub" — *Hiding a Vertex from the Temporal Explorer: A Lower Bound for Degree-Bounded Temporal Graphs*

Let $\mathcal{G} = (G_t)_{t \ge 1}$ be a temporal graph on a set $V$ of $n$ vertices such that every snapshot $G_t$ is a path graph spanning $V$ (i.e., a connected graph where two vertices have degree 1 and $n-2$ vertices have degree 2). An agent starts at an arbitrary vertex $v_1 \in V$ and at each time step $t \ge 1$ either stays at its current vertex or traverses an edge of $G_t$. Can the worst-case exploration time of such temporal graphs exceed $\Theta(n \log n)$? Specifically, does there exist a family of temporal graphs on $n$ vertices whose snapshots are all spanning paths requiring $\omega(n \log n)$ steps (e.g., $\Omega(n \log^2 n)$ or $n^{1 + \varepsilon}$ for some $\varepsilon > 0$) to explore from some start vertex, or does every such temporal graph admit an exploration in $O(n \log n)$ steps?

> The best known lower bound for snapshots that are paths is $\Omega(n\log n)$ [ 13 , 1 ] , and we do not know whether it can be improved.

*In Lean:* In Lean 4 / Mathlib, define a predicate `IsPathGraph (G : SimpleGraph V)` specifying that `G` is a connected graph where two vertices have degree 1 and all others have degree 2. Define a path temporal graph as `G : ℕ → SimpleGraph V` where each `G t` satisfies `IsPathGraph (G t)`. Define exploration time as the minimum length of a valid temporal walk visiting all vertices. For small fixed `n`, worst-case exploration time over all sequences of path snapshots can be bounded or analyzed via search.

*Nodes:* `temporal_connected_explore_sq` (partial), `temporal_path_snapshots_explore_n_log_n` (statement), `temporal_path_four_requires_six` (partial), `temporal_path_twelve_one_frame_target_trap` (partial), `temporal_path_five_requires_nine` (partial), `temporal_path_many_targets_one_frame_trap` (partial)

### OP-173 · KNRS homomorphism density conjecture for distance-hereditary graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.13820, Theorem 1.2; the paper does not ask it — *Counting cographs in locally dense graphs*

Let $F$ be a finite distance-hereditary graph (a connected graph in which every induced path between any two vertices is a shortest path, or equivalently any graph generated from a single vertex by repeatedly adding pendant vertices, true twins, or false twins). Is $F$ a KNRS graph? That is, for every $d \in (0, 1]$ and every $\varepsilon > 0$, does there exist $\rho > 0$ such that every sufficiently large $(\rho, d)$-dense graph $G$ satisfies $q(F, G) \ge d^{e(F)} - \varepsilon$?

*Why:* Theorem 1.2 proves that every cograph is KNRS, using the fact that cographs are generated from a single vertex by disjoint unions (false twins) and joins (true twins). Distance-hereditary graphs strictly generalize cographs by allowing one additional operation: attaching a pendant vertex (leaf) to an existing vertex. Since trees are known to be KNRS and cographs are now KNRS, distance-hereditary graphs represent the most natural common generalization whose KNRS status is left open.

*In Lean:* Distance-hereditary graphs can be characterized in Lean either via isometric induced paths (for any two vertices u, v, every induced path between u and v has the same length) or inductively via single-vertex graphs closed under adding leaves, false twins, and true twins. The property `IsKNRS F` is defined as in the Kohayakawa-Nagle-Rödl-Schacht conjecture. The open question is `∀ (F : SimpleGraph α) [Fintype α], IsDistanceHereditary F → IsKNRS F`.

*Nodes:* `knrs_conjecture_distance_hereditary` (statement), `cograph_is_knrs` (partial), `tree_is_distance_hereditary` (partial), `cograph_is_distance_hereditary` (partial)

### OP-175 · Spectral Wegner equality for graphs with spectral radius up to 3/sqrt(2)

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.13852, Sec. 6, after Theorem 6.4 — *Clique and chromatic numbers of graph powers: spectral bounds and anticodes*

Let $k \ge 1$ be an integer and $r \in [1, 3/\sqrt{2}]$. Let $\omega_\lambda(k, r) = \max \{\omega(G^k) \mid \lambda_1(G) \le r\}$ and $\chi_\lambda(k, r) = \max \{\chi(G^k) \mid \lambda_1(G) \le r\}$, where the maximum is taken over all finite simple graphs $G$ with spectral radius $\lambda_1(G) \le r$. Does $\omega_\lambda(k, r) = \chi_\lambda(k, r)$ hold for all $k \ge 1$ and all $r \in [1, 3/\sqrt{2}]$?

> The next natural step is to prove Conjecture 6.2 for $r\leq 3/\sqrt{2}$ and $k\geq 1$ . We can prove this for small values of $k$ , but proving it for all $k$ remains challenging as the classification includes graphs whose powers are difficult to analyze. We leave this problem for interested readers.

*In Lean:* Formalizable in Lean using `SimpleGraph.cliqueNum` and `SimpleGraph.chromaticNumber` applied to $G^k$, with `SimpleGraph.adjMatrix` eigenvalues bounded by $3/\sqrt{2}$. The known classification by Woo and Neumaier restricts $G$ to explicit graph families (trees, cycles, and small exceptions), reducing the problem to analysis of powers within these classes.

*Nodes:* `spectral_wegner_equality_spectral_radius_le_three_div_sqrt_two` (statement), `spectral_extremal_clique_num_le_chromatic_number` (partial), `spectral_wegner_equality_spectral_radius_le_sqrt_two_add_sqrt_five` (partial), `spectral_wegner_equality_k_one_le_three_div_sqrt_two` (partial), `spectral_wegner_equality_k_two_le_three_div_sqrt_two` (partial)

### OP-292 · Tightness of the cop number bound ceil((k-1)/2) for (P_k, claw)-free graphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.20129, Sec. 4 — *Cop number of $P_k$-free graphs without a claw or a fork*

Let $k \ge 7$ be an integer. Is the upper bound $c(G) \le \lceil \frac{k-1}{2} \rceil$ on the cop number of connected $(P_k, K_{1,3})$-free graphs tight? That is, for each $k \ge 7$, does there exist a connected $(P_k, K_{1,3})$-free graph $G$ with $c(G) = \lceil \frac{k-1}{2} \rceil$, or can the bound be improved to $c(G) \le \lceil \frac{k-1}{2} \rceil - 1$? In particular, for $k = 7$, does every connected $(P_7, K_{1,3})$-free graph have cop number at most $2$?

> So it would be interesting to determine whether this bound can be improved for $k>5$ .

*In Lean:* Stated in Lean using Mathlib's `SimpleGraph`. A predicate `IsPkFree (G : SimpleGraph V) (k : ℕ)` asserts no induced subgraph isomorphic to a path on k vertices, and `IsClawFree` asserts no induced subgraph isomorphic to K_{1,3}. The cop number `c(G)` is defined via the two-player pursuit-evasion game on `SimpleGraph V`. For any fixed finite graph G, whether `c(G) ≤ 2` is decidable by minimax computation on the finite state graph.

*Nodes:* `op_292_cop_number_p7_claw_free` (statement), `op_292_cop_number_p6_claw_free` (partial)

### OP-297 · Minimum order of a vertex-transitive completion of a connected oriented graph

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.18600, Question 4.2 — *Saturation and semisaturation of oriented graphs*

Given a finite connected oriented graph G on k vertices, how small can a vertex-transitive oriented graph H containing G as a subgraph be, as a function of k? In particular, does there exist a polynomial (or single-exponential) upper bound on the minimum number of vertices of such a vertex-transitive graph H in terms of k?

> It might be tempting to think about Lemma 3.13 in the opposite direction. We take any connected graph, and we want to complete it into a vertex-transitive graph. The main question that arises is: how small (in terms of the number of vertices) can such a vertex-transitive graph be?

*Why:* Lemma 3.13 shows that if a connected graph can be embedded into a vertex-transitive graph of sufficiently small size, its saturation function is Theta(n). Reversing this raises the natural extremal question of how small a vertex-transitive host graph containing a given connected oriented graph can be.

*In Lean:* Let G be a finite connected oriented graph with k vertices. Define a vertex-transitive oriented graph H as an oriented graph whose automorphism group acts transitively on V(H). An oriented graph H contains G as an induced (or spanning/general) subgraph. The question asks for bounds on min { |V(H)| : H is vertex-transitive and G is a subgraph of H } in terms of |V(G)|. In Lean, this can be stated using group actions of Aut(H) on V(H) and subgraph embeddings.

*Nodes:* `digraph_subgraph_fintype_card_le` (partial)

### OP-300 · Leap groups of prism graphs and hypercube graphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.18463, Question 5.4 — *The group generated by a graph's derangements*

For each integer $n \ge 3$, determine the leap group $\Lambda_1(P_1 \square C_n)$ of the prism graph $P_1 \square C_n$ (the Cartesian product of the path $P_1 = K_2$ and the $n$-cycle $C_n$). Similarly, for each integer $n \ge 1$, determine the leap group $\Lambda_1(Q_n)$ of the hypercube graph $Q_n = K_2^{\square n}$. In particular, what are their group isomorphism types and their actions on the vertex sets?

> What are the leap groups of the prism graphs $P_{1}\square C_{n}$ ? What are the leap groups of the hypercube graphs $P_{1}^{\square n}$ ?

*In Lean:* Using Mathlib's `SimpleGraph` and graph Cartesian product (`SimpleGraph.boxProd`), define $P_1 \square C_n$ on vertex set `Fin 2 × Fin n` and the hypercube $Q_n$ on `Fin n → Bool`. Define `leapGroup G` as `Subgroup.closure {h : Equiv.Perm V | ∀ v, G.Adj v (h v)}`. For small values of $n$ (e.g., $n = 3, 4, 5$), the leap groups and their orders can be computed and verified by `decide` on finite permutation group representations.

*Nodes:* `op_300_leap_group_prism_and_hypercube` (statement), `op_300_prism_three_leap_group_eq_top` (partial), `op_300_hypercube_one_leap_group_card` (partial), `op_300_hypercube_two_leap_group_card` (partial)

### OP-444 · Exact minimum average order of connected induced subgraphs for graphs with a cut vertex but no cut edge

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.27553, Sec. 5, open question — *A proof of Vince's conjecture on the average order of connected induced subgraphs*

For each integer $n \ge 7$, what is the exact minimum of $A(G)$ among all connected simple graphs $G$ of order $n$ with minimum degree $\delta(G) \ge 3$ that have a cut vertex but no cut edge, and which graphs attain this minimum?

> For each $n\geq 7$ , what is the minimum of $A(G)$ among connected simple graphs of order $n$ with $\delta(G)\geq 3$ that have a cut vertex but no cut edge, and which graphs attain it?

*Why:* Theorem 1.3(i) proves that A(G) >= n/2 + 7/78 for all such graphs, with equality attained only at n = 7 by G_c (two copies of K_4 identified at a vertex). For fixed n > 7, the exact minimum and the extremal graphs remain open.

*In Lean:* Let `V` be a finite type of cardinality `n ≥ 7`. Consider the finite subtype of connected `SimpleGraph V` with minimum degree at least 3 that possess a cut vertex but no cut edge. Define `A(G)` as the ratio `S(G) / N(G)`. Finding the minimum and the attaining graphs for fixed small `n` (e.g. `n = 7, 8, 9`) is decidable by exhaustive search over isomorphism classes of graphs.

*Nodes:* `simple_graph_avg_connected_induced_order` (definition), `simple_graph_clique_four_glued_clique` (definition), `simple_graph_avg_connected_induced_order_clique_four_glued_clique` (partial), `simple_graph_avg_connected_induced_order_min_cut_vertex_no_bridge` (statement), `simple_graph_avg_connected_induced_order_ge_half_add_of_cut_vertex_no_bridge` (partial)

### OP-160 · Diameter and finiteness of graphs whose powers are all well-covered

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.09300, Question 3.9 — *On graphs whose powers are well-covered*

Let $G$ be a finite simple connected graph such that for every positive integer $d \geq 1$, the power graph $G^d$ is well-covered (every maximal independent set of $G^d$ has the same cardinality). Is the diameter of $G$ at most 3? Furthermore, if $\operatorname{diam}(G) = 3$, are there only finitely many such graphs up to isomorphism that contain no true twins (pairs of adjacent vertices $u, v$ such that $N[u] = N[v]$)?

> Let $G$ be a simple connected graph such that $G^{d}$ is well-covered for all $d\geq 1$ . Is it true that $\operatorname{diam}(G)\leq 3$ ? Furthermore, if $\operatorname{diam}(G)=3$ , are there only finitely many such graphs without true twins?

*In Lean:* Given `G : SimpleGraph V` on `Fintype V`, define `power G d` with adjacency `u ≠ v ∧ G.dist u v ≤ d`. Define `IsWellCovered G` as `∀ s t : Set V, G.IsMaximal (G.IsAntichain (· ∈ ·) s) → G.IsMaximal (G.IsAntichain (· ∈ ·) t) → s.encard = t.encard`. Two vertices are true twins if `G.Adj u v ∧ G.closedNeighborSet u = G.closedNeighborSet v`. The question asks if `(∀ d ≥ 1, IsWellCovered (power G d)) → SimpleGraph.diameter G ≤ 3`, and if diameter 3 implies finiteness of isomorphism classes of twin-free graphs. Finite instances can be searched algorithmically.

*Nodes:* `forall_power_well_covered_diam_le_three_and_twin_free_bounded` (statement), `diam_le_three_of_forall_power_well_covered` (partial), `diam_le_one_of_forall_power_well_covered_of_degree_eq_one` (partial)

### OP-166 · Symmetry of the inversion number under tournament dijoins

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.13798, Conjecture 4.1 — *On the failure of additivity of inversion numbers for dijoins*

Let $D_1$ and $D_2$ be finite tournaments. For any tournament $D$, let $\operatorname{inv}(D)$ denote the inversion number of $D$, defined as the minimum number of subsets $X \subseteq V(D)$ whose successive inversions (reversing the direction of all directed edges with both endpoints in $X$) transform $D$ into an acyclic (transitive) tournament. Let $D_1 \to D_2$ denote the dijoin of $D_1$ and $D_2$, which is the tournament on vertex set $V(D_1) \sqcup V(D_2)$ with all directed edges of $D_1$, all directed edges of $D_2$, and all directed edges $u \to v$ for $u \in V(D_1)$ and $v \in V(D_2)$. Is it true that $\operatorname{inv}(D_1 \to D_2) = \operatorname{inv}(D_2 \to D_1)$ for all finite tournaments $D_1$ and $D_2$?

> Theorem 1.1 raises the related interesting question of whether the inversion number of a dijoin is symmetric, that is, whether $\operatorname{inv}(D_{1}\to D_{2})=\operatorname{inv}(D_{2}\to D_{1})$ holds for all tournaments $D_{1}$ and $D_{2}$ .

*In Lean:* In Lean, a tournament on a `Fintype` vertex type can be defined as an irreflexive, asymmetric relation `R : V → V → Prop` such that for all `u ≠ v`, `R u v ∨ R v u`. A subset inversion along `X : Finset V` reverses the orientation between all pairs in `X`. The inversion number `inv D` is the minimum `k` such that there exist subsets `X₁, ..., X_k` whose successive inversions make `D` acyclic. The dijoin `D₁ → D₂` on `V₁ ⊕ V₂` preserves edges within `V₁` and `V₂` and directs all cross-edges from `V₁` to `V₂`. The symmetry question `inv (D₁ → D₂) = inv (D₂ → D₁)` can be stated directly. For small orders (e.g. |V₁| + |V₂| ≤ 7), the question is decidable by exhaustive search (`decide`).

*Nodes:* `tournament_dijoin_inversion_number_symm` (statement), `tournament_dijoin_inversion_number_le_add` (partial), `tournament_dijoin_inversion_number_le_symm_add_two` (partial), `tournament_inversion_number_le_dijoin` (partial), `tournament_dijoin_inversion_number_symm_of_is_acyclic_left` (partial), `tournament_dijoin_swap_inversion_number_eq_reverse` (partial)

### OP-217 · Higher-order star-forming and independence equality for chain graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.03785, Conjecture 6.4 — *Upper $k$-Star-Forming Sets, $k$-Independence, and Upper Domination*

Let $G = (A, B; E)$ be a finite simple chain graph (that is, a bipartite graph whose neighborhoods of vertices in $A$ are totally ordered by inclusion, or equivalently an induced $2K_2$-free bipartite graph). For an integer $k \ge 3$, let $\beta_k(G)$ be the maximum cardinality of a $k$-independent vertex set in $G$ (a vertex set $I$ such that every vertex in $I$ has fewer than $k$ neighbors in $I$). Let $SF_k(G)$ be the maximum cardinality of a minimal $k$-star-forming set in $G$, where a set $S \subseteq V(G)$ is $k$-star-forming if for every $v \notin S$, $v$ is contained in a copy of $K_{1,k}$ in $G[S \cup \{v\}]$ (equivalently, $|N(v) \cap S| \ge k$ or there exists $u \in N(v) \cap S$ with $|N(u) \cap S| \ge k-1$), and minimal if no proper subset is $k$-star-forming. Does the equality $\beta_k(G) = SF_k(G)$ hold for every chain graph $G$ and every integer $k \ge 3$?

> The natural higher-order question remains open. Conjecture 6.4(Higher-order chain graphs).For every chain graph G and every integer k≥3, βk(G) =SF k(G).

*In Lean:* In Lean 4, a graph is represented by `SimpleGraph V` with `[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`. A chain graph is a bipartite graph (using `G.IsBipartiteWith A B`) whose vertices in $A$ have neighborhoods linearly ordered by inclusion: `∀ a₁ a₂ ∈ A, G.neighborSet a₁ ⊆ G.neighborSet a₂ ∨ G.neighborSet a₂ ⊆ G.neighborSet a₁`. A set $I \subseteq V$ is $k$-independent if `∀ v ∈ I, (G.neighborFinset v ∩ I.toFinset).card < k`; $\beta_k(G)$ is the maximum cardinality of such sets. A set $S \subseteq V$ is $k$-star-forming if `∀ v ∉ S, (G.neighborFinset v ∩ S.toFinset).card ≥ k ∨ ∃ u ∈ G.neighborFinset v ∩ S.toFinset, (G.neighborFinset u ∩ S.toFinset).card ≥ k - 1`. $S$ is minimal if no proper subset is $k$-star-forming, and $SF_k(G)$ is the maximum cardinality of a minimal $k$-star-forming set. For any concrete finite graph and integer $k$, both $\beta_k$ and $SF_k$ can be evaluated by `decide` on a computable mirror.

*Nodes:* `chain_graph_k_independence_number_eq_upper_k_star_forming_number` (statement)

### OP-384 · Asymptotic multi-label radio number of paths

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.25863, Conjecture 1 — *On Multi-label radio Labelings of Graphs*

For any integers $k \ge 1$ and $m \ge 1$, does there exist an integer $n_0$ such that for every $n \ge n_0$, the $(m,k)$-radio number of the path graph $P_n$ of order $n$ satisfies $\lambda_k^m(P_n) = \lceil (k+1)^2 / 2 \rceil m - 1$?

> For any $k,m\geq 1$ , there exists an integer $n_{0}$ such that for any $n\geq n_{0}$ ,    $\lambda_{k}^{m}(P_{n})=\left\lceil\frac{(k+1)^{2}}{2}\right\rceil m-1.$

*Why:* Proved for k=1, k=2, and upper bound proved for k=3. Conjectured for all k and m for sufficiently large paths.

*In Lean:* Defined via Mathlib's `SimpleGraph.dist` on `pathGraph n`. An `(m,k)`-radio labeling is `f : Fin n → Finset ℕ` with `card = m` such that for all `x y` and `cx ∈ f x`, `cy ∈ f y` with `(x, cx) ≠ (y, cy)`, `|cx - cy| ≥ k + 1 - dist x y`. The span is the minimum `s` such that `⋃ x, f x ⊆ Finset.range (s + 1)`. Small instances for fixed `k, m, n` are decidable by finite search.

*Nodes:* `simple_graph_multi_radio_number_path_eventually` (statement), `simple_graph_multi_radio_number_path_le_eight_mul` (partial), `simple_graph_multi_radio_number_path_three_of_le` (partial), `simple_graph_multi_radio_number_path_three_lt` (partial), `simple_graph_multi_radio_number_path_three_one_of_le` (partial), `simple_graph_path_radio_three_four_mul_add_three_extremal_unique` (partial)

### OP-422 · Binding number bound of 3 for K5-free graphs

- **topic** graphs · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.28536, Sec. 1, paragraph before Thm 1.3 — *A sharp bound on the binding number of $K_k$-free graphs and the Brandt conjecture*

Does every finite nonempty K_5-free simple graph G satisfy bind(G) <= 3, where bind(G) is the minimum of |N_G(S)| / |S| over all nonempty subsets S of V(G) whose neighborhood N_G(S) is not the entire vertex set?

> For $k\geq 5$ , this improved general estimate still leaves a gap above $k-2$ .

*Why:* The authors confirm Brandt's conjecture for all clique orders k >= 6, showing bind(G) <= k-2. A 2009 paper showed that the bound fails for k=4 (where binding numbers can exceed 2.18), but for k=5 the bound k-2 = 3 remains unproven; existing methods give an upper bound strictly larger than 3.

*In Lean:* Given `G : SimpleGraph V` on `[Fintype V] [DecidableEq V]`, `G.CliqueFree 5` means there is no 5-clique in `G`. The binding number `bind(G)` is defined as the minimum over nonempty subsets `S : Finset V` with `G.neighborFinset S ≠ Finset.univ` of `(G.neighborFinset S).card / S.card : ℚ`. The conjecture asks whether `bind(G) ≤ 3` for all such non-empty graphs. For small orders n, this property is decidable by exhaustive finite search.

*Nodes:* `simple_graph_binding_number` (definition), `simple_graph_binding_number_le_three_of_clique_free_five` (statement), `simple_graph_binding_number_le_of_clique_free` (partial), `simple_graph_binding_number_complete_four_partite` (partial)

### OP-334 · Exact edge-connectivity threshold $c(n)$ for positive Lin-Lu-Yau curvature, general $n$

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.10559, follow-up to OP-165 (after Theorem 1.4); the paper does not ask it

For each integer $n \ge 3$, let $c(n)$ be the smallest integer $k$ such that every connected simple graph $G$ on $n$ vertices with edge-connectivity $\kappa'(G) \ge k$ has $\kappa_{LLY}(x, y) > 0$ on every edge $xy$. The paper gives $c(n) \le \lceil 2n/3 - 1 \rceil$ for all $n$, with equality when $2n/3$ is an even integer $\ge 6$; but $c(3) = 0$ and $c(5) = 2$ lie below that bound. Determine $c(n)$ for the remaining $n$. In particular, is $c(n) = \lceil 2n/3 - 1 \rceil$ for all sufficiently large $n$?

*Why:* OP-165 asked whether c(n) = ceil(2n/3 - 1) for all n >= 3; Lean refutes it (c(3) = 0, and c(5) = 2 against 3). Theorem 1.3 (edge-connectivity >= 2n/3 - 1 suffices) is proved in Lean; Theorem 1.4 shows sharpness only when 2n/3 is an even integer >= 6. So the exact threshold is known only on that arithmetic progression, and small n behave differently. The next steps are c(4), c(6), c(7), c(8) by finite search, then lower-bound constructions for n not covered by Theorem 1.4.

*In Lean:* Reuse lly_positive_edge_connectivity_threshold (n : ℕ) : ℕ (an sInf over k) with graph_edge_connectivity and graph_lly_curvature. Single values c(n) = m need an upper bound (every graph with edge-connectivity >= m has positive curvature, e.g. via lly_curvature_pos_of_edge_connectivity_ge or a finite check) and a lower bound (one graph with edge-connectivity m - 1 and a non-positive edge). The asymptotic question is ∃ N, ∀ n ≥ N, c n = ⌈2n/3 - 1⌉₊.

*Nodes:* `lly_positive_edge_connectivity_threshold` (definition), `lly_curvature_pos_of_edge_connectivity_ge` (partial), `lly_positive_edge_connectivity_threshold_three` (partial), `lly_positive_edge_connectivity_threshold_five` (partial)

### OP-207 · Tuza's conjecture on triangle packing and covering

- **topic** graphs · **origin** stated · **tractability** 1/5 · **interest** 5/5
- **source** arXiv:2610.15539, Conjecture 1.1 — *Tuza's Conjecture under an Edge-Count Condition*

For every finite simple graph $G = (V, E)$, does the minimum cardinality $\tau(G)$ of a set of edges meeting every triangle satisfy $\tau(G) \le 2\nu(G)$, where $\nu(G)$ denotes the maximum number of pairwise edge-disjoint triangles in $G$?

> The conjecture remains open in general; the best known universal bounds are due to Haxell [ 7 ] , Yi [ 17 ] , and Wang [ 16 ] , who proved respectively the coefficients $66/23$ , $63/22$ , and $165/59$ .

*In Lean:* Using Mathlib's `SimpleGraph` on a finite vertex type `V`, a triangle is a 3-clique (`s ∈ G.cliqueFinset 3`). A triangle packing is a finset of 3-cliques whose corresponding edge pairs are pairwise disjoint, and `nu G` is the maximum cardinality of a triangle packing. A triangle cover is a subset `C ⊆ G.edgeFinset` such that `(G.deleteEdges C).CliqueFree 3`, and `tau G` is the minimum cardinality of such a cover. Tuza's conjecture asserts `∀ (G : SimpleGraph V) [DecidableRel G.Adj], tau G ≤ 2 * nu G`. For any fixed finite graph, the inequality is decidable by exhaustive search.

*Nodes:* `simple_graph_triangle_cover_number_le_two_mul_packing_number` (statement), `simple_graph_triangle_cover_number_le_three_mul_packing_number` (partial), `simple_graph_triangle_cover_number_le_two_mul_packing_number_of_max_degree_le_ten` (partial)

### OP-90 · Undirected Multiple-Unicast Coding Advantage over the Binary Field

- **topic** information · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.10108, Sec. 4; the paper does not ask it — *The Multiple Unicast Conjecture is False*

Does there exist an undirected graph $G = (V, E)$ with edge capacities $c \colon E \to \mathbb{R}_{>0}$ and source-sink pairs $(s_1, t_1), \ldots, (s_k, t_k)$ such that the throughput achievable by deterministic linear network coding over the binary field $\mathbb{F}_2$ strictly exceeds the maximum common rate supported by fractional multicommodity flow?

*Why:* The paper refutes the undirected multiple-unicast conjecture by constructing an explicit linear network code over the field with 9 elements on a 182-vertex graph derived from PG(2,9), achieving common throughput 1 where fractional multicommodity flow cannot exceed 147/157. The construction crucially uses the projective geometry of PG(2,9) and degree-4 polynomials over F_9. The paper leaves untouched whether any coding advantage over multicommodity flow is possible using linear (or non-linear) network codes over the binary field F_2.

*In Lean:* In Lean 4 with Mathlib, an undirected capacitated graph can be represented via `SimpleGraph V` equipped with edge capacities `c : Sym2 V → ℝ≥0`. Multicommodity flow throughput can be formalized as the value of a linear program with non-negativity and capacity constraints and flow conservation at non-terminal vertices. A linear network code over `ZMod 2` can be represented as an oriented transmission schedule with local linear encoding maps over `ZMod 2`. For fixed finite graphs, multicommodity flow rate is decidable/computable via rational linear programming, and the existence of a linear code over `ZMod 2` with bounded delay is decidable by exhaustive finite search or SAT encoding.

*Nodes:* `flow_supports_rate_zero` (partial), `flow_supports_rate_mono` (partial), `undirected_binary_linear_unicast_advantage` (statement), `linear_code_supports_rate_mono` (partial)

### OP-491 · Exact length threshold for q-ary codes with distances 2 and 4 for large alphabets

- **topic** information · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.30613, Remark 6.1 — *Asymptotically Sharp Length Thresholds for \texorpdfstring{$q$}{q}-ary Codes with Distances \texorpdfstring{$2$}{2} and \texorpdfstring{$4$}{4}*

Let $q \ge 26$ be an integer, and let $\Sigma$ be an alphabet of cardinality $q$. For integers $n \ge 1$, let $A_q(n, \{2,4\})$ be the maximum cardinality of a subset $\mathcal{C} \subseteq \Sigma^n$ such that every two distinct codewords in $\mathcal{C}$ have Hamming distance in $\{2, 4\}$. Let $N_*(q)$ be the smallest integer such that $A_q(n, \{2,4\}) = 1 + \binom{n}{2}$ for all integers $n \ge N_*(q)$. It is known that $2q - 1 \le N_*(q) \le 2q + 1$. For each integer $q \ge 26$, which of the three integers $2q - 1$, $2q$, or $2q + 1$ is equal to $N_*(q)$?

> It establishes the least eventual length threshold within an additive error of two for  $q\geq 26$ , without determining which of the three integers  $2q-1,2q,2q+1$ is the exact threshold.

*Why:* The paper bounds the eventual length threshold N_*(q) between 2q - 1 and 2q + 1 for q >= 26, leaving open which of the three integers is the exact threshold.

*In Lean:* In Lean 4, using Mathlib's `hammingDist` on `Fin n → Fin q`, define `isTwoFourCode (C : Set (Fin n → Fin q)) : Prop := ∀ x y ∈ C, x ≠ y → hammingDist x y = 2 ∨ hammingDist x y = 4`. Define `A_q (q n : ℕ) : ℕ := sSup { s.card | (s : Finset (Fin n → Fin q)) ∧ isTwoFourCode (s : Set (Fin n → Fin q)) }`. Define `N_star (q : ℕ) : ℕ := sInf { N : ℕ | ∀ n ≥ N, A_q q n = 1 + Nat.choose n 2 }`. The problem asks to determine whether `N_star q` equals `2*q - 1`, `2*q`, or `2*q + 1` for $q \ge 26$. For any fixed small $q \ge 26$, deciding whether $A_q(2q-1, \{2,4\}) = 1 + \binom{2q-1}{2}$ is an instance of maximum clique on the distance graph on $q^{2q-1}$ vertices.

*Nodes:* `op_491_threshold_ge` (partial), `op_491_threshold_le` (partial), `op_491_threshold_mem_three` (partial), `op_491_exact_threshold` (statement), `op_491_eventual_threshold_le_of_stabilizes` (partial), `op_491_threshold_gt_of_ne` (partial)

### OP-486 · Maximum number of vertices of a polygon with semidefinite rank at most four

- **topic** integer_programming · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.04498, Sec. 8, P3 — *Rank-sensitive vertex bounds for semidefinite lifts*

Let V₂(4) denote the maximum number of vertices of a convex polygon in the plane admitting a real positive semidefinite slack factorization of size at most 4. Is V₂(4) = 8? That is, can a convex polygon with real positive semidefinite rank at most 4 have more than 8 vertices (leaving 9, 10, 11, or 12 vertices to exclude)?

> Can a polygon of PSD rank four have more than eight vertices? Theorem 7.1 supplies a family attaining eight. Theorem 1.2 leaves only nine through twelve vertices to exclude.

*In Lean:* A polygon is a 2-dimensional bounded polytope in ℝ². Its positive semidefinite extension complexity xc_PSD(P), or the positive semidefinite rank rank_psd(S_P) of its slack matrix S_P, is the minimal size r of PSD matrices A_i, B_v ∈ 𝕊₊ʳ such that (S_P)_{i,v} = tr(A_i B_v). The problem asks whether every polygon with xc_PSD(P) ≤ 4 has at most 8 vertices (i.e., whether V₂(4) = 8). In Lean 4, this can be formulated via `Matrix.PosSemidef` and `Matrix.trace` on real matrices. For each N ∈ {9, 10, 11, 12}, the non-existence of a size-4 PSD factorization of any convex N-gon is a problem in real algebraic geometry / semidefinite programming relaxations.

*Nodes:* `polygon_psd_rank_four_max_vertices_eq_eight` (statement), `polygon_psd_rank_four_max_vertices_le_twelve` (partial), `polygon_psd_rank_four_attains_eight` (partial), `polygon_nine_gon_not_psd_factorization_four` (partial), `polygon_v2_four_eq_eight` (statement), `polygon_v2_four_ge_eight` (partial), `polygon_v2_four_eq_eight_iff_no_larger` (partial), `polygon_nine_not_mem_psd_vertex_count_four` (partial)

### OP-487 · Semidefinite extension complexity of the five-dimensional permutahedron

- **topic** integer_programming · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.04498, Sec. 8, after P5 — *Rank-sensitive vertex bounds for semidefinite lifts*

Let Π₅ ⊂ ℝ⁵ be the 4-dimensional permutahedron on 5 elements, defined as the convex hull of the 120 permutation vectors of (1, 2, 3, 4, 5). Does the positive semidefinite extension complexity satisfy xc_PSD(Π₅) ≥ 7? Equivalently, does the slack matrix of Π₅ admit no real positive semidefinite factorization of size 6?

> A finite target for P1 is $\operatorname{xc}_{\mathrm{PSD}}(\Pi_{5})\geq 7$ . Excluding size-six factorizations would, by the face $\Pi_{5}\subset\Pi_{n}$ , give  $\operatorname{xc}_{\mathrm{PSD}}(\Pi_{n})\geq n+2$ for every $n\geq 5$ , extending the range currently obtained from vertex counting.

*In Lean:* The permutahedron Π₅ ⊂ ℝ⁵ is the convex hull of the 120 permutations of (1, 2, 3, 4, 5). Its slack matrix S has dimension 30 × 120 with entries S_{F, σ} = (∑_{i ∈ F} i) - (∑_{j ∈ I_F} σ(j)) for facet subsets I_F ⊂ {1..5}. The problem asks whether rank_psd(S) ≥ 7. In Lean 4, Π₅ can be defined explicitly using Mathlib's `Equiv.Perm` and `convexHull ℝ`. Proving that no size-6 positive semidefinite factorization exists is a concrete optimization question that could be certifiable via sum-of-squares / dual certificates.

*Nodes:* `permutahedron_five_xc_psd_ge_seven` (statement), `permutahedron_five_not_psd_factorization_six_of_rank_ge_seven` (partial), `permutahedron_five_xc_psd_ge_six` (partial)

### OP-43 · The Shield-Core conjecture for stable marriage

- **topic** matching_markets · **origin** stated · **tractability** 2/5 · **interest** 3/5
- **source** arXiv:2609.17418, Sec. 1.1 (Shield-Core conjecture); Sec. 7.1 and Sec. 8 (the upper bound on beta(C_n) is left open) — *A Quadratic Lower Bound for the Shield Number of the Stable Marriage Problem: Rearrangement, Extremal Construction, and Biclique Realizability*

Consider the stable marriage problem with n men and n women and strict, complete preference lists. For a preference profile S let beta(S) be the largest number of blocking pairs of a complete matching of S, and let the shield number sigma(n) be the minimum of beta(S) over all such profiles. The cyclic Hollow-Shell profile C_n has man g rank woman h at position ((h - g) mod n) + 1 and woman h rank man g at position n - ((h - g) mod n). Is sigma(n) = beta(C_n) = floor((n - 1)^2 / 4) for every n? Equivalently: (a) every complete matching of C_n has at most floor((n - 1)^2 / 4) blocking pairs, and (b) every profile has a complete matching with at least floor((n - 1)^2 / 4) blocking pairs.

> The Shield-Core equality σ(n) = β(Cn) = ⌊(n − 1)^2/4⌋ remains a motivating question, but this article makes no general claim resolving it

*Why:* The paper proves sigma(n) >= ceil(n(n - 2)/6) by a rearrangement argument and constructs a matching of C_n with exactly floor((n - 1)^2/4) blocking pairs (Theorem 5.3). It explicitly does not claim the upper bound beta(C_n) <= floor((n - 1)^2/4) or the exact equality; a related Hall-type biclique property is verified exhaustively for n <= 4.

*Nodes:* `hollow_shell_blocking_pairs_ncard_le` (partial)

### OP-50 · Are the RAT-degree bounds 3 and 5 for deferred acceptance tight?

- **topic** matching_markets · **origin** stated · **tractability** 3/5 · **interest** 2/5
- **source** arXiv:2502.18805, Sec. 8.1 (before Lemma 8.5 and Theorem 8.6) — *It’s Not All Black and White: Degree of Truthfulness for Risk-Avoiding Agents*

In a mechanism with agent set N, a manipulation by agent a_i is safe given known agents K and their preferences if it is weakly better than truth for every preference profile of the unknown agents, and profitable if it is strictly better for some. The RAT-degree is the least k such that some agent, for some k-set of known agents and some preferences of theirs, has a safe and profitable manipulation (n if none). For men-proposing deferred acceptance, with women as potential manipulators, the source shows RAT-degree at most 3 when truncation is allowed and at most 5 when only complete rankings may be reported. Are these bounds tight, i.e. is the RAT-degree exactly 3 with truncation and exactly 5 without truncation?

> We conjecture that the numbers 3 and 5 are tight, but currently have only a weaker lower bound of 1

*Why:* Lemmas 8.2 and 8.3 give safe profitable manipulations with 3 known agents (truncation) and 5 known agents (reordering only); Lemma 8.5 shows no agent has a safe manipulation with no knowledge, so the RAT-degree is at least 1.

*Nodes:* `da_three_by_three_three_known_safely_manipulable` (partial)

### OP-54 · Sybil-proof, ex-post safe procurement without winner-take-all equilibria

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2603.27779, Sec. 6 (Conclusion) — *Beyond Winner-Take-All Procurement Auctions*

A buyer procures one unit of divisible work from agents with private linear costs c_i; a mechanism maps bids (an agent may submit several bids under different identities) to allocations x_i and payments p_i, with utility p_i - c_i x_i. It is Sybil-proof if every multi-bid strategy is weakly dominated by a single-bid strategy, and ex-post safe if each agent has a bidding strategy guaranteeing nonnegative utility against all others' bids and positive utility against some. Is there a procurement mechanism that is Sybil-proof and ex-post safe and whose pure Nash equilibria (under complete information) are not winner-take-all, i.e. give work to at least two agents?

> As such, the immediate domain for future theoretical work is proving the existence or non-existence of a procurement mechanism that is Sybil-proof, and ex-post safe with non-winner-take-all equilibria.

*Why:* In the source, the DSIC proportional mechanism is not Sybil-proof, Tullock contests are Sybil-proof but not ex-post safe, and the paid-as-bid mechanism is ex-post safe but not Sybil-proof.

*Nodes:* `exists_sybil_proof_ex_post_safe_non_winner_take_all_procurement` (partial), `stake_share_pne_exists_and_non_winner_take_all` (partial), `proportional_share_no_pne_of_safe_all_costs` (partial)

### OP-305 · Optimal approximation ratio of universally strategyproof mechanisms for max cost on general metric spaces

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.18006, Sec. 5 — *Truthful Two-Facility Location with Candidate Locations in Metric Spaces*

In the two-facility location problem with candidate locations on general metric spaces, what is the optimal approximation ratio of universally strategyproof mechanisms with respect to the max cost? In particular, does there exist a universally strategyproof mechanism achieving an approximation ratio strictly less than 19/5, or does the lower bound of 15/4 match the true optimum?

> The main remaining gaps for universally strategyproof mechanisms are therefore for the social cost on the line and the max cost on general metric spaces.

*Why:* On general metric spaces, the paper proves a lower bound of 15/4 = 3.75 and an upper bound of 19/5 = 3.8 for the approximation ratio of universally strategyproof mechanisms under the max cost, leaving a small gap between 3.75 and 3.8.

*In Lean:* In Lean, using Mathlib's MetricSpace, define the candidate two-facility location problem with max cost objective MC(c) = max_i cost_i(c). Universally strategyproof mechanisms are convex combinations of deterministic strategyproof mechanisms. The problem asks whether the infimum of approximation ratios over universally strategyproof mechanisms on general metric spaces is strictly below 19/5 (e.g. equal to 15/4).

*Nodes:* `two_facility_universal_expected_max_cost_nonneg` (partial), `two_facility_universal_max_cost_lower_bound_15_4` (partial), `two_facility_universal_max_cost_ratio_strictly_below_19_5` (statement), `two_facility_universal_max_cost_upper_bound_19_5` (partial)

### OP-65 · Are strategyproof surjective facility-location mechanisms under scaling effects dictatorships?

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 2/5
- **source** arXiv:2402.18908, Sec. 8 (Discussion) — *Facility Location Games with Scaling Effects*

One facility is placed at y in [0, 1]; agent i at x_i has cost d(x_i, y) q(y), where q is a continuous positive scaling function, so preferences need not be single-peaked. Are the deterministic mechanisms that are strategyproof and surjective (onto [0, 1]) under these preferences exactly the dictatorships?

> An open question is to characterize the deterministic mechanisms satisfying strategyproofness and surjectivity under these preferences, which we conjecture to be dictatorships.

*Why:* For single-peaked preferences, strategyproof anonymous rules are the phantom-median mechanisms; for unrestricted preferences, strategyproof surjective rules are dictatorial. The source shows preferences stay single-peaked iff q(y) - |q'(y)| >= 0 wherever q is differentiable (Theorem 4).

*Nodes:* `fse_dictatorship_conjecture_false` (partial), `fse_scaling_oblivious_dictatorship` (partial)

### OP-75 · NP-completeness of ReLU verification at width 3 on [0,1]

- **topic** np_completeness · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.06092, Remark 5.15 — *Fractal Gadgets for Neural Networks: The Complexity of the Narrow Regime*

Is the verification problem for feedforward ReLU neural networks of width 3 on the unit interval [0,1] NP-complete? Specifically, given a network N : [0,1] → ℝ with rational weights and biases having at most 3 neurons per hidden layer, is deciding whether there exists x ∈ [0,1] such that N(x) = 0 NP-hard, or is it solvable in polynomial time?

> Whether the lifting above can be carried out at width $3$ remains open. The difficulty is genuine: at width $3$ , there is no room to carry the fractal error $p_{1}$ through the clause stages, and using $p_{1}$ as the initial flag of the first clause stage (which preserves width $3$ ) breaks correctness on inputs whose $F_{\varepsilon}$ -orbit enters the repair region $J_{\varepsilon}$ from the side yielding digit- $2$ prefixes.

*Why:* The paper achieves NP-completeness on DD_{1,3}^{(n)} at width 3, but lifting the reduction to [0,1] requires width 4 to carry the fractal error register alongside the computation. The authors note that whether this lifting can be done at width 3 remains open.

*In Lean:* Formalizable by defining feedforward ReLU neural networks N : ℝ → ℝ with hidden layer width bounded by 3 and rational weights, and asking whether the language of networks satisfying ∃ x ∈ [0,1], N(x) = 0 is NP-complete under polynomial-time reductions from 3-SAT. Mathlib's topology and analysis libraries define piecewise affine functions and compact intervals [0,1].

*Nodes:* `relu_network_width4_lifting` (partial), `relu_network_eval_continuous` (partial), `relu_network_zero_of_ivt` (partial), `op_75_relu_width3_lifting` (partial)

### OP-284 · Optimal Deterministic Competitive Ratio for Paging with Deadlines on at Least Two Holes

- **topic** online_algorithms · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.18767, Sec. 4, after Theorem 4.3 — *Two Holes Make a Difference: Deterministic Paging with Delay and Deadlines*

Let $k \ge 2$ and $n \ge k+2$. In online paging with deadlines, each request $r$ for a page $v_r$ arrives at time $a_r$ with a deadline $d_r \ge a_r$, and must be served by having $v_r$ in cache at some time in $[a_r, d_r]$. The cost is the total number of page fetches into a cache of size $k$. The optimal deterministic competitive ratio is known to lie in $[k + 1/2, k + 1]$. What is the exact optimal deterministic competitive ratio for paging with deadlines on $n \ge k+2$ pages? In particular, for $k=2$ and $n=4$, is the optimal ratio $5/2$, $3$, or an intermediate value?

> Together with Theorem 1.3 , the deterministic competitive ratio of paging with deadlines on $n\geq k+2$ pages lies in $[k+\tfrac{1}{2},k+1]$ .

*In Lean:* Defined by restricting the delay model to step functions (deadlines), where requests must be covered before their deadline and cost only fetch operations. Strategies can be represented as online policies reacting to past requests and deadlines. For k=2, n=4, min-max games on finite state spaces of cache configurations and pending deadlines can be solved or verified algorithmically by `decide`.

*Nodes:* `deadline_paging_optimal_competitive_ratio_two_holes` (statement), `deadline_paging_upper_bound_k_plus_one` (partial), `deadline_paging_lower_bound_k_plus_half` (partial)

*Note:* not formalizable: OP-284 (from arXiv:2610.18767, Sec. 4) cannot be stated faithfully in Lean with what Mathlib and the current knowledge base provide.

1. **Defects in the existing knowledge-base foundation:**
The existing knowledge base defines online paging with deadlines via `DeadlineRequest`, `IsFeasibleSchedule`, `IsOnlineClairvoyantScheduleGen`, and `IsCompetitiveRatio`. However, this formulation has a fatal structural flaw: `IsFeasibleSchedule` defines a schedule as a map `sched : ℕ → Finset α` requiring `(sched t).card ≤ k` at each discrete time `t`. In `IsCompetitiveRatio`, the algorithm is required to produce a feasible schedule whenever an offline feasible schedule exists (`(∃ opt, IsFeasibleSchedule k C₀ opt reqs) → IsFeasibleSchedule k C₀ (Alg reqs) reqs`). 
As formally proven in the knowledge base via `not_deadline_paging_upper_bound_k_plus_one`, this condition is mathematically impossible for any online algorithm to satisfy: an offline schedule can anticipate future tight deadlines and prefetch earlier, while an online algorithm cannot look ahead, allowing an adversary to force the online algorithm into an unavoidable deadline violation at time t. Consequently, NO online algorithm satisfies `IsCompetitiveRatio` for *any* ratio ρ (which also caused `deadline_paging_lower_bound_k_plus_half` to hold only vacuously from a contradictory premise).

2. **What the paper's mathematical model actually requires:**
In arXiv:2610.18767 (Section 2, lines 281–284 and 331–336), paging with deadlines is continuous-time with step delay functions, and an algorithm is explicitly allowed to "alter its cache instantaneously at any time, and may go through multiple cache configurations at one instant of time," serving all requests on visited pages. Alternatively, as noted in the problem description, analyzing the exact ratio for k=2, n=4 requires formulating the problem as a min-max game on finite state spaces of cache configurations and pending deadlines (or work-function states).

3. **Missing foundational theory:**
Mathlib provides no theory of online algorithms, paging, competitive ratio, or discrete-event cache transition systems. Faithfully formalizing OP-284 requires a large foundational theory: either (a) a discrete-event or multi-configuration schedule model where an algorithm can transition through a finite sequence of cache states at each event/time step, or (b) an explicit finite-state game arena (cache configurations × pending requests × offline work-function cost profiles) with strategies, transition rules, and minimax value definitions. Neither foundation currently exists in Mathlib or the knowledge base.

### OP-184 · Tight Adaptivity Gap for Partially Adaptive Policies in Pandora's Problem with Deadlines

- **topic** online_algorithms · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.13775, Sec. 4 and Sec. 5; the paper does not ask it — *A $1/2$-Approximation for Pandora's Problem with Deadlines*

What is the tight worst-case approximation ratio $\sup \{ \alpha \in [0, 1] : \forall \mathcal{I}, \, \mathrm{OPT}_{\mathrm{PA}}(\mathcal{I}) \ge \alpha \, \mathrm{OPT}_{\mathrm{FA}}(\mathcal{I}) \}$ of partially adaptive policies against the fully adaptive optimum in Pandora's problem with deadlines under deferred-until-stopping commitment? In particular, is this ratio strictly greater than $1/2$?

*Why:* The paper establishes that a partially adaptive immediate-commitment policy achieves a 1/2-approximation, while no partially adaptive policy can exceed 0.778 against the fully adaptive optimum even under deferred-until-stopping commitment. It leaves open the exact worst-case approximation ratio for partially adaptive policies with deferred commitment: whether the 1/2 bound is tight even when partial adaptivity is granted deferred commitment, or whether the true ratio lies strictly between 1/2 and 0.778.

*In Lean:* Define the worst-case approximation ratio $\rho_{\mathrm{PA}} = \inf_{\mathcal{I}} \frac{\mathrm{OPT}_{\mathrm{PA}}(\mathcal{I})}{\mathrm{OPT}_{\mathrm{FA}}(\mathcal{I})}$ where both benchmark and policy operate under deferred-until-stopping commitment (or deferred-to-deadline commitment). The question asks for the exact value of $\rho_{\mathrm{PA}}$. By Theorem 1 and Theorem 3, $1/2 \le \rho_{\mathrm{PA}} \le 0.778$. Computing $\rho_{\mathrm{PA}}$ for two-point distributions with $k$ boxes is a finite-dimensional optimization problem that can be explored numerically.

*Nodes:* `op184_partially_adaptive_beyond_half` (statement), `op184_partially_adaptive_half_approximation` (partial), `op184_partially_adaptive_upper_bound` (partial), `single_box_valid_is_partially_adaptive` (partial)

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

*Nodes:* `slice_rank_floor_three` (partial), `gf8_oracle_t_count_le_23` (statement), `gf8_oracle_t_count_ge_24` (negation), `gf8_oracle_t_count_le_29` (partial), `gf8_oracle_t_count_ge_20` (partial), `gf8_oracle_min_t_count_ge_20` (partial), `gf8_oracle_min_t_count_le_29` (partial), `open_problem_gf8_oracle_t_count_negation` (negation)

### OP-159 · Existence of CSS codes with three logical qubits and quasi-transversal CCZ for block lengths 39 to 46

- **topic** quantum · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.09341, Sec. 5 — *Building codes with transversal CCZ using projective geometry and SAT solvers*

Does there exist an integer $n \in \{39, 40, 41, 42, 43, 44, 45, 46\}$ and a CSS quantum code of block length $n$ with $k=3$ logical qubits and $Z$-distance $d_Z \ge 3$, specified by an $X$-stabilizer generator matrix $S \in \mathbb{F}_2^{s \times n}$ and a logical $X$-operator matrix $K \in \mathbb{F}_2^{3 \times n}$, satisfying the nine Campbell–Howard conditions:
(K1) $\sum_{j=1}^n K_{i,j} \equiv 0 \pmod 2$ for all $1 \le i \le 3$;
(K2) $\sum_{j=1}^n K_{i,j} K_{i',j} \equiv 0 \pmod 2$ for all $1 \le i < i' \le 3$;
(K3) $\sum_{j=1}^n K_{1,j} K_{2,j} K_{3,j} \equiv 1 \pmod 2$;
(KS1) $\sum_{j=1}^n K_{i,j} S_{l,j} \equiv 0 \pmod 2$ for all $1 \le i \le 3, 1 \le l \le s$;
(KS2) $\sum_{j=1}^n K_{i,j} K_{i',j} S_{l,j} \equiv 0 \pmod 2$ for all $1 \le i < i' \le 3, 1 \le l \le s$;
(KS3) $\sum_{j=1}^n K_{i,j} S_{l,j} S_{l',j} \equiv 0 \pmod 2$ for all $1 \le i \le 3, 1 \le l < l' \le s$;
(S1) $\sum_{j=1}^n S_{l,j} \equiv 0 \pmod 2$ for all $1 \le l \le s$;
(S2) $\sum_{j=1}^n S_{l,j} S_{l',j} \equiv 0 \pmod 2$ for all $1 \le l < l' \le s$;
(S3) $\sum_{j=1}^n S_{l,j} S_{l',j} S_{l'',j} \equiv 0 \pmod 2$ for all $1 \le l < l' < l'' \le s$?

> The existence of CSS codes with three logical qubits, $d_{Z}\geq 3$ , and the nine CH conditions remains unresolved at lengths $39\leq n\leq 46$ .

*Why:* Theorem 4.5 proves that no CSS code with k = 3, d_Z >= 3 and quasi-transversal CCZ exists for n <= 38, while Jacinto et al. constructed a [[47,3,3]] code. The paper isolates the remaining gap 39 <= n <= 46 as open.

*In Lean:* Defined via binary linear codes and matrices over `ZMod 2`: parameters `n s : ℕ`, with `S : Matrix (Fin s) (Fin n) (ZMod 2)` and `K : Matrix (Fin 3) (Fin n) (ZMod 2)`. The distance condition `d_Z ≥ 3` is stated as `∀ v : Fin n → ZMod 2, S *ᵥ v = 0 → K *ᵥ v ≠ 0 → 3 ≤ (Finset.univ.filter (fun j => v j ≠ 0)).card`, or equivalently via the multiplicity-free column condition. The nine Campbell-Howard conditions are parity equations on coordinatewise products of rows of K and S. For each fixed length `n ∈ {39, ..., 46}`, rank bounds limit `s` to `{6, 7, 8}`, making the search space finite and decidable by SAT computation.

*Nodes:* `op_159_css_ccz_gap_39_to_46_exists` (statement), `op_159_css_ccz_not_exists_le_38` (partial), `op_159_css_ccz_stabilizer_rank_ge_six` (partial), `op_159_css_quasi_transversal_ccz_39_to_46_exists` (statement), `op_159_css_ccz_no_code_s_zero` (partial), `op_159_css_ccz_no_code_s_one` (partial)

### OP-3 · T-count of parallel CCZ gates in general Clifford+T with Hadamards

- **topic** quantum · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.01024, Abstract (line 11 / 45); the paper does not ask it — *Exact $T$-counts of Toffoli layers from an isotropy bound*

Let m ≥ 2 be an integer, and let U_m = ⨂_{j=1}^m CCZ_{3j-2, 3j-1, 3j} be the unitary operator on 3m qubits that acts as the three-qubit Controlled-Controlled-Z gate CCZ = diag(1, 1, 1, 1, 1, 1, 1, -1) on each disjoint triplet of qubits (3j-2, 3j-1, 3j). In a general Clifford+T quantum circuit with an arbitrary number a ≥ 0 of clean ancilla qubits (initialized and returned to |0⟩), where gates may be arbitrary single-qubit Hadamards H, phase gates S = diag(1, i), CNOT gates, and T = diag(1, e^{iπ/4}) gates: can U_m be implemented using strictly fewer than 6m + 1 gates of type T?

*Why:* The paper proves that every Hadamard-free Clifford+T circuit with clean ancillas implementing m disjoint CCZ gates requires at least 6m+1 T gates, which matches the Campbell-Howard construction. However, general Clifford+T circuits may place Hadamard gates freely between T gates. For m = 1, it is known that CCZ requires 7 T gates even with Hadamards, but for m ≥ 2 it is unknown whether intermediate Hadamard gates can reduce the T-count below 6m+1.

*In Lean:* Can be formalized using finite-dimensional complex Hilbert spaces (C^(2^n)) and unitary representations of the Clifford+T group. A Clifford+T circuit on n + a qubits is a word over the gate alphabet {H_i, S_i, CNOT_{i,j}, T_i}. The property that the circuit implements U_m with a clean ancillas means that for all state vectors |ψ⟩ in (C^2)^(⊗3m), the circuit maps |ψ⟩ ⊗ |0^a⟩ to (U_m |ψ⟩) ⊗ |0^a⟩. For fixed m and fixed ancilla bound, the existence of such a circuit with T-count k is decidable by exhaustive search or SMT encoding over the finite Clifford group modulo T-depth/count.

*Nodes:* `ccz_layer_parity_repr_card_ge` (partial), `ccz_layer_parity_repr_two` (partial), `ccz_layer_t_count_below_6m_plus_1_with_hadamards` (statement)

### OP-22 · Committee monotonicity versus EJR in approval-based committee voting

- **topic** social_choice · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2007.01795, Open problems chapter, Q2 (Committee monotonicity and proportionality) — *Multi-Winner Voting with Approval Preferences*

Let $N=\{1,\dots,n\}$ be voters and $C$ a finite set of $m$ candidates; voter $i$ approves a set $A_i\subseteq C$. For a committee size $k$, a group $G\subseteq N$ is $\ell$-cohesive if $|G|\ge \ell n/k$ and $|\bigcap_{i\in G}A_i|\ge \ell$. A committee $W\subseteq C$ with $|W|=k$ satisfies Extended Justified Representation (EJR) if for every $\ell\ge 1$ and every $\ell$-cohesive group $G$ there is $i\in G$ with $|A_i\cap W|\ge \ell$. Question: does every approval profile admit an ordering $c_1,c_2,\dots,c_m$ of all candidates such that for every $k\in\{1,\dots,m\}$ the prefix $\{c_1,\dots,c_k\}$ satisfies EJR for committee size $k$? (Equivalently: does there exist a resolute committee-monotonic approval-based committee rule satisfying EJR?)

*Why:* Committee monotonicity (W(k) ⊆ W(k+1)) is essential for ranking candidates/excellence lists. Sequential Phragmén is committee monotonic and satisfies the weaker PJR, while all known EJR rules (PAV, Method of Equal Shares) violate committee monotonicity. The survey states no impossibility is known and only partial answers exist: a positive answer is known for approval-based party-list elections ('Approval-Based Apportionment', arXiv:1911.08365). Because a resolute rule may be defined profile-by-profile, the question is exactly the per-profile chain-existence statement above, so a counterexample is a finite object that could be found by SAT search; a positive answer would require a new construction.

*In Lean:* Voters `Fin n`, candidates `Fin m`, `A : Fin n → Finset (Fin m)`. `cohesive A k ℓ G := ℓ * n ≤ G.card * k ∧ ℓ ≤ (G.inf' _ A).card` (intersection over G); `EJR A k W := W.card = k ∧ ∀ ℓ ≥ 1, ∀ G, cohesive A k ℓ G → ∃ i ∈ G, ℓ ≤ (A i ∩ W).card`. Open: `∀ n m (A : Fin n → Finset (Fin m)), 0 < n → ∃ σ : Fin m ≃ Fin m, ∀ k ≤ m, EJR A k ((Finset.univ.filter fun c => (σ c : ℕ) < k))`. Note: careful with `ℓ * n ≤ |G| * k` to avoid division.

*Nodes:* `ejr_committee_exists` (partial), `ejr_committee_monotone_chain_exists` (statement), `ejr_adjacent_committees_exists` (partial)

### OP-416 · Tightness of lower bound on metric distortion for rank score veto cores

- **topic** social_choice · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.26535, Section 5 — *Regularizing the Veto Core*

Let C be a set of m ≥ 3 candidates and let s = (s_1, ..., s_m) ∈ ℚ^m be a non-increasing scoring vector with s_1 = 1 and s_j ≥ 0 for all j. For any preference profile of n voters with strict rankings over C, let q^s(c) = (∑_{j=1}^m N_{c,j} s_j) / (n ||s||_1), where N_{c,j} is the number of voters ranking candidate c in position j. Let the (p^unif, q^s)-veto core be the set of candidates admitting a fractional perfect matching in their domination graph with voter weights 1/n and candidate weights q^s(c). Is the worst-case metric distortion of the (p^unif, q^s)-veto core across all preference profiles and all consistent pseudometrics always equal to 1 + 2(||s||_1 - s_m) whenever s_m > 0?

> We conjecture that this is also the case for the rank score veto core whenever $s_{m}>0$ —equivalently, that the lower bound of Theorem 3.1 is always tight.

*Why:* The paper proves that the worst-case distortion of the (p^unif, q^s)-veto core lies in [1 + 2(||s||_1 - s_m), 1 + 2||s||_1]. When s_m = 0, the bounds coincide; when s_m > 0, the authors conjecture the lower bound is the exact worst-case distortion.

*In Lean:* Define an election profile as a function from a finite voter type V to linear orders on a finite candidate type C. Define a scoring vector s : Fin m → ℚ with s 1 = 1, non-increasing, and normalized candidate weights q^s : C → ℚ. Define the domination graph between V and C and veto core membership via existence of fractional matchings. Formulate metric distortion using PseudoMetricSpace on V ⊕ C consistent with preference orders. Small cases (e.g. m = 3 candidates, small n) are decidable via linear programming / Farkas' lemma over ℚ.

*Nodes:* `rank_score_veto_core_tightness_conjecture` (statement), `rank_score_veto_core_distortion_upper_bound` (partial), `rank_score_veto_core_distortion_le_of_last_zero` (partial)

### OP-19 · Condorcet dimension of elections: do 3 candidates always suffice?

- **topic** social_choice · **origin** stated · **tractability** 2/5 · **interest** 5/5
- **source** Social Choice and Welfare 44(3):493-517 (2015) — *Condorcet winning sets*

Let $N$ be a finite nonempty set of $n$ voters and $C$ a finite set of candidates; each voter $v$ has a strict linear order $\succ_v$ on $C$. A set $S \subseteq C$ is a Condorcet winning set if for every candidate $a \in C \setminus S$, strictly fewer than $n/2$ voters rank $a$ above every member of $S$ (equivalently, a strict majority of voters prefers some member of $S$ to $a$). The Condorcet dimension of the election is the minimum size of a Condorcet winning set. Question: is the Condorcet dimension of every election at most 3? (Weaker open form: at most 4.) It is known that every election has dimension at most 5, and that there exist elections of dimension exactly 3.

*Why:* The concept was introduced in the paper 'Condorcet winning sets', which exhibited elections needing 3 candidates and conjectured unbounded dimension. 'Six Candidates Suffice to Win a Voter Majority' (arXiv:2411.03390) gave the first constant bound (6) via the minimax theorem and maximal lotteries; 'A few good choices' (arXiv:2506.22133) improved it to 5 (exposition: arXiv:2606.14666). 'Is Four Enough? Automated Reasoning Approaches and Dual Bounds for Condorcet Dimensions of Elections' (arXiv:2604.19851) reports extensive SAT/computational search finding no election of dimension > 3 and states the gap 3 <= k <= 5 as open. Special cases: dimension <= 3 for l1 and l_inf metric elections (arXiv:2410.09201) and for planar Euclidean metric elections (arXiv:2608.27653). Closing the gap is a central question in committee selection and connects to approximately dominating sets (arXiv:2504.20372, arXiv:2608.06872).

*In Lean:* Voters `Fin n`, candidates `Fin m`, profile `P : Fin n → (Fin m ≃ Fin m)` (position ranking) or `Fin n → LinearOrder (Fin m)`. Define `IsCWS P S : Prop := ∀ a ∉ S, 2 * (Finset.univ.filter fun v => ∀ b ∈ S, prefers P v a b).card < n`. Conjecture: `∀ n m (P : Profile n m), 0 < n → ∃ S : Finset (Fin m), S.card ≤ 3 ∧ IsCWS P S`. The known lower bound is a decidable finite certificate (an explicit election where every 2-set fails), well suited to `decide`/`native_decide`.

*Nodes:* `condorcet_dimension_le_three_of_le_four` (partial), `condorcet_dimension_le_three` (statement)

### OP-97 · Existence of a Strongly Symmetric Matroid Instance with Symmetry Gap Strictly Below 8/17

- **topic** submodular · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.07387, Corollary 3.4 and Appendix A; the paper does not ask it — *Stronger Hardness for Submodular Maximization Subject to a Matroid Constraint*

Consider the symmetry gap framework for submodular maximization: let N be a finite set, ℱ ⊆ 2^N be the collection of independent sets of a matroid on N, and f : 2^N → ℝ_{≥ 0} be a non-negative submodular function. Suppose the problem max {f(S) : S ∈ ℱ} is strongly symmetric with respect to a permutation group 𝒢 on N, meaning f(σ(S)) = f(S) for all S ⊆ N and σ ∈ 𝒢, and S ∈ ℱ ⇔ S' ∈ ℱ whenever 𝔼_{σ ∈ 𝒢}[1_{σ(S)}] = 𝔼_{σ ∈ 𝒢}[1_{σ(S')}]. The symmetry gap of the instance is defined as γ = max_{x ∈ P(ℱ)} F(x̄) / max_{x ∈ P(ℱ)} F(x), where P(ℱ) is the convex hull of indicator vectors of sets in ℱ, F is the multilinear extension of f, and x̄ = 𝔼_{σ ∈ 𝒢}[σ(x)]. Does there exist such an instance (f, ℱ, 𝒢), where ℱ is a matroid constraint (or a simplified partition matroid constraint), with symmetry gap γ < 8/17?

*Why:* The paper shows that the symmetry gap framework yields an inapproximability bound of 8/17 ≈ 0.471 for submodular maximization subject to a simplified partition matroid or cardinality constraint, improving upon the 2011 bound of 2 e^{-1/2} (1 - e^{-1/2}) ≈ 0.478. In Appendix A, the authors prove that within their 3-parameter family of hyperedge-cut gadgets, the symmetry gap is strictly minimized at 8/17. It remains open whether the symmetry gap framework itself has an intrinsic barrier at 8/17 for matroid constraints, or whether a different gadget or geometry can yield a symmetry gap strictly strictly smaller than 8/17.

*In Lean:* For a finite ground set `N`, a permutation group `G ≤ Equiv.Perm N`, a submodular function `f : Finset N → ℝ≥0`, and a matroid independence family `ℱ : Finset (Finset N)`, strong symmetry means `f (s.map σ) = f s` for all `σ ∈ G` and membership in `ℱ` depends only on the orbit marginals. The multilinear extension `F : (N → ℝ) → ℝ` is defined by multilinear interpolation. The symmetry gap `γ` is the ratio of `max F(x̄)` over `x ∈ conv(ℱ)` to `max F(x)` over `x ∈ conv(ℱ)`, where `x̄ = (1/|G|) ∑_{σ ∈ G} σ(x)`. For fixed small ground sets `N`, testing whether an instance achieves a given symmetry gap can be formulated as a nonlinear or linear optimization problem.

*Nodes:* `matroid_symmetry_gap_lt_eight_seventeenths` (statement)

## Reported solved in the literature (not checked here) (3)

### OP-307 · Erdos-Frankl-Furedi Quadratic Threshold Conjecture for Cover-Free Families

- **topic** combinatorics · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2610.22021, Conjecture 3.1 — *The asymptotic Erd{\H{o}}s--Frankl--F\"uredi cover-free conjecture*

For every integer $r \ge 1$, let $T(r)$ denote the minimum integer $n \ge 1$ such that there exists an $r$-cover-free family $\mathcal{F}$ of subsets of an $n$-element set with $|\mathcal{F}| > n$, where $\mathcal{F}$ is $r$-cover-free if no member $A \in \mathcal{F}$ is contained in the union of any subfamily of at most $r$ other members of $\mathcal{F}$. Is $T(r) \ge (r+1)^2$ for every $r \ge 1$?

> Erdős, Frankl and Füredi [ 9 ] also proposed the following stronger conjecture, which is not settled by our result.  ### Conjecture 3.1 .    For every $r\geq 1$ , we have $T(r)\geq(r+1)^{2}$ .

*In Lean:* Define an r-cover-free family in Lean 4 as a Finset of Finsets of Fin n such that no member is a subset of the union of at most r other members. Define T(r) as the minimum n such that there exists an r-cover-free family on Fin n of cardinality at least n + 1. The conjecture states: ∀ r : ℕ, r ≥ 1 → T r ≥ (r + 1)^2.

*Note:* arXiv:2610.24442: "In this paper, we prove $T(r)\geq(r+1)^{2}$ for every $r\geq 1$ , confirming the strong form stated in [ 6 , Conjecture 3.1] ." Settles the strong Erdős–Frankl–Füredi conjecture (Theorem 1.1), proving that T(r) ≥ (r+1)² for all integers r ≥ 1.

### OP-34 · Polynomial-Time ε-Nash Equilibria for Bimatrix Games with ε < 1/3

- **topic** equilibria · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:2204.11525 — *A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games*

A bimatrix game is a pair of matrices $A,B\in[0,1]^{n\times n}$ with rational entries. A pair of mixed strategies $(x,y)$ in the simplices $\Delta_n\times\Delta_n$ is an $\varepsilon$-Nash equilibrium if $x^\top A y\ge \max_i (Ay)_i-\varepsilon$ and $x^\top B y\ge \max_j (x^\top B)_j-\varepsilon$. Question: is there a constant $\varepsilon<1/3$ and a polynomial-time algorithm (in the bit size of $A,B$) that outputs an $\varepsilon$-Nash equilibrium of every bimatrix game?

*Why:* Computing exact Nash equilibria is PPAD-complete. Polynomial-time approximation progressed through $3/4, 1/2, 0.38, 0.36, 0.3393$, and then $1/3+\delta$ ('A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games', arXiv:2204.11525). On the hardness side, 'Settling the complexity of computing approximate two-player Nash equilibria' (arXiv:1606.04550) shows that, under ETH for PPAD, some small constant $\varepsilon$ needs $n^{\log^{1-o(1)}n}$ time. A quasi-polynomial algorithm exists for every constant $\varepsilon$. Whether $1/3$ is a natural barrier for polynomial time is open, and so is what the true threshold is.

*In Lean:* The definition of ε-NE is easy with `Matrix (Fin n) (Fin n) ℚ` and `stdSimplex ℚ (Fin n)`. A polynomial-time claim needs a computational model, e.g. Mathlib's `Turing.TM2ComputableInPolyTime` on an encoding of rational matrices. That is heavy, so a pragmatic intermediate is to formalize a concrete algorithm and prove its ε-guarantee. Lower-bound-style (barrier) statements about specific algorithm families, e.g. instances where a given algorithm's output is no better than a 1/3-NE, are tractable finite certificates.

*Note:* arXiv:2610.05317: "In this paper, we resolve this open problem with a deterministic polynomial-time algorithm that improves the approximation guarantee from $1/3+\delta$ to approximately $0.30954+\delta$ ." The paper presents a deterministic polynomial-time algorithm achieving an approximation guarantee of r_* + δ ≈ 0.30954 + δ for bimatrix games with payoffs in [0,1], breaking the 1/3 barrier.

### OP-16 · EFX together with Pareto optimality for positive additive goods

- **topic** fair_division · **origin** stated · **tractability** 2/5 · **interest** 4/5
- **source** arXiv:1707.04769, Sec. 5 (Thm. 5.1) and concluding section — *Almost Envy-Freeness with General Valuations*

There are $n\ge 3$ agents and a finite set $M$ of goods; agent $i$ has an additive valuation with strictly positive item values $v_i(g)>0$. An allocation $(A_1,\dots,A_n)$ partitions $M$. It is EFX if $v_i(A_i)\ge v_i(A_j\setminus\{g\})$ for all $i\ne j$ and $g\in A_j$, and Pareto optimal if no allocation $B$ has $v_i(B_i)\ge v_i(A_i)$ for all $i$ with strict inequality for some $i$. Question: does every such instance admit an allocation that is simultaneously EFX and Pareto optimal? (The case $n=3$, where EFX alone is known to exist, is already open.)

*Why:* With zero values EFX and PO can be incompatible even for two agents (arXiv:1707.04769), so strict positivity is the natural assumption; with it, EFX+PO holds for two agents via leximin. Known: bi-valued instances (EFX with fractional PO); two types of goods (arXiv:2601.03438). For chores the analog fails for every $n\ge 4$ even with positive bi-valued costs (arXiv:2606.08872), which raises the question of whether goods behave differently. A counterexample for $n=3$ would be a finite object, which makes this attractive for search plus Lean verification.

*In Lean:* Agents `Fin n`, goods `Fin m`; valuations `v : Fin n → Fin m → ℝ` with `0 < v i g`; bundle value `∑ g ∈ S, v i g` for `S : Finset (Fin m)`; an allocation is `own : Fin m → Fin n` (complete by construction), bundle `A j = Finset.univ.filter (fun g => own g = j)`. Conjecture: `∀ n m (v : Fin n → Fin m → ℝ), (∀ i g, 0 < v i g) → ∃ own, EFX v own ∧ PO v own` with `EFX` as in OP-7 and `PO` as in OP-12. A refutation for `n = 3` would be a rational table with all $3^m$ allocations checked by `decide`.

*Note:* arXiv:2610.29201: "The following instance with four agents and eight goods has no allocation that is both EFX and Pareto optimal." Settles OP-16 negatively: provides an explicit 4-agent, 8-good instance with strictly positive additive valuations that admits no allocation that is both EFX and Pareto optimal.

## Settled in Lean (34)

### OP-63 · Is the deterministic lower bound for finding minimal elements of a poset tight?

- **topic** algorithms · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:0707.1532, Sec. 4 (introduction to the k-selection problem); Theorems 11 and 16 — *Sorting and Selection in Posets*

Given n elements of an unknown partial order of width at most w, accessible through a comparison oracle, a deterministic algorithm must output all minimal elements. The source proves that at least (w + 1)n/2 - w queries are needed in the worst case and that wn queries suffice. Is the lower bound tight, i.e. is the deterministic query complexity (w + 1)n/2 - w up to lower-order terms?

> We conjecture that our deterministic lower bound for the case of k = 1 is actually tight, though the upper bound is off by a factor of 2.

*Why:* Theorem 16 gives the adversary lower bound (w + 1)n/2 - w and Theorem 11 an algorithm with at most wn queries, so the leading constant is known only up to a factor of about 2.

*Nodes:* `pm_conjecture_false` (negation), `pm_exact_complexity` (partial), `pm_lower_bound` (partial)

### OP-360 · Expressiveness and Complexity of Single-Counter Update Symmetric Counter Machines

- **topic** automata · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.23495, Sec. 1, Open questions — *Symmetric two-counter machines*

Consider the syntactic fragment of symmetric d-counter machines (for d ≥ 2) in which all update transitions (q, update(w), q') are single-counter, meaning that w has at most one non-zero coordinate, while zero-test transitions remain unrestricted. Is this single-counter fragment strictly less expressive than unrestricted symmetric d-counter machines in terms of reachability relations, and what is the computational complexity of its reachability problem?

> Symmetric cm s where the only update instructions are increments or decrements of a single counter, constitute a syntactic fragment of our setting. It remains to be established the expressive power of the fragment, and the complexity of its reachability problem.

*Why:* The paper shows that if both zero-tests and updates are restricted to single counters / symmetric, the model degenerates to 1-VASS, but the expressive power and complexity when only update instructions are restricted to single-counter modifications remains open.

*In Lean:* Define a predicate `IsSingleCounterUpdate` on update transitions of a d-counter machine asserting that the displacement vector w has at most one non-zero component. The problem asks whether reachability for machines satisfying this restriction is computationally easier than the general symmetric case, and whether their expressive power is strictly smaller.

*Nodes:* `op_360_single_counter_update_strictly_less_expressive` (statement)

### OP-121 · Existence of a Complete Cycle Permutation for $n \ge 8$

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.08889, Sec. 1, after Theorem 1; the paper does not ask it — *Consecutive Cycle Sums*

Let $n \ge 8$ be an integer. Let $\sigma$ be a permutation of $\{1, \ldots, n\}$. Arrange the labels $\sigma(1), \ldots, \sigma(n)$ cyclically around the $n$-cycle $C_n$. An arc is a nonempty proper contiguous subsegment along the cycle, or the entire cycle. The sum of an arc is the sum of the labels of its vertices. We say that the permutation $\sigma$ is complete if every integer $k \in \{1, \ldots, n(n+1)/2\}$ can be represented as the sum of some arc along the cycle. Does there exist any integer $n \ge 8$ and any permutation $\sigma$ of $\{1, \ldots, n\}$ such that the cycle labeled by $\sigma$ is complete?

*Why:* Theorem 1 establishes that the standard consecutive ordering (1, 2, ..., n) around an n-cycle is incomplete for all n >= 8. However, there are n(n-1)+1 distinct arcs on an n-cycle, which strictly exceeds the n(n+1)/2 target sums for every n >= 3. The paper does not investigate whether placing other permutations of {1, ..., n} around the cycle can eliminate duplicate sums and achieve all numbers from 1 to T_n for any n >= 8.

*In Lean:* Represent a permutation as `σ : Equiv.Perm (Fin n)`. An arc of length `l ∈ [1, n]` starting at index `i ∈ Fin n` has sum `∑ j ∈ Finset.range l, (σ ((i + j : ℕ) % n : Fin n).val + 1)`. Define `IsCompletePerm (σ : Equiv.Perm (Fin n))` as the condition that the image of the set of all arcs under this sum map equals `Finset.Icc 1 (n*(n+1)/2)`. The problem asks whether `∃ n ≥ 8, ∃ σ : Equiv.Perm (Fin n), IsCompletePerm σ`. For any fixed small n (e.g. n = 8), this is decidable by `decide` by searching over the 2,520 cyclically non-equivalent permutations.

*Nodes:* `exists_cycle_labeling_complete_ge_eight` (statement), `cycle_labeling_complete_nine` (partial), `cycle_labeling_complete_ten` (partial)

### OP-203 · Permutation property of greedy difference sequences with arbitrary initial terms

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15860, Theorem 1; the paper does not ask it — *A note on the Slater$\unicode{x2013}$V\'elez permutation*

Let $a_1, a_2$ be distinct positive integers. Define a sequence $(a_n)_{n \ge 1}$ of positive integers recursively: for each $n \ge 2$, let $a_{n+1}$ be the least positive integer not in $\{a_1, \dots, a_n\}$ such that $|a_{n+1} - a_n| \notin \{|a_k - a_{k-1}| : 2 \le k \le n\}$. Is $(a_n)_{n \ge 1}$ a permutation of the positive integers for every choice of distinct initial terms $a_1, a_2$?

*Why:* The 1977 paper 'Permutations of the positive integers with restrictions on the sequence of differences' introduced this greedy construction for initial values $a_1 = 1, a_2 = 2$ and proved that the resulting sequence exhausts $\mathbb{N}$. In arXiv:2610.15860, the author proves that its sequence of consecutive absolute differences is also a permutation of $\mathbb{N}$. The author's proof that differences exhaust $\mathbb{N}$ applies to any greedy sequence that is already known to be a permutation of $\mathbb{N}$. However, whether the sequence $(a_n)_{n \ge 1}$ itself exhausts $\mathbb{N}$ when starting from arbitrary distinct initial values $(a_1, a_2) \in \mathbb{N}^2$ remains open.

*In Lean:* In Lean 4, the sequence is defined recursively as `greedySeq (a₁ a₂ : ℕ+) : ℕ → ℕ+` using `Nat.find`. The sequence is injective by definition. The conjecture is stated as `∀ (a₁ a₂ : ℕ+), a₁ ≠ a₂ → Function.Surjective (greedySeq a₁ a₂)`. For any fixed initial pair $(a_1, a_2)$ and positive integers $M, N$, whether $\{1, \dots, M\} \subseteq \{a_1, \dots, a_N\}$ is decidable by computation (`decide`).

*Nodes:* `greedy_distinct_diff_seq_surjective` (statement), `greedy_distinct_diff_seq_one_two_surjective` (partial)

### OP-502 · Sufficiency of Known Necessary Conditions for Prefix Reversal Generation

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30892, Lemma 3.2; the paper does not ask it — *On the generation of the symmetric group by index relations of three prefix reversals*

Let $n, m, k$ be integers with $2 \le k < m < n$. For each $i \in \{k, m, n\}$, let $r_i \in S_n$ be the prefix reversal permutation reversing the first $i$ positions and fixing the rest. Suppose all of the following conditions hold: (1) $m > n/2$; (2) at least one of $k, m, n$ is even; (3) at least one of $k, m, n$ is congruent to $2$ or $3$ modulo $4$; (4) $\gcd(k, m, n) = 1$; (5) $m + k \ge n + 1$; and (6) $\gcd(n-m, n-k) = 1$. Does the subgroup $\langle r_n, r_m, r_k \rangle$ necessarily equal the full symmetric group $S_n$?

*Why:* Prior work and this paper identify several necessary conditions for three prefix reversals $r_k, r_m, r_n$ with $2 \le k < m < n$ to generate $S_n$: $m > n/2$; at least one index is even; at least one index is congruent to 2 or 3 mod 4; $\gcd(k, m, n) = 1$; $m + k \ge n + 1$ (Theorem 3.1); and $\gcd(n-m, n-k) = 1$ (Lemma 3.2). While recurrence shifts by 4 and 2 are established, it remains open whether these necessary conditions are collectively sufficient for generation, or whether additional obstructions exist.

*In Lean:* Stated as a Lean 4 proposition over integers `k, m, n : ℕ`: conditions (1) through (6) imply `Subgroup.closure {r k, r m, r n} = (⊤ : Subgroup (Equiv.Perm (Fin n)))`. For any fixed n, counterexamples can be searched or ruled out by `decide` on permutation groups of degree n.

*Nodes:* `prefix_reversal_six_five_three_not_top` (partial), `prefix_reversal_necessary_conditions_not_sufficient` (negation), `prefix_reversal_sum_bound_necessary` (partial), `prefix_reversal_gcd_diff_necessary` (partial)

### OP-61 · Uniqueness of equilibrium in the publication choice problem with many types

- **topic** equilibria · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:2511.13678, Conjecture 4.2 (Sec. 4.1) — *The Publication Choice Problem*

Researchers of types theta_1 < ... < theta_k with population densities mu_i choose publication amounts a_{i,j} >= 0 at venues j to maximize sum_j a_{i,j}^alpha v_j^beta (alpha in (0,1), beta > 1) subject to the budget sum_j c_{i,j} a_{i,j} <= 1; venue impact v_j is the average type of the papers published there. A pure-strategy equilibrium is a best-response profile consistent with the impacts it induces. Venue 1 is non-competitive: c_{i,1} is the same for all types. With more than two types, is the pure-strategy equilibrium always unique?

> Conjecture 4.2 (Uniqueness of equilibrium under many-type setting). We hypothesize that the pure-strategy equilibrium is unique when there is a non-competitive venue that randomly or uniformly accepts all papers.

*Why:* The source states uniqueness for two types under a non-competitive venue (Theorem 4.1) and reports simulations with five types consistent with uniqueness (App. A.2).

*Nodes:* `publication_choice_many_type_equilibrium_not_unique` (negation), `publication_choice_three_types_three_equilibria` (partial)

### OP-45 · Does MXS imply EEF1 for additive goods?

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 3/5
- **source** arXiv:2502.02815, Sec. 6, open problem 1 — *Exploring Relations among Fairness Notions in Discrete Fair Division*

Notation as in the source: n agents, a set M of indivisible goods, valuations v_i with v_i(empty) = 0. An allocation is MXS-fair to agent i (minimum EFX share) if v_i(A_i) >= v_i(B_i) for some allocation B that is EFX-fair to i. An allocation A is EEF1-fair (epistemic EF1) to agent i if there is an allocation B with B_i = A_i that is EF1-fair to i, i.e. for every j there is a good g in B_j with v_i(B_i) >= v_i(B_j minus g). For additive goods and equal entitlements, is every allocation that is MXS-fair to agent i also EEF1-fair to agent i?

> For additive goods (equal entitlements), does MXS imply EEF1? Note that the implication holds for the special case of two agents (Lemma 22 in Appendix D).

*Why:* The implication holds for two agents (Lemma 22 of the source). Its inference engine settles almost every other implication among the 22 notions in this setting; this is the one left unresolved there.

*Nodes:* `mxs_fair_not_imp_eef1_fair` (negation)

### OP-46 · Does APS imply PROP1 for additive goods with unequal entitlements?

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 3/5
- **source** arXiv:2502.02815, Sec. 6, open problem 2 — *Exploring Relations among Fairness Notions in Discrete Fair Division*

Additive goods, entitlements w_i > 0 summing to 1. Agent i's AnyPrice share is APS_i = min over price vectors p in R^m of the max of v_i(S) over bundles S with p(S) <= w_i p(M); an allocation is APS-fair to i if v_i(A_i) >= APS_i. It is PROP1-fair to i if v_i(A_i) >= w_i v_i(M), or v_i(A_i plus g) > w_i v_i(M) for some good g not in A_i (the source uses strict inequality). Is every allocation that is APS-fair to agent i also PROP1-fair to agent i?

> For additive goods (unequal entitlements), does APS imply PROP1? This is open even for two agents.

*Why:* The source maps implications among 22 fairness notions with an inference engine; for additive goods with unequal entitlements this implication is left open, even for two agents.

*Nodes:* `aps_fair_not_imp_prop1_fair` (negation)

### OP-47 · Does MXS imply PROP1 for submodular goods?

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 3/5
- **source** arXiv:2502.02815, Sec. 6, open problem 3 — *Exploring Relations among Fairness Notions in Discrete Fair Division*

Notation as in the source: n agents, a set M of indivisible goods, valuations v_i with v_i(empty) = 0. An allocation is MXS-fair to agent i (minimum EFX share) if v_i(A_i) >= v_i(B_i) for some allocation B that is EFX-fair to i. An allocation is PROP1-fair to i if v_i(A_i) >= v_i(M)/n or v_i(A_i plus g) > v_i(M)/n for some good g not in A_i. For monotone submodular valuations over goods and equal entitlements, is every allocation that is MXS-fair to agent i also PROP1-fair to agent i?

> For submodular goods (equal entitlements), does MXS imply PROP1? This is true for binary marginals (Lemma 68 in Appendix D).

*Why:* The implication holds for submodular valuations with binary marginals (Lemma 68 of the source).

*Nodes:* `mxs_fair_imp_prop1_fair_of_submodular` (statement)

### OP-48 · Does pairwise MMS imply MMS for submodular goods with binary marginals?

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 3/5
- **source** arXiv:2502.02815, Sec. 6, open problem 4 — *Exploring Relations among Fairness Notions in Discrete Fair Division*

Equal entitlements, n agents, valuations submodular with binary marginals (v_i(S plus g) - v_i(S) in {0, 1}). Agent i's maximin share MMS_i is the max over partitions of M into n bundles of the min bundle value. An allocation is pairwise-MMS-fair to i if for every other agent j, A_i is worth at least i's 2-agent maximin share of A_i union A_j. Is every allocation that is pairwise-MMS-fair to every agent also MMS-fair to every agent?

> For submodular goods with binary marginals (equal entitlements), does pairwise-MMS imply MMS?

*Why:* The source maps implications among 22 fairness notions; for submodular goods with binary marginals this implication is one of the four it could not resolve.

*Nodes:* `pmms_fair_not_imp_mms_fair` (negation)

### OP-52 · EF1 and Pareto optimality for connected chores on a path

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 3/5
- **source** arXiv:2609.32545, Sec. 4 (Conclusion) — *Connected EF1 Allocations Exist in Discrete Chore Cutting*

Indivisible chores are arranged on a path and each agent must receive a connected bundle (an interval); costs are additive and strictly positive. An allocation is EF1 if for every agents i, j, removing some chore from i's bundle makes i not envy j. Pareto optimality is taken among connected allocations. Does a connected allocation that is both EF1 and Pareto optimal always exist?

> It is worthwhile to investigate whether EF1 and PO are also compatible in the discrete chores division setting.

*Why:* Connected EF1 (even EF1outer) allocations of chores always exist for monotone costs (the source's main result). Without connectivity, EF1 and PO are compatible for additive chores.

*Nodes:* `connected_ef1_po_chores_incompatible` (negation)

### OP-67 · Price of MNW for two agents

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:1905.04910, Theorem 5.4 and Table 1 — *The Price of Fairness for Indivisible Goods*

Two agents with additive, nonnegative valuations over indivisible goods, normalized so each values all goods at 1. The price of maximum Nash welfare (MNW) is the worst case, over instances, of the ratio between the optimal utilitarian welfare and the welfare of the best MNW allocation; the strong price uses the worst MNW allocation. The source shows both lie in [27/23, 5/4] for two agents. What are their exact values?

> Moreover, with the exception of EF1 and MNW, we establish exactly tight bounds in the case of two agents for all fairness notions

*Why:* Theorem 5.4 of the source: for two agents the price and the strong price of MNW are at least 27/23 and at most 5/4. For general n the price of MNW is Theta(n).

*Nodes:* `mnw_two_agents_welfare_le` (statement), `mnw_two_agents_price_lower_bound` (partial)

### OP-68 · Linkedness and the two-agent price of connectivity

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:1908.05433, Conjecture 3.10 (Sec. 3) — *The Price of Connectivity in Fair Division*

Goods are the vertices of a connected graph G; for two agents with an additive utility u, MMS(u, 2) is the best min-value over all bipartitions of the vertices and G-MMS(G, u, 2) the best over bipartitions into two connected parts. The price of connectivity PoC(G, 2) is the sup over u of MMS(u, 2)/G-MMS(G, u, 2). G is (a, b)-linked if for any disjoint vertex sets M_1, M_2 with |M_1| = a, |M_2| = b there are disjoint connected subgraphs containing them. For k >= 2, if G is (2, k - 1)-linked but not (2, k)-linked, is PoC(G, 2) = 2k/(2k - 1)?

> Conjecture 3.10. Let k ≥ 2 be an integer, and let G be a graph that is (2, k − 1)-linked but not (2, k)-linked. Then PoC(G, 2) = 2k/(2k − 1).

*Why:* Not being (2, k)-linked forces PoC(G, 2) >= 2k/(2k - 1) (Proposition 3.9). The case k = 2 holds (Corollary 3.6), and the conjecture holds for complete graphs minus a nonempty matching (Theorem 3.11).

*Nodes:* `poc_linkedness_conjecture_counterexample` (negation)

### OP-71 · Is leximin among EF1 allocations Pareto optimal?

- **topic** fair_division · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** The Unreasonable Fairness of Maximum Nash Welfare (ACM TEAC 7(3), 2019), Appendix B (The Elusive Combination of EF1 and PO) — *The Unreasonable Fairness of Maximum Nash Welfare*

Indivisible goods, additive nonnegative valuations. Among all EF1 allocations (each agent envies another only up to removing one good from the other's bundle), choose one that is leximin-optimal: it maximizes the smallest utility, then the second smallest, and so on. Is such an allocation always Pareto optimal?

> While it is not clear if choosing the leximin-optimal allocation among the set of EF1 allocations satisfies PO, we conjecture that it does not.

*Why:* Maximizing egalitarian welfare subject to EF1 need not be PO (a three-agent example in the source); MNW allocations are always EF1 and PO, and leximin refines the egalitarian solution in that example.

*Nodes:* `leximin_ef1_not_pareto_optimal` (negation)

### OP-49 · Swing rigidity of weighted voting games

- **topic** general_equilibrium · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2607.07013, Conjecture 10.2 (Sec. 10); first of the open problems in Sec. 11 — *What Semivalues Cannot See: The Information Content of Anonymous Marginal Values*

For a simple game on n players and a player i, the swing table entry T(i, k) is the number of coalitions S of size k not containing i such that S is losing and S plus i is winning. Is every weighted voting game determined by its swing table among all simple games, i.e. if f is weighted and g is any simple game with the same swing table, must f = g?

> Conjecture 10.2 (swing rigidity of weighted games). A weighted voting game is determined by its swing table among all simple games.

*Why:* Distinct non-weighted simple games can share a swing table, so semivalues cannot tell them apart. An exhaustive census at n = 5 and searches at n = 6, 7 found no weighted game sharing its swing table with another game.

*Nodes:* `weighted_game_eq_of_swing_table_eq` (statement)

### OP-164 · Edge-connectivity lower bound via distance-d Lin-Lu-Yau curvature

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.10559, Theorem 1.2; the paper does not ask it — *Edge-Connectivity versus Lin--Lu--Yau Curvature*

Let d >= 3 be an integer. For every connected graph G with diameter diam(G) >= d, minimum degree delta(G), edge-connectivity kappa'(G), and distance-d Lin--Lu--Yau curvature kappa_LLY^(d)(G) = inf { kappa_LLY(x, y) : x, y in V(G), dist(x, y) = d }, does the inequality kappa'(G) >= (d / 2) * delta(G) * kappa_LLY^(d)(G) hold?

*Why:* Theorem 1.1 shows kappa'(G) >= delta(G) * kappa_LLY^(2)(G) for diameter 2, and Theorem 1.2 proves kappa'(G) >= (3/2) * delta(G) * kappa_LLY^(3)(G) for diameter at least 3. In the proof of Theorem 1.2, vertices across a minimum edge cut can reach distance 3. When diam(G) >= d, if both components have depth at least d/2, the distance between vertices across the cut could be d, suggesting a general factor of d/2. However, asymmetric cuts where one side is small (as in Case 1 of Theorem 1.2) leave open whether the factor d/2 holds universally for all d >= 3.

*In Lean:* In Lean 4 with Mathlib, represent G as `SimpleGraph V` with `Fintype V`. Lin--Lu--Yau curvature `kappa_LLY G x y` can be defined via the limit of optimal transport cost between probability measures `mu_x^p` and `mu_y^p` on the vertex set `V` as `p -> 1`, or equivalently via the assignment formulation on regular/general graphs. Edge-connectivity `kappa' G` is the minimum cardinality of an edge cut disconnecting G. For small finite graphs, edge-connectivity and distance-d curvature can be computed by solving linear programs for the Wasserstein distance.

*Nodes:* `edge_connectivity_ge_half_scale_mul_min_degree_mul_lly_lower_bound` (statement), `edge_connectivity_ge_three_halves_min_degree_mul_lly_lower_bound_three` (partial), `edge_connectivity_ge_half_scale_mul_min_degree_mul_lly_lower_bound_of_eq_minDegree` (partial), `not_edge_connectivity_ge_half_scale_mul_min_degree_mul_lly_lower_bound` (negation)

### OP-301 · Classification of leap groups of kayak paddle graphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.18463, Question 2.20 — *The group generated by a graph's derangements*

For integers $k, m \ge 3$ and $l \ge 1$, let $\mathrm{KP}(k, m, l)$ denote the kayak paddle graph formed by taking a cycle $C_k$ and a cycle $C_m$ and connecting a vertex of $C_k$ to a vertex of $C_m$ via a simple path of length $l$ (having $l+1$ vertices and $l$ edges). Characterize the leap group $\Lambda_1(\mathrm{KP}(k, m, l))$ for all parameters $k, m, l$. In particular, is $\Lambda_1(\mathrm{KP}(k, m, l))$ always isomorphic to either the alternating group $A_N$ or the symmetric group $S_N$ on $N = k + m + l - 1$ vertices whenever the graph admits a hop?

> What is the leap group of $\mathrm{KP}(k,m,l)$ ?

*In Lean:* Formalize $\mathrm{KP}(k,m,l)$ as a `SimpleGraph` on `Fin (k + m + l - 1)`. Determine whether `{h : Equiv.Perm V | ∀ v, G.Adj v (h v)}` is nonempty, and if so, test whether `leapGroup G = ⊤` or `leapGroup G = alternatingGroup V`. Specific small triples $(k,m,l)$ can be evaluated and decided purely computationally.

*Nodes:* `kayak_paddle_leap_group_eq_top_or_alternating` (statement), `kayak_paddle_leap_group_not_eq_top_or_alternating` (negation), `kayak_paddle_leap_group_ne_of_even_cycle` (partial), `kayak_paddle_leap_group_of_odd_cycles` (partial), `kayak_paddle_three_three_one_leap_group_eq_top` (partial)

### OP-494 · Additive chromatic number bounded by maximum degree for bipartite graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30174, Theorem 2.1; the paper does not ask it — *An elementary proof of a tight $\Delta+1$ bound for the additive chromatic number*

Let $G = (V, E)$ be a connected bipartite finite simple graph with maximum degree $\Delta(G) \ge 2$. Is the additive chromatic number $\eta(G)$ at most $\Delta(G)$? That is, does there exist a vertex labeling $f: V \to \{1, \dots, \Delta(G)\}$ such that for every edge $\{u, v\} \in E$, $\sum_{w \in N(u)} f(w) \neq \sum_{w \in N(v)} f(w)$?

*Why:* Theorem 2.1 proves that η(G) ≤ Δ(G) + 1 for all finite simple graphs, and observes that this bound is tight for complete graphs K_{Δ+1}. For Δ(G) ≥ 2, complete graphs K_{Δ+1} have at least 3 vertices and are never bipartite. For Δ(G) = 1, the only connected bipartite graph is K_2, which has η(K_2) = 2 = Δ(K_2) + 1. For regular bipartite graphs, setting f(v) = 1 on one part and f(v) = 2 on the other gives distinct neighborhood sums 2d ≠ d, so η(G) = 2 ≤ Δ(G) whenever Δ(G) ≥ 2. It is natural to ask whether the bound improves to Δ(G) for all connected bipartite graphs with Δ(G) ≥ 2.

*In Lean:* In Lean 4 with Mathlib, using `SimpleGraph.IsBipartite` (or `G.Colorable 2`), `G.Connected`, and `2 ≤ G.maxDegree`.
State that there exists `f : V → ℕ` with `∀ v, 1 ≤ f v ∧ f v ≤ G.maxDegree` such that adjacent vertices have unequal neighborhood sums `∑ w ∈ G.neighborFinset u, f w ≠ ∑ w ∈ G.neighborFinset v, f w`.
For any concrete finite bipartite graph, this is a finite search decidable by `decide`.

*Nodes:* `op_494_additive_chromatic_bipartite_maxDegree` (statement), `additive_coloring_bipartite_maxDegree_add_one` (partial)

*Note:* Now settled in Lean: op_494_additive_chromatic_bipartite_maxDegree and five helper lemmas passed the normal REPL, trusted-axiom check and independent six-module build. The exact target uses only Classical.choice, Quot.sound, propext. This formalizes a known consequence of arXiv:2302.02190v3 Corollary 5.3 and the standard incidence matching bound; its provenance is literature and it is excluded from research announcements. Proof sources and route are in lean/AFTD/Scratch/in100/; accepted proof modules are in the knowledge base. No new research claim.

### OP-135 · Sharpness of the (5n-1)/6 local average dominating set bound for n at least 4

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.11446, Theorem 3.8; the paper does not ask it — *On the local average order of dominating sets*

Let $G$ be a finite simple graph of order $n \ge 4$ without isolated vertices, and let $v \in V(G)$. Theorem 3.8 proves that the local average order of dominating sets containing $v$, $avd_v(G)$, satisfies $avd_v(G) \le \frac{5n-1}{6}$. Is this upper bound sharp for any $n \ge 4$, i.e., does there exist a graph $G$ of order $n \ge 4$ without isolated vertices and a vertex $v \in V(G)$ such that $avd_v(G) = \frac{5n-1}{6}$? If not, what is the exact maximum value of $avd_v(G)$ over all graphs of order $n$ without isolated vertices and all $v \in V(G)$?

*Why:* Theorem 3.8 proves that for every graph G of order n with no isolated vertices and every vertex v, avd_v(G) <= (5n - 2 deg(v) + 1)/6 <= (5n-1)/6. For n = 3, this bound is attained by the path P_3 at an endpoint (avd = 7/3 = (15-1)/6). However, the proof derives (5n-1)/6 by bounding each term (deg(u)+1)/(2^{deg(u)+1}-1) <= 2/3 for all u not in N[v], with equality requiring all such vertices to have degree 1, which cannot all have disjoint closed neighborhoods when n >= 4. It remains open whether the bound (5n-1)/6 is sharp for any n >= 4, or what the exact maximum of avd_v(G) is as a function of n.

*In Lean:* Can be stated using `SimpleGraph` and `Fintype V` with `Fintype.card V = n`. The existence of a graph achieving $(5n-1)/6$ for small fixed $n$ (such as $n=4,5,6$) is decidable by exhaustive search over all finite graphs of order $n$ using `decide`.

*Nodes:* `simple_graph_local_avg_dominating_order_le_two_mul_add_one_div_three` (partial), `simple_graph_local_avg_dominating_order_lt_of_four_le` (negation)

### OP-161 · Classification of planar graphs whose powers are all well-covered

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.09300, Theorem 1.4; the paper does not ask it — *On graphs whose powers are well-covered*

Let $G$ be a finite connected simple planar graph with at least two vertices. Characterize all such graphs $G$ with the property that for every integer $d \geq 1$, the power graph $G^d$ is well-covered. In particular, is every such planar graph either a complete graph ($K_3$ or $K_4$), or an induced cycle $C_5$, or a clique blow-up thereof?

*Why:* The paper completely classifies connected chordal graphs whose powers are all well-covered (Theorem 1.2: only complete graphs), connected very well-covered graphs (Theorem 1.3: complete bipartite graphs), and connected cochordal graphs (Theorem 1.4: well-covered with diameter at most 2). A previous result by Deniz (2022) established that bipartite graphs whose powers are well-covered are disjoint unions of $K_{n,n}$ and $K_1$. Planar graphs are another fundamental graph class for which well-coveredness has been extensively studied, yet the classification of planar graphs all of whose powers are well-covered remains open.

*In Lean:* Represent $G$ as a `SimpleGraph V` on a `Fintype V` satisfying a planarity predicate (such as Kuratowski/Wagner minor exclusion or existence of a planar embedding). For small orders ($|V| \le 12$), all planar graphs and their powers can be checked by evaluating `decide` on the well-coveredness property.

*Nodes:* `cycle_seven_all_powers_well_covered` (partial), `cycle_five_all_powers_well_covered` (partial), `complete_bipartite_two_two_all_powers_well_covered` (partial), `not_planar_all_powers_well_covered_characterization` (negation)

### OP-165 · Exact edge-connectivity threshold for positive Lin-Lu-Yau curvature

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.10559, Theorem 1.4; the paper does not ask it — *Edge-Connectivity versus Lin--Lu--Yau Curvature*

For each integer n >= 3, let c(n) be the smallest integer k such that every connected simple graph G on n vertices with edge-connectivity kappa'(G) >= k satisfies kappa_LLY(x, y) > 0 for all edges xy in E(G). Is c(n) = ceil(2 * n / 3 - 1) for all n >= 3?

*Why:* Theorem 1.3 proves that edge-connectivity at least 2n/3 - 1 guarantees kappa_LLY(x, y) > 0 for every edge. Theorem 1.4 establishes sharpness by constructing counterexamples with kappa'(G) = 2n/3 - 2 and an edge of negative curvature, but only under the hypothesis that 2n/3 is an even integer at least 6. For general values of n (especially where 2n/3 is not an even integer), the exact minimum edge-connectivity threshold ensuring everywhere positive Lin--Lu--Yau curvature is left open.

*In Lean:* In Lean 4 with Mathlib, let G be a `SimpleGraph V` on `[Fintype V]` with `Fintype.card V = n`. Edge-connectivity `kappa' G` is definable using edge cuts. Lin--Lu--Yau curvature on each edge `xy` can be stated via Kantorovich duality or coupling. For small fixed n (e.g. n <= 10), checking whether kappa'(G) >= ceil(2n/3 - 1) is equivalent to positive curvature on all edges is finite and decidable by exhaustive search over graphs and LP verification.

*Nodes:* `lly_positive_edge_connectivity_threshold_three` (partial), `lly_curvature_pos_of_edge_connectivity_ge` (partial), `lly_positive_edge_connectivity_threshold_five` (partial), `lly_positive_edge_connectivity_threshold` (definition), `not_forall_lly_positive_edge_connectivity_threshold_eq_ceil` (negation)

*Note:* Refuted in Lean as posed: not_forall_lly_positive_edge_connectivity_threshold_eq_ceil (via c(3) = 0, against ceil(2*3/3 - 1) = 1). Also c(5) = 2 is proved, against ceil(2*5/3 - 1) = 3, so the formula fails at n = 5 too. Theorem 1.3 (edge-connectivity >= 2n/3 - 1 suffices) is proved. The exact threshold for general n (where 2n/3 is not an even integer >= 6) is still open.

### OP-302 · Matroid flats from hop-maximal and leap-maximal subgraphs

- **topic** graphs · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.18463, Question 5.9 — *The group generated by a graph's derangements*

Let $G = (V, E)$ be a finite simple graph. For an edge subset $F \subseteq E$, denote by $G[F] = (V, F)$ the spanning subgraph with edge set $F$. Define $F$ to be hop-closed (hop-maximal) in $G$ if for every edge $e \in E \setminus F$, the graph $G[F \cup \{e\}]$ has strictly more hops than $G[F]$. Similarly, define $F$ to be leap-closed (leap-maximal) in $G$ if for every edge $e \in E \setminus F$, the leap group $\Lambda_1(G[F \cup \{e\}])$ strictly contains $\Lambda_1(G[F])$. Does the collection of hop-closed edge subsets (respectively, leap-closed edge subsets) form the set of flats of a matroid on ground set $E$?

> For a subgraph $H$ of a graph $G$ , call $H$ hop-maximal if adding any additional edges to $H$ adds a hop; call $H$ leap-maximal if adding any additional edges increases its leap group. Do either of these notions give flats of a matroid?

*In Lean:* Using Mathlib's matroid library (`Mathlib.Data.Matroid.Basic` / `Matroid.Flats`), define the closure operator or the family of closed sets on the edge set $E$. Check whether the closure satisfies the Steinitz exchange property or whether the family of flats satisfies the flat partition/intersection axioms of a matroid. For small graphs $G$ (such as $K_4$ or $K_{3,3}$), counterexamples or proofs of matroid axioms can be checked algorithmically by a computable mirror.

*Nodes:* `simple_graph_completeGraph_three_hop_closed_not_intersection_closed` (partial), `simple_graph_completeGraph_three_leap_closed_not_intersection_closed` (partial), `simple_graph_hop_or_leap_maximal_not_matroid_flats` (negation)

### OP-332 · Subadditivity of Mutual f-Information for Power Divergences

- **topic** information · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.21231, Theorem 1; the paper does not ask it — *On the Subadditivity of Mutual f-Information*

For \beta \in (0, 1), let f_\beta: [0, \infty) \to \mathbb{R} be the power divergence generator f_\beta(x) = \frac{x^\beta - \beta x + (\beta - 1)}{\beta(\beta - 1)}. For any finite discrete random variables X, Y, Z satisfying the Markov chain relation Y \to X \to Z (i.e., p_{XYZ}(x,y,z) = p_X(x) p_{Y|X}(y|x) p_{Z|X}(z|x)), does the subadditivity inequality \widetilde{I}_{f_\beta}(X; YZ) \le \widetilde{I}_{f_\beta}(X; Y) + \widetilde{I}_{f_\beta}(X; Z) hold for all such distributions, or does there exist a finite alphabet counterexample? In particular, does subadditivity hold for the Hellinger case \beta = 1/2?

*Why:* The paper establishes that f(x) = x log x, f(x) = (x-1) log x, and new families such as f(x) = x log x + (2/3)(\sqrt{x}-1)^2 yield subadditive mutual f-information, but does not address whether the standard Hellinger / Tsallis / power divergences f_\beta(x) = (x^\beta - \beta x + \beta - 1)/(\beta(\beta - 1)) for \beta \in (0, 1) satisfy subadditivity under conditionally independent observations. For \beta = 1/2 (the Hellinger affinity / Bhattacharyya distance), g(x) = x^2 f''(x) = (1/4) \sqrt{x}, which does not satisfy the condition of Theorem 1 since g''(x) < 0 but the differential inequality (3) does not hold without the affine log term.

*In Lean:* In Lean, define for each parameter \beta \in (0,1) the convex function f_\beta(x) = (x^\beta - \beta*x + \beta - 1) / (\beta*(\beta - 1)). For binary alphabets X, Y, Z \in {0,1}, the subadditivity inequality over conditional distributions p(y|x) and p(z|x) is a system of polynomial inequalities over probabilities, which can be evaluated or refuted computationally via interval arithmetic or cylindrical algebraic decomposition.

*Nodes:* `mutual_power_divergence_information_not_subadditive_quarter` (negation), `mutual_hellinger_information_not_subadditive` (negation), `mutual_power_divergence_information_subadditive_of_two_thirds_le` (partial)

### OP-56 · Optimal receiver-utility constant in bit-string persuasion

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2606.22226, Sec. 5 (Future Work), first open direction — *Quantifying Theoretical AI Alignment Guarantees: Receiver-Utility Bounds in Bayesian Persuasion*

The state is a bit string X drawn from a prior mu; a sender observes X and commits to a signaling scheme; the receiver guesses every bit and is paid the number of correct guesses; the sender wants as many bits as possible guessed as 1. Let R_0(mu) be the receiver's utility from the prior alone and R_max(mu) the largest receiver utility among sender-optimal schemes. What is the least constant c such that R_max(mu) <= c R_0(mu) for every prior mu?

> The first open direction is to sharpen the constant. Theorem 4.5 gives the upper bound 3/2, while Theorem 4.15 shows that any universal bound must exceed 5/4. It remains to determine the optimal constant

*Why:* The source proves c <= 3/2 (Theorem 4.5) and gives a six-bit prior with ratio 39/31 > 5/4, so the optimal constant lies in [39/31, 3/2].

*Nodes:* `persuasion_receiver_ratio_optimal_constant` (statement), `persuasion_slice_ratio` (partial)

### OP-62 · Can a static threshold be 1/2-robust under strategic reward signaling?

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2409.18269, Remark 4.1; Sec. 6 (Conclusion and Future Directions) — *Intrinsic Robustness of Prophet Inequality to Strategic Reward Signaling*

Prophet inequality with strategic players: each reward X_i ~ H_i belongs to a player who commits to a signaling scheme to maximize the chance of being selected; the searcher sees only the signals and uses a threshold stopping policy. A policy is alpha-robust if it is an alpha-approximation to E[max X_i] when players signal strategically (in equilibrium) and a 1/2-approximation in the standard non-strategic setting. Is there a static (single) threshold, possibly outside the usual spectrum of 1/2-approximate thresholds, that is 1/2-robust for every instance?

> However, this does not rule out the possibility of having a threshold outside that spectrum that achieves 1/2-robustness. This is an interesting open question to resolve

*Why:* Thresholds in the standard 1/2-approximation spectrum are (1 - 1/e)/2-robust and no threshold in that spectrum does better in general (Theorem 4.1, Proposition 4.2); 1/2-robustness is achievable for i.i.d. and for log-concave rewards.

*Nodes:* `strategic_prophet_no_half_robust_static_threshold` (negation)

### OP-55 · Concavity of the QA weight-score without convex exposure

- **topic** mechanism_design · **origin** stated · **tractability** 3/5 · **interest** 2/5
- **source** arXiv:2102.07081, Sec. 7 (Conclusions and future work), third bullet — *From Proper Scoring Rules to Max-Min Optimal Forecast Aggregation*

Given a proper scoring rule s and expert forecasts p_1..p_m, the quasi-arithmetic (QA) pool with weights w averages the forecasts in the exposure (gradient) space of s. Theorem 5.1 of the source shows that if s has convex exposure, then for every outcome j the weight-score WS_j(w) = s(QA pool of (p_i, w_i); j) is concave in w. Does this concavity hold for every proper scoring rule, without the convex-exposure assumption?

> Although our proof of Theorem 5.1 (that the QA pool of forecasts is concave in the experts’ weights) relies on the convex exposure property, we have not ruled out the possibility that the result holds even without this assumption. Is this the case?

*Why:* Every proper scoring rule for binary outcomes has convex exposure, as do the logarithmic and quadratic rules and several power families (App. D), so a counterexample needs at least three outcomes and a rule outside these classes.

*Nodes:* `tsallis_three_qa_weight_score_not_concave` (negation)

### OP-182 · Approximation Ratio Beyond 1/2 for Pandora's Problem with Deferred-to-Deadline Commitment

- **topic** online_algorithms · **origin** stated · **tractability** 3/5 · **interest** 4/5
- **source** arXiv:2610.13775, Sec. 5, para. 2 — *A $1/2$-Approximation for Pandora's Problem with Deadlines*

For Pandora's problem with deadlines, can an efficient policy exploiting deferred-to-deadline commitment achieve an approximation ratio strictly greater than $1/2$ against the fully adaptive optimum with deferred-until-stopping commitment?

> One direction is to exploit deferred-to-deadline commitment, which allows a policy to gather additional observations while retaining the option to select earlier boxes that have not expired. Neither our algorithm nor that of Berger et al. (2024) exploits this flexibility. Can it improve the approximation ratio beyond $1/2$ ?

*In Lean:* In Lean, define a Pandora's box instance with deadlines as a finite set of boxes $i \in [n]$ with independent non-negative random variables $v_i$, costs $c_i \ge 0$, and integer deadlines $d_i \ge 1$. An online policy with deferred-to-deadline commitment may open at most one box per step $t$, opening box $i$ only if $t \le d_i$, and may choose to commit to any previously opened box $i$ at round $t$ provided $t \le d_i$. The question asks whether there exists a polynomial-time algorithm (or general policy) whose expected utility is at least $c \cdot \mathrm{OPT}$ for some constant $c > 1/2$, where $\mathrm{OPT}$ is the fully adaptive optimum with deferred-until-stopping commitment (or deferred-to-deadline commitment). For small instances with 3 or 4 boxes with small discrete support, the optimal policies can be computed by dynamic programming.

*Nodes:* `opt_dtd_le_opt_dus` (partial), `op182_deferred_to_deadline_beyond_half_against_stopping` (negation), `op182_deferred_to_deadline_beyond_half_self_benchmark` (partial)

### OP-4 · Exact T-count of the line cubic phase gate family

- **topic** quantum · **origin** stated · **tractability** 3/5 · **interest** 3/5
- **source** arXiv:2610.01024, Appendix K.2, item 1 — *Exact $T$-counts of Toffoli layers from an isotropy bound*

For an integer n ≥ 5, let f_n : (ZMod 2)^n → ZMod 2 be the cubic form f_n(x_1, ..., x_n) = ∑_{i=1}^{n-2} x_i x_{i+1} x_{i+2}, and let U_{f_n} be the diagonal n-qubit gate acting by |x⟩ ↦ (-1)^{f_n(x)} |x⟩. Let δ(U_{f_n}) denote the minimum number of T gates required to implement U_{f_n} in a Hadamard-free {CNOT, T} circuit with diagonal Clifford gates free. By Proposition 65, δ(U_{f_n}) ≥ 2n + 1 for all n ≥ 5, with equality δ(U_{f_n}) = 2n + 1 known to hold for 5 ≤ n ≤ 12. Does δ(U_{f_n}) = 2n + 1 hold for all n ≥ 5?

> Does the line family have $\delta=2n+1$ for every $n$ (Proposition 65 )? The wrapped cycle does not, since $\delta(C_{6})=17$ .

*In Lean:* In Lean, the boolean cube is modeled as `Fin n → ZMod 2`. A phase polynomial is a function from `Fin n → ZMod 2` to `ZMod 8` given by a linear combination of parities ∑ c_y (y · x). The Hadamard-free T-count δ(U) is the minimum number of odd coefficients c_y modulo 8 among all phase representations of U. The cubic form f_n is defined directly as a sum of products of adjacent triples. For any fixed n (such as n = 13), checking whether a synthesis with 2n+1 odd parities exists is decidable via finite search or SAT/ILP encoding.

*Nodes:* `line_cubic_t_count_lower_bound` (partial), `line_cubic_t_count_five` (partial), `line_cubic_t_count_six` (partial), `open_problem_line_cubic_t_count` (statement), `line_cubic_boundary_extension` (partial), `line_cubic_nat_family_exists` (partial)

### OP-57 · Does the Monroe rule satisfy Droop-JR when k does not divide n?

- **topic** social_choice · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:2508.00811, Appendix, discussion before Proposition 3; Table 1, note d — *Justified Representation: From Hare to Droop*

Approval-based committee elections with n voters and committee size k. The Hare Monroe rule assigns each winner a group of about n/k voters and maximizes the number of voters who approve their assigned winner; Droop Monroe does the same with groups of n/(k + 1) voters. A rule satisfies an axiom if it always outputs an outcome providing it. Droop-JR requires that for every group of more than n/(k + 1) voters who all approve a common candidate, some voter in the group approves a member of the committee. The (Hare) Monroe rule satisfies Droop-JR when k divides n. Does it satisfy Droop-JR for all n and k?

> We provide no matching negative result when k does not divide n, so what happens in that regime remains an open question.

*Why:* Proposition 3 of the source proves it when k divides n. Hare Monroe fails Droop-PJR even when k or k + 1 divides n, and Hare Greedy Monroe can fail Droop-JR depending on tie-breaking.

*Nodes:* `hare_monroe_satisfies_droop_jr` (statement)

### OP-58 · Droop-PJR+ for the Droop Monroe rule

- **topic** social_choice · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:2508.00811, Table 1, note a — *Justified Representation: From Hare to Droop*

Approval-based committee elections with n voters and committee size k. The Hare Monroe rule assigns each winner a group of about n/k voters and maximizes the number of voters who approve their assigned winner; Droop Monroe does the same with groups of n/(k + 1) voters. A rule satisfies an axiom if it always outputs an outcome providing it. Droop-PJR+ is the Droop-quota version of the PJR+ axiom (groups of more than l n/(k + 1) voters with l commonly approved candidates must be represented, with the "+" strengthening that compares against any commonly approved unelected candidate). Droop Monroe satisfies Droop-PJR when k + 1 divides n. When k + 1 divides n, does Droop Monroe satisfy Droop-PJR+?

> indicates these only satisfiy PJR when k + 1 divides n, and we do not know if they satisfy PJR+.

*Why:* Droop Monroe and Droop Greedy Monroe satisfy Droop-PJR and even Droop-FPJR when k + 1 divides n (Theorem 4), and can violate them otherwise (Proposition 4).

*Nodes:* `droop_monroe_satisfies_droop_pjr_plus` (statement)

### OP-59 · Droop-EJR+ and Droop-FJR for the Droop Monroe rule

- **topic** social_choice · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:2508.00811, Table 1 ("?" entries in the EJR+ and FJR columns for Droop Monroe); Conclusion — *Justified Representation: From Hare to Droop*

Approval-based committee elections with n voters and committee size k. The Hare Monroe rule assigns each winner a group of about n/k voters and maximizes the number of voters who approve their assigned winner; Droop Monroe does the same with groups of n/(k + 1) voters. A rule satisfies an axiom if it always outputs an outcome providing it. Table 1 of the source leaves open whether Droop Monroe satisfies the Droop versions of EJR+ and FJR. Does every committee output by the Droop Monroe rule (in particular when k + 1 divides n) provide Droop-EJR+ and Droop-FJR?

> Future work should try to fill in the remaining unknown entries in Table 1.

*Why:* PAV and Droop MES/EES satisfy Droop-EJR+ and Droop GCR satisfies Droop-FJR, so both axioms are satisfiable; for Droop Monroe the source has no positive or negative result.

*Nodes:* `droop_monroe_tie_violates_droop_ejr_plus_fjr` (negation)

### OP-60 · Does Droop-FJR imply BFJR in temporal voting?

- **topic** social_choice · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:2505.22513, Appendix A.3 (before Proposition A.7) — *Strengthening Proportionality in Temporal Voting*

Temporal approval voting: n voters, l rounds, one candidate chosen per round; voter i approves the set a_{i,r} in round r and her satisfaction is the number of rounds whose chosen candidate she approves. Droop-FJR (Definition A.6 of the source) and base full justified representation BFJR (Definition A.5, an FJR analogue from the general approval-voting model with feasibility constraints) are both defined there, and BFJR implies Droop-FJR (Proposition A.7). Does the converse hold, i.e. does every outcome providing Droop-FJR provide BFJR, possibly under some additional assumption such as no voter approving every candidate in a round?

> We leave open the question whether, possibly under some additional assumptions, the converse implication is true, i.e., whether Droop-FJR implies BFJR.

*Why:* BFJR implies Droop-FJR (Proposition A.7). For the EJR analogues, Droop-EJR implies BEJR once no voter approves all candidates in some round (Proposition A.4).

*Nodes:* `temporal_droop_fjr_not_imp_bfjr` (negation)

### OP-69 · Quota and population monotonicity for four states at a common house size

- **topic** social_choice · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** arXiv:2608.02759, Sec. 5 (Conclusion and applications), first limitation — *Quota and Population Monotonicity Across House Sizes are Incompatible for Apportionment to Four States*

An apportionment solution assigns, to every population vector of four states (all positive) and every house size h, a seat vector summing to h. Quota: each state gets the floor or ceiling of its standard quota h p_i / sum p. Population monotonicity forbids a state whose population weakly increases from losing a seat to a state whose population weakly decreases. Is there a deterministic solution for four states satisfying quota and population monotonicity when monotonicity is only required between profiles with the same house size (no anonymity, order preservation or other regularity assumed)?

> as far as we know, the four-state problem without auxiliary regularity assumptions remains open when every monotonicity comparison is restricted to a common house size.

*Why:* Without order-preservation assumptions, quota and population monotonicity are incompatible for five states (arXiv:2202.11061) and for four states when comparisons may span house sizes (the source, using house sizes 3, 5, 8 and 10); for three states Webster's method is compatible with both.

*Nodes:* `quota_population_monotone_incompatible_four_states_common_house` (negation)

### OP-70 · Linear entropy of geometric Plackett–Luce models

- **topic** social_choice · **origin** stated · **tractability** 4/5 · **interest** 2/5
- **source** Preference Elicitation as Average-Case Sorting (AAAI 2021), Sec. 5, after Theorem 12 — *Preference Elicitation as Average-Case Sorting*

The Plackett–Luce model with weights w_1, ..., w_m draws a ranking of m alternatives by repeatedly picking the next alternative with probability proportional to its weight among those remaining. For the geometric weights w = (1, phi, ..., phi^(m-1)) with a constant phi, is the Shannon entropy of the resulting distribution over rankings O(m) for every phi in (0, 1)?

> We conjecture that the result remains true for all φ ∈ (0, 1).

*Why:* Theorem 12 of the source proves entropy O(m) for phi in (0, 1/2]; its proof uses that removing entries does not increase the entropy of the weight vector, which needs phi <= 1/2.

*Nodes:* `plackett_luce_geometric_entropy_linear` (statement)

## Dropped (112)

### OP-429 · Exponent barrier for single-middle-window polynomial packings

- **topic** algebraic_complexity · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.28627, Thm 4.1; the paper does not ask it — *Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of $\omega\le9/4$*

Let F denote the class of matrix multiplication algorithms constructed via same-left (c+2)-for-c polynomial packings that evaluate c+1 full products and one middle product using c full source products of length b+t with ct >= a+2b-1, combined across 2d variables and symmetrized across the three tensor roles as in the paper's construction. Does there exist any variant or parameter regime of this single-middle-window packing technique that yields an asymptotic matrix multiplication exponent omega < 9/4? That is, is 9/4 an inherent lower barrier for all polynomial packing schemes that extract at most one middle product per gadget?

*Why:* The paper proves constructively that omega <= 9/4 by introducing a (c+2)-for-c polynomial packing that computes c+1 full products and 1 middle product using c full products of length b+t where ct >= a+2b-1. The resulting exponent ratio lim_{c -> infty} (6d log(1+3/c)) / (4d log(1+2/c)) = 18/8 = 9/4 comes directly from the shift condition ct >= 3L - 1 (growth rate 3/c) and the single extra output gain (2/c). The paper leaves open whether 9/4 is an inherent barrier for single-middle-window packings, or whether alternative packings or degenerations can beat 9/4.

*In Lean:* Requires formalizing the framework of polynomial packings (bilinear maps on polynomial coefficient spaces), the shift separation condition, and the asymptotic exponent derived from the resulting block recursion.

*Note:* referee: vetoed (tractability 1) -- The class of 'all single-middle-window packing techniques' is far too open-ended to formalize directly, and Mathlib currently lacks any infrastructure for tensor border rank and matrix multiplication exponents. To be viable in Lean, the question must specify a precise, parameterized family of polynomial packing gadgets and frame the barrier as an explicit optimization bound.

### OP-431 · Deterministic polynomial-time least fixed point for unit-increment maps

- **topic** algorithms · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.28241, Theorem 1.2; the paper does not ask it — *ARRIVAL in cube-root subexponential time*

Let $k \ge 1$ and $N \ge 0$ be integers. A map $F: \{0, \ldots, N\}^k \to \{0, \ldots, N\}^k$ has unit increments if for all $\mathbf{x} \in \{0, \ldots, N\}^k$ and each coordinate $i \in \{1, \ldots, k\}$ with $x_i < N$, the difference $F(\mathbf{x} + \mathbf{e}_i) - F(\mathbf{x})$ is either the zero vector $\mathbf{0}$ or a standard basis vector $\mathbf{e}_j$ for some $j \in \{1, \ldots, k\}$. Can the least fixed point $\mathbf{q}^* = \min \{\mathbf{q} \in \{0,\ldots,N\}^k : F(\mathbf{q}) = \mathbf{q}\}$ of any such map given by an evaluation oracle be computed deterministically in total running time (including all arithmetic and internal computation) bounded by $(k \log(N+2))^{\mathcal{O}(1)}$?

*Why:* Theorem 1.2 proves that the query complexity of finding the least fixed point of an oracle map $F: \{0,\ldots,N\}^k \to \{0,\ldots,N\}^k$ with unit increments is $\mathcal{O}(k^3 \log(kN+2))$, which is polynomial in $k$ and $\log N$. However, the computational overhead to find approximate $\ell_1$-centerpoints and perform cuts takes time $(2k \log(N+2))^{\mathcal{O}(k)}$, which is exponential in $k$. Closing this gap to total polynomial time in $k$ and $\log N$ is the primary barrier to obtaining a polynomial-time algorithm for ARRIVAL via the block recursion.

*In Lean:* A map $F : (\text{Fin } k \to \text{Fin } (N+1)) \to (\text{Fin } k \to \text{Fin } (N+1))$ has unit increments if for all $x$ and $i$, $F(x + e_i) - F(x) \in \{0\} \cup \{e_j \mid j \in \text{Fin } k\}$. Monotonicity and existence of the least fixed point follow from finite Tarski iteration. The question asks for an algorithm with oracle access to $F$ returning the least fixed point with total runtime (including internal work) bounded by $(k \log(N+2))^c$ for an absolute constant $c$. Small cases ($k=1, 2$) can be implemented and validated via `decide`.

*Note:* referee: vetoed (tractability 1) -- While closing the exponential overhead in k is a central open algorithmic question that could place ARRIVAL in P, it is an unsolved complexity problem requiring major new algorithmic ideas. Moreover, Mathlib entirely lacks the oracle machine and computational complexity framework required even to formalize the question.

### OP-286 · Complementation Lower Bound for Binary Two-Way Deterministic Finite Automata

- **topic** automata · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.18897, Thm 2.1; the paper does not ask it — *A Factor-Two Lower Bound for Complementing Two-Way Deterministic Finite Automata*

Does there exist a sequence of regular languages $(K_n)_{n \ge 1}$ over a binary alphabet $\Sigma = \{0, 1\}$ such that each $K_n$ is recognized by an $n$-state 2DFA, but the complement language $\overline{K_n} = \{0, 1\}^* \setminus K_n$ has two-way deterministic state complexity $\operatorname{sc}(\overline{K_n}) \ge 2n - O(1)$ (or $\limsup_{n \to \infty} \frac{\operatorname{sc}(\overline{K_n})}{n} = 2$)?

*Why:* Theorem 2.1 proves that over a 3-letter alphabet, complementation of an n-state 2DFA can require 2n states. The construction relies on two letters whose forward and backward sweeps generate symmetric groups on two disjoint banks of states, and a third letter that performs elementary collapses. Over a unary alphabet, complementation is known not to exhibit this factor-2 blow-up. It remains open whether the factor-2 lower bound can be achieved over a binary alphabet.

*In Lean:* Restricting the 2DFA formalization above to `α = Fin 2`. For fixed small $n$, whether every binary $n$-state 2DFA has a complement of size at most $2n - 1$ is decidable by exhaustive checking on a finite space of transition tables.

*Note:* referee: vetoed (tractability 1) -- Closing the alphabet-size gap from ternary to binary for 2DFA complementation is a natural, substantive question in descriptional complexity, since standard block encodings permit mid-codeword reversals. However, pursuing this in Lean 4 is currently out of reach: Mathlib lacks definitions for two-way automata and crossing sequences, and the mathematical problem itself is open.

### OP-232 · Optimal Fourier entropy-influence constant for linear threshold functions

- **topic** circuits · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.16069, Theorem A; the paper does not ask it — *Fourier entropy of threshold functions and their compositions*

Let $\mathcal{F}_{\mathrm{LTF}}$ be the collection of all non-constant linear threshold functions $f: \{-1,1\}^n \to \{-1,1\}$ for all $n \ge 1$. Define the optimal linear threshold Fourier entropy-influence constant
$$C_{\mathrm{LTF}} = \sup_{f \in \mathcal{F}_{\mathrm{LTF}}} \frac{\mathsf{H}(f)}{\mathsf{I}(f)},$$
where $\mathsf{H}(f) = \sum_{S \subseteq [n]} \widehat{f}(S)^2 \log_2(1 / \widehat{f}(S)^2)$ and $\mathsf{I}(f) = \sum_{S \subseteq [n]} |S| \widehat{f}(S)^2$ under the uniform probability measure. Theorem A proves $C_{\mathrm{LTF}} \le C_{\mathrm{reg}} < 8.937$, and the 3-bit majority function achieves $\mathsf{H}(\mathrm{Maj}_3)/\mathsf{I}(\mathrm{Maj}_3) = 4/3$. What is the exact value of $C_{\mathrm{LTF}}$, and in particular is $C_{\mathrm{LTF}} = 4/3$?

*Why:* Theorem A proves that every linear threshold function f satisfies H(f) <= C_reg * I(f) with C_reg = log_2(4 + e) + 2 * log_2(e * pi) < 8.937. On the other hand, the 3-variable majority function achieves H(Maj_3) = 2 and I(Maj_3) = 3/2, so H/I = 4/3. It remains completely open whether the optimal constant C_LTF = sup { H(f)/I(f) : f nonconstant LTF } is 4/3 or strictly larger.

*In Lean:* In Lean 4, formalize non-constant Boolean functions f : Fin n -> Bool -> Bool, define their Walsh-Fourier transform on the uniform hypercube, compute H(f) and I(f), and define the class of linear threshold functions. The ratio H(f) / I(f) can be maximized over small n (n <= 5) by exhaustively enumerating all threshold functions using decide.

*Note:* referee: scored 2.00 -- The conjecture that C_LTF = 4/3 is immediately refuted by small instances: the 2-bit function AND_2 is an LTF with H = 2 and I = 1, achieving H/I = 2 > 4/3 (and AND_n approaches 4). The question is quantified over all LTFs rather than being restricted to balanced or regular LTFs, where such an extremal question would actually be meaningful.

### OP-279 · Degree lower bound for unrestricted torus polynomial approximations of Majority

- **topic** circuits · **origin** proposed · **tractability** 1/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.19174, Sec. 1, after line 162; the paper does not ask it — *Majority and Torus Polynomials: Bounded-Lift Lower Bounds and Explicit Constructions*

Let $M_n : \{0,1\}^n \to \{0,1\}$ be the weak Majority function $M_n(x) = \mathbf{1}[\sum_{i=1}^n x_i \ge n/2]$. Does there exist an absolute constant $c > 0$ such that for all sufficiently large $n$, every real polynomial $P$ satisfying $\max_{x \in \{0,1\}^n} \min_{z \in \mathbb{Z}} \left| P(x) - \frac{M_n(x)}{2} - z \right| \le \frac{1}{20n}$ has degree $\deg(P) \ge c \sqrt{n / \log n}$?

*Why:* The paper proves (Theorem 3.1.2 and Corollary 3.1.3) that any degree-d torus polynomial approximating Majority with error at most 1/8 whose integer lift is bounded within an interval of width B satisfies d(B+1) = Omega(n), settling the question for ternary lifts {-1, 0, 1}. However, the general case without any restriction on the lift width B remains open. Proving that unrestricted torus polynomials approximating Majority with error 1/(20n) require degree Omega(sqrt(n/log n))—or even super-polylogarithmic degree—would imply that Majority is not in ACC0.

*In Lean:* Multilinear polynomials over $\mathbb{R}$ on $\{0,1\}^n$ can be modeled as `(Fin n → Bool) → ℝ` with degree in `degreeSpace (K := ℝ) (Fin n) d`. Torus approximation is `∃ Z : (Fin n → Bool) → ℤ, ∀ x, |P x - Z x - (if x has majority then (1:ℝ)/2 else 0)| ≤ 1 / (20 * n)`. The statement is `∃ c > 0, ∀ᶠ n in atTop, ∀ (P : Cube n → ℝ), HasTorusApproximation (weakMajority n) d (1 / (20 * n)) → c * Real.sqrt (n / Real.log n) ≤ d`. Small cases are solvable via linear programming duality on the torus.

*Note:* referee: vetoed (tractability 1) -- Answering this in the affirmative would imply Majority \notin ACC^0, settling a landmark decades-old open problem in circuit complexity that is far beyond current techniques and Mathlib. A much more viable direction would be to formalize the paper's bounded-lift theorem or investigate intermediate regimes such as B = \mathrm{polylog}(n).

### OP-319 · Winning Condition for the Unbiased Claw Game on Subcubic Graphs

- **topic** combinatorial_games · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.21878, Sec. 6, paragraph 1; the paper does not ask it — *A Linear-Time Algorithm for the Unbiased Claw Game on Graphs with Maximum Degree 4*

Let $G$ be a finite connected graph with maximum degree $\Delta(G) = 3$ such that the claw hypergraph $\mathcal{H}(G)$ is connected. Does Maker have a winning strategy in the unbiased claw Maker-Breaker game on $G$ if and only if $G$ contains a cycle of length at most 4 whose vertices all have degree 3?

*Why:* The paper completely characterizes Maker's win when the maximum degree is not 3, but leaves open a graph-theoretic structural characterization of Maker's win when maximum degree is exactly 3. While Galliot et al. (2026) showed Maker wins on 3-uniform linear hypergraphs if and only if Maker can form a nunchaku or necklace in at most 3 rounds, the exact graph-theoretic characterization for subcubic claw-connected graphs is unsettled.

*In Lean:* Stated in terms of SimpleGraph in Mathlib. The predicate MakerWins G is formalizable via positional game strategy trees. Small finite graph instances can be checked using decide.

*Note:* referee: vetoed (significance 1, depth 1) -- This conjecture is refuted immediately on small instances: on K₄, which has Δ = 3, a connected claw hypergraph, and cycles of length 3 and 4 with all vertices of degree 3, Breaker wins by choosing the opposite edge in round 1 and blocking Maker's threats thereafter. The proposed cycle condition fails on the smallest non-trivial cubic graph.

### OP-510 · Optimal Constant in the Probabilistic Lower Bound for Picker-Chooser Games

- **topic** combinatorial_games · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.30730, Theorem 1.1; the paper does not ask it — *Probabilistic and game thresholds*

For a finite set $X$ with $|X| \ge 2$ and a non-trivial increasing property $\mathcal{F} \subseteq 2^X$, let $b(\mathcal{F})$ denote the Picker-Chooser threshold bias and $p_c(\mathcal{F}) \in (0, 1)$ the threshold probability where $\mu_{p_c(\mathcal{F})}(\mathcal{F}) = 1/2$. What is the infimum $\alpha^* = \inf \{ b(\mathcal{F}) \cdot p_c(\mathcal{F}) \}$ over all finite boards $X$ and non-trivial increasing properties $\mathcal{F} \subseteq 2^X$? In particular, is $\alpha^* = 1/2$?

*Why:* Theorem 1.1 establishes b(F) >= 1 / (128 p_c(F)) for all non-trivial increasing properties F, with constant 1/128 coming from loose bounds in Lemma 3.1 and Claim 3.2. For majority properties, b(F) * p_c(F) = 1/2, while for non-empty set properties b(F) * p_c(F) -> ln 2 ~ 0.693. The paper does not address whether 1/128 can be sharpened to 1/2 or whether there exist families with even smaller constant.

*In Lean:* In Lean, b(F) : Nat and p_c(F) : Real are well-defined. The question asks whether for all finite X with |X| >= 2 and all non-trivial increasing F, b(F) * p_c(F) >= 1/2. On small boards (|X| <= 4), monotone properties are classified by Dedekind numbers and p_c is a root of an explicit polynomial, so the infimum over small boards can be bounded by computation.

*Note:* referee: scored 2.17 -- The guess that alpha* = 1/2 is refuted by small instances that a search settles: on |X| = 3, the property F = {S : 1 in S or {2, 3} subseteq S} has p_c ≈ 0.403 and b(F) = 1, giving b(F) * p_c(F) ≈ 0.403 < 1/2. The reader's own rationale already doubted whether 1/2 was minimal, and inspecting small boards (n = 3, 4) quickly disproves the conjecture.

### OP-181 · Game Chromatic Number of Complete Multipartite Graphs with Pairs

- **topic** combinatorial_games · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.12508, Section 5, paragraph 2; the paper does not ask it — *The Game Chromatic Number of Complete Multipartite Graphs with Singletons and Large Parts*

Let A, B, D be non-negative integers with A + B + D ≥ 1, and let r₁ ≥ r₂ ≥ ... ≥ r_D ≥ 4 be integers. Let K_{1^A, 2^B, r₁, ..., r_D} denote the complete multipartite graph with A singleton parts, B parts of size 2, and D parts of sizes r₁, ..., r_D. What is an exact formula for the game chromatic number χ_g(K_{1^A, 2^B, r₁, ..., r_D}) in terms of A, B, D and the sequence (r₁, ..., r_D)?

*Why:* The paper determines χ_g for all complete multipartite graphs whose parts are either singletons or of size at least 4. It explicitly highlights in Section 5 that allowing parts of size two or three is the natural next step toward a complete classification, but that its monotonicity techniques fail when parts of size two or three are present. While Open Problem 5.1 focuses on parts of size 3, parts of size 2 remain completely open.

*In Lean:* Stated via Mathlib's `completeMultipartiteGraph` and a minimax evaluation predicate for the graph coloring game. For fixed small parameters A, B, D and r_i, the game chromatic number can be decided by computation (`decide`).

*Note:* referee: vetoed (tractability 1) -- The question asks for an open-ended exact formula without proposing a conjecture, so it cannot be stated in Lean until a concrete candidate formula is pinned down. Furthermore, game coloring theory is completely absent from Mathlib, and the baseline paper notes that existing monotonicity techniques break down when parts of size 2 are present.

### OP-390 · Intersection-Union Product Bound for 2-Intersecting 2-Union Families on Five Elements

- **topic** combinatorics · **origin** proposed · **tractability** 5/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.25049, Theorem 1.3; the paper does not ask it — *Proving the optimality of the product construction for the intersection--union problem*

Let $n = 5$ and $p = q = 2$. A family of subsets $\mathcal{F} \subseteq 2^{[5]}$ is 2-intersecting if $|F \cap F'| \ge 2$ for all $F, F' \in \mathcal{F}$, and 2-union if $|F \cup F'| \le 3$ for all $F, F' \in \mathcal{F}$. Does the maximum cardinality of such a family equal 2 (or equivalently, does $w(5,2,2) = 1/16$ hold, matching the product bound $\max_{n_1+n_2=5} w(n_1,2)w(n_2,2) = w(2,2)w(2,2) = (1/4)(1/4) = 1/16$)?

*Why:* Theorem 1.3 proves that the product construction attains w(n,p,q) = max_{n1+n2=n} w(n1,p)w(n2,q) for n ≥ 2^15 (p+q-2)^3. For p=q=2, this threshold is 2^18 = 262144. Prior work verified the conjecture for n ≤ p+q + (1/2)(p+q)^{1/3} ≈ 4.79, which only covers n ≤ 4. The case n=5 is the smallest unsettled case of the original 1975 conjecture for p=q=2.

*In Lean:* This is a finite search over families of subsets of `Fin 5`. Since |2^{[5]}| = 32, checking whether there exists a family of size 3 that is pairwise 2-intersecting and 2-union can be evaluated directly by Lean 4's `decide` tactic over a `Finset (Finset (Fin 5))` representation, or modeled as an exact boolean satisfiability problem.

*Note:* referee: vetoed (significance 1, novelty 1, depth 1) -- This instance is completely degenerate: any F in F must satisfy 2 ≤ |F| ≤ 3, two distinct sets of size 2 intersect in at most 1 element, and two distinct sets of size 3 have union of size at least 4. Thus |F| ≤ 2 holds immediately by elementary cardinality arguments, settling the question trivially.

### OP-185 · Uniform threshold for codegree-constrained Turán number of F_5 near n/3

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.12905, Theorem 1.1; the paper does not ask it — *Codegree-Constrained Tur\'an Problems for $F_5$ and Its Blow-ups*

Does there exist an absolute threshold n₀ ∈ ℕ such that for all integers n ≥ n₀ and all integers m satisfying ⌈n/3⌉ ≤ m ≤ n - 2, the maximum number of edges in an F₅-free 3-uniform hypergraph H on n vertices with maximum pair codegree Δ₂(H) ≥ m is exactly m ⌈(n - m)/2⌉ ⌊(n - m)/2⌋, with the complete tripartite hypergraph K³_{m, ⌈(n - m)/2⌉, ⌊(n - m)/2⌋} as the unique extremal configuration?

*Why:* Theorem 1.1 proves that ex_{Δ₂ ≥ m}(n, F₅) = m ⌈(n-m)/2⌉ ⌊(n-m)/2⌋ whenever m = cn for a fixed constant c ∈ (1/3, 1), but the threshold n₀(c) depends on c and could diverge as c approaches 1/3 from above. The paper leaves open whether there is an absolute threshold n₀ such that the exact result holds for all m ≥ ⌈n/3⌉, all the way down to the critical boundary m = ⌈n/3⌉ where the bound coincides with the classical unconstrained Turán theorem of Frankl and Füredi.

*In Lean:* In Lean 4, 3-uniform hypergraphs on n vertices can be represented as subcollections of `Finset (Fin n)` of uniform size 3. For any such hypergraph H, the codegree of a pair {u, v} is the cardinality of {w : {u, v, w} ∈ E(H)}, and Δ₂(H) is the supremum over distinct pairs. The property of being F₅-free is a finite subgraph-containment check. The conjecture states that for all n ≥ n₀ and m with ⌈n/3⌉ ≤ m ≤ n - 2, every F₅-free 3-graph H with Δ₂(H) ≥ m has at most m * ⌈(n-m)/2⌉ * ⌊(n-m)/2⌋ edges, with equality if and only if H is isomorphic to K³_{m, ⌈(n-m)/2⌉, ⌊(n-m)/2⌋}. For any fixed small n and m, this is decidable by exhaustive computation.

*Note:* referee: vetoed (tractability 1) -- While obtaining an absolute threshold uniform down to the Frankl–Füredi boundary is a natural question in hypergraph Turán theory, it is mathematically open, likely requiring non-trivial stability arguments, and completely out of reach for Lean formalization given the absence of hypergraph extremal theory in Mathlib.

### OP-256 · Complete mappings stabilizing Sylow 2-subgroups in finite simple symplectic groups

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.17631, Sec. 7, after Thm 1.3; the paper does not ask it — *Complete mappings stabilizing Sylow $2$-subgroups in central quotients of special linear groups*

Let n ≥ 2 be an integer and q a prime power such that (n, q) ≠ (2,2). Does the finite simple projective symplectic group PSp_{2n}(q) admit a complete mapping θ : PSp_{2n}(q) → PSp_{2n}(q) that stabilizes a Sylow 2-subgroup P of PSp_{2n}(q) (that is, θ(P) = P)?

*Why:* Theorem 1.3 proves that every central quotient of SL_n(q) (with (n,q) ≠ (2,2)) admits a complete mapping stabilizing a Sylow 2-subgroup. The authors remark in Section 7 that the flag-stabilizer method suggests an analogue for the remaining classical groups using isotropic flags. Symplectic groups PSp_{2n}(q) form the next fundamental family of finite simple groups of Lie type, and establishing this property for them is the immediate next milestone toward resolving the parity question for all finite groups.

*In Lean:* In Lean 4, projective symplectic groups PSp(2n, q) can be defined as the projectivization of the symplectic matrix group `Matrix.symplecticGroup`. The existence of a complete mapping `θ` with `θ(P) = P` for `P : Sylow 2 G` is directly expressible. Small instances, such as PSp(4, 3) of order 25920, are finite permutation groups amenable to computational verification.

*Note:* referee: vetoed (tractability 1) -- While this is a natural next step following the flag-stabilizer method for SL_n(q), it is completely intractable for formalization at present: Mathlib lacks the infrastructure for projective symplectic groups, isotropic flags, and the Sylow structure of classical groups.

### OP-308 · Exact Threshold for Two-Cover-Free Families

- **topic** combinatorics · **origin** proposed · **tractability** 4/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.22021, Thm 1.2; the paper does not ask it — *The asymptotic Erd{\H{o}}s--Frankl--F\"uredi cover-free conjecture*

Let $T(2)$ be the minimum number of elements $n$ such that there exists a 2-cover-free family of subsets of an $n$-element set with at least $n+1$ members. Is $T(2) = 9$, or equivalently, does every 2-cover-free family on an 8-element set contain at most 8 members?

*Why:* The paper proves T(r) ≥ r^2 + r + 2 for all r ≥ 1, giving T(2) ≥ 8. The affine plane of order 3 provides a 2-cover-free family of 12 lines on 9 points, showing T(2) ≤ 9. Conjecture 3.1 predicts T(2) ≥ (2+1)^2 = 9. Thus T(2) is either 8 or 9; determining whether T(2) = 9 is the smallest open case of the Erdős-Frankl-Füredi conjecture and is untouched by the paper.

*In Lean:* Stated as a decidable predicate on finite families: every family F : Finset (Finset (Fin 8)) satisfying ∀ A ∈ F, ∀ B1 B2 ∈ F \ {A}, ¬(A ⊆ B1 ∪ B2) satisfies F.card ≤ 8. Since the search space of families of subsets of Fin 8 is finite, this can in principle be settled by exhaustive search or a SAT encoding verified by decide.

*Note:* referee: scored 2.30 -- This asks whether an 8 × 9 binary incidence matrix can be 2-cover-free, a single small instance readily settled by a SAT solver or exhaustive search on 9 subsets of an 8-element set. To be mathematically significant, the question should target structural lower bounds or infinite families rather than a computer-searchable boundary case.

### OP-403 · Exact Gao Constant for the Alternating Group of Degree Five

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.26122, Theorem 1.4; the paper does not ask it — *The Erd\H{o}s--Ginzburg--Ziv theorem for finite groups*

What is the exact value of the Gao constant $\mathsf{E}(A_5)$ of the alternating group $A_5$? In particular, is $\mathsf{E}(A_5) = |A_5| + \mathsf{d}(A_5) = 68$?

*Why:* Theorem 1.4 proves E(G) <= |G| + |G|/p - 1 for groups without cyclic subgroups of index p, yielding E(A_5) <= 89 since p = 2 and |A_5| = 60. Combined with the universal lower bound E(G) >= |G| + d(G) and the known value d(A_5) = 8, this leaves the exact value of E(A_5) open between 68 and 89.

*In Lean:* Can be stated for the alternating group `alternatingGroup (Fin 5)` in Mathlib. The Gao constant `E(A_5)` is the least `l` such that every multiset of size `l` has a 60-element subsequence that can be ordered to product to 1. The Davenport constant `d(A_5) = 8` is already known. Decidable by finite search, though the multiset space is large.

*Note:* referee: vetoed (tractability 1) -- This is simply an instance of Gao's 1996 conjecture for the smallest non-abelian simple group, leaving a wide gap (68 to 89) that is open mathematically and far too large for computational search. With zero-sum theory for non-abelian groups completely absent from Mathlib and no known theoretical route to close the gap, it is wholly intractable for formalization.

### OP-506 · Existence of Proper Growth Rates for Permutation Classes Avoiding Two Patterns

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30369, Question 2.4; the paper does not ask it — *Permutation classes need not have proper growth rates*

Let $\pi_1$ and $\pi_2$ be two finite permutations. Does the permutation class $\operatorname{Av}(\pi_1, \pi_2)$ of all permutations avoiding both $\pi_1$ and $\pi_2$ necessarily have a proper growth rate, that is, does $\lim_{n \to \infty} |\operatorname{Av}_n(\pi_1, \pi_2)|^{1/n}$ exist?

*Why:* Every class avoiding a single pattern has a proper growth rate by superadditivity from sum-closure or skew-closure (Proposition 2.1). The paper shows that proper growth rates fail for an infinitely based class, leaving open whether all finitely based classes have proper growth rates (Question 2.4). The minimal unsettled case is basis size two: avoiding two patterns where neither causes the class to be sum closed or skew closed.

*In Lean:* For any two fixed permutations `p1` and `p2`, define `Av {p1, p2}` as the set of permutations avoiding both patterns. State the existence of `Filter.Tendsto (fun n => (Fintype.card (Av_n {p1, p2}) : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds L)` for some `L : ℝ`. For fixed small permutations, the first terms of the counting sequence can be verified by exhaustive enumeration.

*Note:* referee: vetoed (tractability 1) -- While this isolates the minimal open case ($|\mathcal{B}|=2$) of Question 2.4, it is a major open mathematical problem in permutation patterns. It is currently intractable for Lean formalization because Mathlib lacks the foundations of pattern avoidance and no mathematical route to a solution is known.

### OP-530 · Minimum order of a non-vertex-transitive sharp graph

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.31807, Question 12.1; the paper does not ask it — *Additive energy and Fourier complexity of graphs*

What is the minimum order $N$ of a finite simple graph admitting a sharp cyclic labeling (a labeling $\pi : \mathbb{Z}_N \to V(G)$ whose adjacency matrix Fourier transform has at most one nonzero entry in each row and column) that is not vertex-transitive? In particular, does there exist any even composite order $N \in \{6, 8, 10, 12, 14\}$ admitting a non-vertex-transitive sharp graph, or is $N = 15$ the minimal order overall?

*Why:* The paper proves in Theorem 4.6 that for any odd prime-power order N = p^r, every sharp graph is circulant, hence vertex-transitive. Conversely, Example 4.8 constructs a connected 4-regular sharp graph on N = 15 vertices that is not vertex-transitive, noting that 15 is the minimal odd order for non-transitivity. The paper leaves open the behavior at even composite orders N < 15 (such as N = 6, 8, 10, 12, 14). Characterizing whether any even order N < 15 admits a non-vertex-transitive sharp graph is the immediate next question to determining the exact set of orders where sharpness forces vertex transitivity.

*In Lean:* Stated with `SimpleGraph (ZMod N)` and vertex transitivity defined via `Aut(G)` acting transitively on vertices. Sharpness is defined by the weighted partial permutation condition on `Matrix.fourier (ZMod N) * M * Matrix.fourier (ZMod N)`. For each specific even order N <= 14, testing all regular graphs with M^2 circulant is computationally decidable.

*Note:* referee: scored 2.17 -- An exhaustive computer search over the small even orders N ∈ {6, 8, 10, 12, 14} (e.g. testing the few possible Fourier permutation supports or small graph libraries) would readily settle whether such a graph exists. Because this is essentially a small-case computational search rather than a conceptual problem, its depth and significance are limited.

### OP-536 · Extension of swapping involution to all words for compatible pattern pairs with dual tripartitions

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.31967, Theorem 28; the paper does not ask it — *Swapping Compatible Words*

Let Σ be a finite alphabet and let p, q ∈ Σ^k be compatible words (meaning the set of lengths of pp-borders equals that of qq-borders, and the set of lengths of pq-borders equals that of qp-borders). Does there exist a length-preserving involution Φ : Σ^* → Σ^* such that for every word Ω ∈ Σ^* and every index i, Ω has an occurrence of p (respectively q) at position i if and only if Φ(Ω) has an occurrence of q (respectively p) at position i, even when {p, q} has a dual tripartition?

*Why:* Theorem 28 constructs a length-preserving involution Φ swapping occurrences of p and q on the domain W(p,q). When {p,q} has no dual tripartition, W(p,q) is the set of all finite words. However, when {p,q} has a dual tripartition, Theorem 28 only applies to the subset of words that allow coflips. The paper does not resolve whether a swapping involution exists on all finite words in the dual tripartition case.

*In Lean:* In Lean 4, words are `List α`. The property of being compatible is decidable for any two finite lists `p, q : List α`. The involution property `Function.Involutive Φ` and length preservation `(Φ w).length = w.length` are standard Mathlib concepts. Subword occurrence at position `i` is defined by `(drop i w).take k = p`. For fixed small alphabet and pattern pairs with a dual tripartition, the existence of such an involution on words up to a small length bound can be checked by SAT or finite search.

*Note:* referee: scored 2.21 -- Without requiring the involution to be local or structure-preserving, existence on each length n reduces purely to whether the fiber sizes |C_n(S_p, S_q)| and |C_n(S_q, S_p)| match. A computer search on small lengths for the minimal pair {p, q} with a dual tripartition, testing fiber counts for words outside W(p,q), would likely settle or refute this immediately.

### OP-356 · Optimal Discrepancy of Simplices in Dimension d >= 3

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.00375, Thm 1.1; the paper does not ask it — *Optimal discrepancy for triangles*

For each integer $d \ge 3$, does there exist a constant $C_d > 0$ such that for every integer $n \ge 1$ and every finite subset $X \subset \mathbb{R}^d$ of cardinality $n$, there exists a coloring $\chi : X \to \{-1, 1\}$ such that for every simplex $S \subset \mathbb{R}^d$ (the convex hull of $d+1$ points in $\mathbb{R}^d$),
$$ \left| \sum_{x \in X \cap S} \chi(x) \right| \le C_d \, n^{\frac{1}{2} - \frac{1}{2d}} ? $$

*Why:* The paper proves that every n-point set in the plane has combinatorial discrepancy O(n^{1/4}) with respect to the family of all triangles, matching the classical lower bound \Omega(n^{1/4}) for halfplanes. In Euclidean space R^d for d >= 3, the lower bound of \Omega(n^{1/2 - 1/(2d)}) for halfspaces (and thus for simplices) has been known since 1990, but the best known upper bound for simplices remains O(n^{1/2 - 1/(2d)} \sqrt{\log n}), derived from general range spaces of finite VC-dimension. The paper's technique combines prefix halfspace traces with the Fisher information method, but it is applied only in dimension 2 to triangles (which decompose into corners and prefix halfplane traces). Whether every n-point set in R^d for d >= 3 admits a two-coloring with discrepancy O(n^{1/2 - 1/(2d)}) for all simplices remains open.

*In Lean:* In Lean 4, using Mathlib's `Affine.Simplex` or defining a simplex as `convexHull ℝ s` for `s : Finset (EuclideanSpace ℝ (Fin d))` of cardinality $d+1$. The point set is a `Finset (EuclideanSpace ℝ (Fin d))` with `X.card = n`. The coloring is $\chi : X \to \{-1, 1\}$. The existential quantifier for $C_d$ is over `ℝ`. For fixed small $n$ and $d$, the existence of such a coloring is finite and decidable by checking all $2^n$ colorings against the order types of the points.

*Note:* referee: vetoed (tractability 1) -- Removing the \sqrt{\log n} factor for simplices in R^d (d \ge 3) is a celebrated open problem in discrepancy theory, but it is completely intractable here because the mathematics is unresolved and Mathlib lacks geometric discrepancy foundations.

### OP-461 · Exact supremum of 4-partition diameter ratio in dimension 3

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.28828, Thm 2; the paper does not ask it — *A counterexample to Gale's conjecture in $\mathbb{R}^3$*

For any bounded set A ⊂ ℝ³ of positive diameter, let β₄(A) = inf { max_{1 ≤ i ≤ 4} diam(A_i) / diam(A) : A₁ ∪ A₂ ∪ A₃ ∪ A₄ ⊇ A }, and define β_{3,4} = sup { β₄(A) : A ⊂ ℝ³, 0 < diam(A) < ∞ }. Determine the exact value of β_{3,4}, which is known to satisfy 0.88928 < β_{3,4} ≤ 0.9654.

*Why:* Gale conjectured in 1953 that the Euclidean unit ball in R^3 maximizes the 4-partition diameter ratio β_4(A) among all bounded sets A in R^3, with optimal value sqrt((3+sqrt(3))/6) ≈ 0.88807. This paper refutes that conjecture by constructing a 101-point set V in R^3 with β_4(V) > 0.88928. On the other hand, the best known upper bound for all subsets of unit diameter in R^3 is β_{3,4} ≤ 0.9654. The exact value of the supremum β_{3,4} remains open.

*In Lean:* In Lean 4, this requires defining the Euclidean diameter of subsets of `EuclideanSpace ℝ (Fin 3)` using `Metric.diam`, the infimum of the maximum part diameter over 4-coverings of A, and taking the supremum over all bounded non-empty subsets A. While the supremum over all subsets is noncomputable, bounding the diameter ratio β_4(V) for a fixed finite set V from below reduces to showing that a threshold distance graph has chromatic number at least 5, which is decidable by SAT solving.

*Note:* referee: vetoed (tractability 1) -- This is completely intractable for formalization: the exact value is a wide-open problem with no conjectured extremizer, and an unknown constant cannot even be stated as a Lean equality theorem. A realistic formal goal would instead be to certify the lower bound β₄(V) > 0.88928 on the explicit 101-point set or formalize a known upper bound.

### OP-204 · Asymptotic density of ascent vertices in the greedy difference permutation

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.15860, Lemma 1; the paper does not ask it — *A note on the Slater$\unicode{x2013}$V\'elez permutation*

Let $(a_n)_{n \ge 1}$ be the permutation of the positive integers $\mathbb{N}$ defined by $a_1 = 1$, $a_2 = 2$, and for $n \ge 2$, $a_{n+1}$ is the least unused positive integer such that $|a_{n+1} - a_n| \notin \{|a_k - a_{k-1}| : 2 \le k \le n\}$. For each $v \in \mathbb{N}$, let $s(v)$ denote the term immediately following $v$ in $(a_n)_{n \ge 1}$, and let $A(X) = \#\{v \in \mathbb{N} : v \le X \text{ and } s(v) > v\}$. Does the limit $\lim_{X \to \infty} \frac{A(X)}{X}$ exist, and if so, is it equal to $1/2$?

*Why:* Lemma 1 of arXiv:2610.15860 establishes that for any permutation of $\mathbb{N}$ with distinct consecutive absolute differences, the ascent excess $A(X) - X/2$ is unbounded above. Theorem 1 relies on this by showing that omitting any difference would force $A(X) \le X/2 + C$. This identifies $X/2$ as the critical baseline for $A(X)$. While $A(X) - X/2$ cannot remain bounded above by a constant, it remains open whether the normalized proportion $A(X)/X$ converges to $1/2$ as $X \to \infty$ (meaning ascents and descents each have asymptotic density $1/2$), or whether $A(X)/X$ has limit superior strictly greater than $1/2$.

*In Lean:* In Lean 4, $A(X)$ is defined as `(Finset.filter (fun v => v < s v) (Finset.Icc 1 X)).card`. Using Mathlib filters and real analysis, the convergence statement is `Filter.Tendsto (fun X : ℕ => (A X : ℝ) / (X : ℝ)) Filter.atTop (nhds (1/2 : ℝ))`. Finite values of $A(X)$ can be evaluated by `#eval` on a computable mirror.

*Note:* referee: vetoed (significance 1) -- A quick check on small values (e.g. X ≤ 20) refutes the guess that the limit is 1/2: descents occur only at the peaks of the 3-step cycle {7, 14, 20}, giving A(20)/20 = 17/20 = 0.85, far above 1/2. The question naively conflates the universal lower-bound baseline X/2 from Lemma 1 with the actual asymptotic density of the Slater–Vélez permutation.

### OP-206 · Sharp logarithmic upper bound for the equivalence covering number of cycle powers on the full order range

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.15635, Theorem 1.4; the paper does not ask it — *Covering powers of cycles with equivalence subgraphs*

Let $k \ge 1$ and $n \ge 2k + 2$ be integers. Let $C_n^k$ denote the $k$th power of the $n$-vertex cycle graph $C_n$, and let $\operatorname{eq}(C_n^k)$ be its equivalence covering number (the minimum number of equivalence subgraphs of $C_n^k$ whose edge sets cover all edges of $C_n^k$). Is it true that $\operatorname{eq}(C_n^k) \le 2 + \lceil\log_2(k+1)\rceil$ for all $k \ge 1$ and all $n \ge 2k + 2$?

*Why:* Theorem 1.2 proves that eq(C_n^k) <= 1 + 2*ceil(log_2(k+1)) for all n >= 2k+2. Theorem 1.4 improves the upper bound to 2 + ceil(log_2(k+1)) when n >= (k+1)*max{41, 5*ceil(log_2(k+1))}. It remains open whether the sharper upper bound eq(C_n^k) <= 2 + ceil(log_2(k+1)) holds across the entire range n >= 2k+2.

*In Lean:* Expressed as a universal statement over `n, k : ℕ` with `2 * k + 2 ≤ n` that `eq (cyclePower n k) ≤ 2 + Nat.clog 2 (k + 1)`. For any small concrete pair (k, n), the upper bound can be verified by computational search (`decide`).

*Note:* referee: scored 2.00 -- Quantified more widely than the paper's interest: the question pushes the upper bound all the way down to n >= 2k+2, where boundary wrap-around effects dominate and the cyclic block machinery of Theorem 1.4 breaks down. It would be much better posed by asking for the true threshold n_0(k) where the sharper bound takes effect.

### OP-222 · Tight maximum length of improving flip sequences in (2,2,2)-MCA

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.16898, Theorem 2; the paper does not ask it — *Exponential Local Search in Bounded-Occurrence MAX-CSP*

For each positive integer n, let L(n) denote the maximum length of a strictly improving sequence of single-variable flips in a (2,2,2)-MCA instance on n Boolean variables with arbitrary real constraint weights. Theorem 2 establishes L(n) <= 3n^2 + 4n. Does there exist an infinite family of instances with strictly improving flip sequences of length Omega(n^2), and what is the exact value or asymptotic limit of L(n) / n^2 as n -> infty?

*Why:* Theorem 2 proves that every strictly improving flip sequence in (2,2,2)-MCA has length at most 3n^2 + 4n (and at most (n+1 choose 2) on trees), but does not determine whether quadratic lower bounds Theta(n^2) can be achieved or what the tight leading coefficient is.

*In Lean:* Let L(n) be the maximum length of a strictly improving flip sequence over all pseudo-Boolean functions F : (Fin n -> Bool) -> Real with multilinear degree <= 2 and variable degree <= 2. For small n (e.g. n = 2, 3, 4), L(n) is computable by solving a finite set of linear feasibility problems over weight vectors.

*Note:* referee: scored 2.17 -- The existence of an Omega(n^2) family is already settled by path instances achieving (n+1 choose 2) flips. Asking for the exact asymptotic limit of L(n)/n^2 is open-ended and cannot be formalized in Lean without conjecturing a specific constant or bound.

### OP-247 · Three-fold restricted sumset covering threshold in elementary 2-groups

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.14496, Theorem 2.10; the paper does not ask it — *When Do Restricted Sumsets Cover a Finite Abelian Group?*

For the elementary abelian 2-group $G = (\mathbb{Z}/2\mathbb{Z})^r$ with $r \ge 4$, is it true that every subset $A \subseteq G$ of cardinality $|A| \ge 2^{r-1} + 2$ satisfies $\Sigma_3(A) = G$?

*Why:* For even-order abelian groups, Roth and Lempel established that $|A| > |G|/2$ forces $\Sigma_k(A) = G$ for all $4 \le k \le |A| - 4$, and for $k = 3$ except when $G \cong C_2^r$ or $C_4 \oplus C_2^{r-1}$. For $G = C_2^r$, an affine hyperplane not containing 0 has size $2^{r-1} = |G|/2$ and its 3-fold sums remain inside the hyperplane, so $|A| \ge 2^{r-1} + 1$ is necessary. Determining the exact threshold for $\Sigma_3(A) = C_2^r$ remains open.

*In Lean:* In Lean 4, let `G := Fin r → ZMod 2` for `r : ℕ` with `r ≥ 4`. For `A : Finset G`, let `Sigma_3 A` be the set of sums of 3-element subsets of `A`. The question asks for the minimum `s` such that `A.card ≥ s` implies `Sigma_3 A = Finset.univ`, and specifically whether `s = 2^(r-1) + 2`. For fixed $r = 4, 5$, this can be checked exhaustively by `#eval` or `decide`.

*Note:* referee: vetoed (novelty 1, depth 1, known theorem) -- This is an established folklore result that follows in three lines: translating by g shows that g ∉ \Sigma_3(A) if and only if (A + g) \ {0} is sum-free in (Z/2Z)^r. Since sum-free sets in (Z/2Z)^r have size at most 2^{r-1}, |A| \ge 2^{r-1} + 2 forces \Sigma_3(A) = G immediately.

### OP-277 · Threshold order for partial Latin square avoidance by a principal isotope

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.20008, Theorem 1, Sec. 4; the paper does not ask it — *Avoiding a partial Latin square with an isotope of a given Latin square*

What is the minimum integer $n_0$ such that for all integers $n \ge n_0$, every partial Latin square $P$ of order $n$ can be avoided by some principal isotope of any given Latin square $L$ of order $n$? Specifically, does every partial Latin square of order 4 admit an avoiding principal isotope of every Latin square of order 4 (that is, is $n_0 = 4$)?

*Why:* Theorem 1 proves that for all sufficiently large n, every partial Latin square of order n can be avoided by a principal isotope of any given Latin square of order n. Section 4 demonstrates that n = 3 fails, because there exists an order-3 partial Latin square that is not avoided by any Latin square of order 3. However, the paper leaves open the exact threshold n_0 above which the avoidance property holds for all partial Latin squares, leaving n = 4 as the first open case.

*In Lean:* Define `IsPartialLatinSquare (n : ℕ) (P : Fin n → Fin n → Option (Fin n))` requiring injectivity of `some` entries across rows and columns. Avoidance requires finding `π, ρ : Equiv.Perm (Fin n)` such that `∀ i j s, P i j = some s → L (π i) (ρ j) ≠ s`. For n = 4, this is a finite property over finite types, decidable by computation on the finite domain of partial Latin squares and Latin squares of order 4.

*Note:* referee: scored 2.17 -- The case n = 4 is an exhaustive search over the 576 Latin squares of order 4, easily settled by a SAT or integer programming formulation on just 64 variables. Before posing n_0 = 4 as a research problem, small cases (n = 4, 5) should be tested computationally to see whether a counterexample like the one for n = 3 persists.

### OP-399 · Translational tiling of canonical column sets for order-32 Hadamard matrices of binary rank 8

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.24022, Remark 7.2; the paper does not ask it — *Fuglede's conjecture holds in $\mathbb{F}_2^7$*

Let $H$ be a real Hadamard matrix of order 32 whose dephasing $L$ (the binary matrix defined by $(-1)^{L_{ij}} = H_{ij} H_{i0} H_{0j} H_{00}$) has binary rank $r = 8$ over $\mathbb{F}_2$. Let $C$ be an $8 \times 32$ binary matrix whose rows form a basis of the row space of $L$. Do the 32 columns of $C$ (viewed as a subset $E_C \subseteq \mathbb{F}_2^8$) tile $\mathbb{F}_2^8$ by translations, for both $H$ and its transpose $H^\mathsf{T}$?

*Why:* The paper proves that all 16 equivalence classes of order-32 Hadamard matrices of dephased binary rank at most 7 yield canonical column sets that tile F_2^r in both orientations (Proposition 6.1). According to the rank distribution of order-32 Hadamard matrices (Table 6.2), there are exactly 150 additional classes of dephased rank 8. By the projection and lifting correspondence (Lemma 5.2), determining whether the canonical column sets of these 150 rank-8 classes tile F_2^8 in both orientations would completely resolve the size-32 spectral-to-tile implication in F_2^8.

*In Lean:* In Lean 4, a dephased binary log-Hadamard matrix can be represented as `Matrix (Fin 32) (Fin 32) (ZMod 2)`. Its canonical column set is the image of the columns in `Fin 8 → ZMod 2` under a row-basis projection. Tiling by translations is a `Prop` asserting the existence of `T : Finset (Fin 8 → ZMod 2)` of size $2^8 / 32 = 8$ such that all 256 sums $e + t$ are distinct. For any given matrix, this is a finite decidable check that can be verified by `decide` on an explicit certificate.

*Note:* referee: scored 2.17 -- This is a finite computational check that should be settled by an automated search over the 150 order-32 Hadamard classes of dephased rank 8 rather than posed as an open formalization target. A SAT or ILP solver searching for size-8 tiling complements in F_2^8 will either produce explicit certificates or readily find a counterexample.

### OP-435 · Exact Value of the Frankl-Ota-Tokushige Parameter b(3)

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.28029, Sec. 1, after (2); the paper does not ask it — *Intersecting families with large covering number - On a conjecture of Frankl, Ota, and Tokushige*

For an integer $t \ge 2$, let $b(t)$ denote the minimum over all positive integers $k$, all $k$-uniform intersecting hypergraphs $\mathcal{F}$ with covering number $\tau(\mathcal{F}) = t$, all partitions $\mathcal{F} = \mathcal{F}_1 \cup \dots \cup \mathcal{F}_t$, and all pairwise disjoint non-empty sets $X_1, \dots, X_t$ such that $X_i \subseteq \bigcap \mathcal{F}_i$ ($1 \le i \le t$), of the quantity $\sum_{i=1}^t (k - |X_i|)$. Does $b(3) = 3$?

*Why:* Frankl, Ota, and Tokushige conjectured $b(t) = \binom{t}{2}$ for all $t \ge 2$, which holds for $t=2$ ($b(2) = 1$). While this paper disproves the conjecture for large $t$, it does not resolve the conjecture for small fixed $t$. In particular, for $t=3$, the upper bound is $\binom{3}{2} = 3$ and the lower bound guarantees $b(3) \ge 2$, leaving the exact value of $b(3)$ open.

*In Lean:* Stated in Lean as $b(3) = 3$ using the definition of $b(t)$. The upper bound $b(3) \le 3$ is certified by the tournament construction on 3 vertices with $k = 3$. The question reduces to deciding whether there exists any $k$-uniform intersecting family with $\tau(\mathcal{F}) = 3$ admitting a 3-core partition with degree sum $\sum_{i=1}^3 (k - |X_i|) \le 2$. Since at most one core can have $k - |X_i| = 0$, the only candidate deficiency sequence is $(0, 1, 1)$, making this a finite combinatorial property testable by SAT or constraint solvers.

*Note:* referee: vetoed (significance 1, novelty 1, depth 1) -- The value b(3) = 3 is not open: any configuration with sum of deficiencies <= 2 forces two parts of deficiency 1 and one of deficiency 0 (an edge), which forces every edge in the hypergraph to share a single vertex, implying tau(F) = 1. Thus b(3) >= 3, matching the known upper bound.

### OP-440 · Simultaneous presence of series and parallel pairs in minimum matroid counterexamples

- **topic** combinatorics · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.27706, Theorem 5.9(ii); the paper does not ask it — *On minimum-size matroid counterexamples to the multiplicative Merino--Welsh inequality*

Let $M$ be a minimum-size loopless and coloopless matroid counterexample to the multiplicative Merino-Welsh inequality $T_M(2,0)T_M(0,2) \ge T_M(1,1)^2$. Can $M$ simultaneously contain at least one two-element parallel class (a 2-element circuit) and at least one two-element series class (a 2-element cocircuit)?

*Why:* Theorem 5.9(ii) proves that every element of a minimum-size loopless and coloopless counterexample $M$ belongs to either a two-element parallel class or a two-element series class, partitioning $E(M)$. In the known counterexample $U_{31,21}^{(2)}$, every element belongs to a parallel pair and no series pairs exist. The paper leaves open whether every minimum-size counterexample must be pure (consisting exclusively of parallel pairs, or dually of series pairs), or whether mixed counterexamples with both parallel pairs and series pairs can achieve minimum size.

*In Lean:* Using `Mathlib.Combinatorics.Matroid`, define the collection of 2-circuits and 2-cocircuits of a matroid $M$. For a counterexample $M$ minimizing $|E(M)|$, state whether there exist two elements $e_1, e_2 \in E(M)$ such that $e_1$ belongs to a 2-circuit and $e_2$ belongs to a 2-cocircuit.

*Note:* referee: scored 2.77 -- This is a sharp qualitative question that would complete the structural characterization in Theorem 5.9, though pursuing it in Lean 4 is held back by the absence of matroid Tutte polynomial and series-parallel reduction infrastructure in Mathlib.

### OP-246 · Exact covering threshold for short restricted sumsets in finite abelian groups

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.14496, Theorem 1.4; the paper does not ask it — *When Do Restricted Sumsets Cover a Finite Abelian Group?*

Let $k \ge 3$ be an integer. Does there exist a constant $C_k$ depending only on $k$ such that for every finite abelian group $G$ of order $N$ whose least prime divisor $p$ satisfies $p \ge (k+3)/2$, every subset $A \subseteq G$ of cardinality $|A| \ge \alpha_k(N)N + C_k$ satisfies $\Sigma_k(A) = G$, where $\alpha_k(N) = \max_{d \mid N, d > 1} \frac{\lceil (d-1)/k \rceil}{d}$?

*Why:* Theorem 1.4 proves that for $3 \le k \le 2p - 3$ (where $p$ is the least prime divisor of $|G|$), restricted $k$-fold covering $\Sigma_k(A) = G$ holds when $|A| \ge (\alpha_k(N) + \varepsilon)N$ for large $N$. The ordinary $k$-fold critical number is known exactly to be $\alpha_k(N)N + 1$ by Bajnok's theorem. The paper leaves open whether the $\varepsilon N$ error can be reduced to an $O(1)$ additive constant, matching the ordinary sumset phenomenon.

*In Lean:* In Lean 4, given `[AddCommGroup G] [Fintype G]`, define `Sigma_k (A : Finset G) (k : ℕ) : Finset G` as the image under `Finset.sum id` of subsets of `A` of cardinality `k`. Define `alpha_k (N : ℕ) (k : ℕ) : ℚ := (Finset.filter (· > 1) (Nat.divisors N)).sup' ... (fun d => (⌈(d - 1 : ℚ) / k⌉) / d)`. The problem asks whether there exists `C_k : ℕ` such that whenever `p ≥ (k + 3) / 2` is the least prime divisor of `Fintype.card G` and `A.card ≥ alpha_k N * N + C_k`, `Sigma_k A k = Finset.univ`. For fixed small $k$ and $G$, this is decidable by computation.

*Note:* referee: vetoed (tractability 1) -- This asks to replace the \varepsilon N error in Theorem 1.4 with an optimal O_k(1) constant, matching Bajnok's ordinary sumset phenomenon. While a significant question in additive combinatorics, it is completely intractable in Lean at present because Mathlib lacks even the foundational theory of restricted sumsets.

### OP-249 · Existence of Fractional Exponents with Denominator Greater than 2 for Forbidden Configurations

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.13987, Theorem 4; the paper does not ask it — *Forbidding $r$-extension of $C_4$ -- a counterexample of the Anstee-Sali conjecture*

Let $\mathcal{E}$ be the set of real numbers $\alpha \ge 0$ for which there exists a $(0,1)$-matrix $F$ such that $\mathrm{forb}(n, F) = \Theta(n^\alpha)$ as $n \to \infty$.
Theorem 4 shows that all half-integers $r - 1/2$ for $r \ge 4$ belong to $\mathcal{E}$.
Does there exist a $(0,1)$-matrix $F$ such that $\mathrm{forb}(n, F) = \Theta(n^\alpha)$ with $\alpha \notin \frac{1}{2}\mathbb{Z}$?
Specifically, does there exist a $(0,1)$-matrix $F$ such that $\mathrm{forb}(n, F) = \Theta(n^{r - 1/3})$ for some integer $r \ge 2$, or with any denominator $q \ge 3$?

*Why:* Theorem 4 establishes that forb(n, 1_{r-2} x C_4) = Theta(n^{r - 1/2}) for all r >= 4, providing the first known non-integer exponents in forbidden configuration theory (the half-integers 7/2, 9/2, ...). The paper leaves open whether half-integers are the only fractional exponents that can arise, or whether other rational exponents (such as r - 1/s for s >= 3, which arise in Turán numbers of bipartite graphs K_{s,t}) or even irrational exponents can occur as the growth rate of forb(n, F) for a single forbidden configuration F.

*In Lean:* In Lean 4, formalize $\mathrm{forb}(n, F)$ for a binary matrix $F$ as the maximum cardinality of an $n$-rowed simple binary matrix not containing $F$ as a configuration. Define the asymptotic exponent relation using `Filter.atTop` and `Asymptotics.IsBigO` (or existence of constants $c_1, c_2 > 0$ such that $c_1 n^\alpha \le \mathrm{forb}(n, F) \le c_2 n^\alpha$). The question asks for the existence of $F$ such that this holds for some $\alpha \in \mathbb{Q}$ with denominator $q \ge 3$, or $\alpha \notin \frac{1}{2}\mathbb{Z}$. Settling small finite cases is not directly decidable due to the asymptotic nature, though finite evaluations of $\mathrm{forb}(n, F)$ can be computed via SAT solvers.

*Note:* referee: vetoed (tractability 1) -- Determining whether the exponent spectrum contains non-half-integer rationals is a major, natural open question following the refutation of the Anstee-Sali conjecture, but it is an unsolved mathematical problem that currently lacks any foundational matrix-extremal theory in Mathlib.

### OP-266 · Existence of non-cyclic Latin squares achieving the minimum critical set bound

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.18199, Theorem B; the paper does not ask it — *A counting proof for the smallest critical set in a Latin square*

Let n >= 4 be an integer. For a Latin square L of order n, let scs(L) denote the minimum cardinality of a critical set in L. Does there exist a Latin square L of order n that is not isotopic to the cyclic Latin square B_n (defined by B_n(r,c) = (r + c) mod n) such that scs(L) = floor(n^2 / 4)?

*Why:* The paper settles the 1979 Nelder conjecture by proving that min_L scs(L) = floor(n^2 / 4), with equality attained by the cyclic square B_n. However, the author explicitly notes (Section 11, line 885) that the argument does not classify all Latin squares attaining this minimum. For n = 4, the cyclic group has scs = 4 while the Klein four-group has scs = 5. Whether non-cyclic Latin squares can achieve floor(n^2 / 4) for any n >= 4 remains open.

*In Lean:* Define isotopism of Latin squares as equivalence under independent permutations of rows, columns, and symbols. State whether there exists a Latin square L not isotopic to the cyclic Latin square B_n such that scs(L) = floor(n^2 / 4). For small fixed n (e.g. n = 5, 6), this can be verified or refuted computationally by iterating over representative main classes and computing critical sets via SAT or integer linear programming.

*Note:* referee: scored 2.00 -- As quantified for n >= 4, the question is already answered in the negative by the degenerate case n = 4 (V_4 has scs 5 > 4), and exhaustive search over small matrices also refutes n = 5 (the non-cyclic class has scs 7 > 6) and n = 6 (all 11 non-cyclic classes have scs >= 10 > 9). It would be far better formulated as the conjecture that B_n is the unique minimizer up to isotopism for all n >= 4.

### OP-269 · Exact Turán number of linear stars in 4-uniform hypergraphs for odd degree

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15447, Theorem 1.2; the paper does not ask it — *Tur\'an Numbers of Linear Stars and Expanded Trees*

Let k >= 3 be an odd integer. Let L_k^4 denote the 4-uniform linear star with k edges, consisting of k subsets of size 4 that pairwise intersect in a unique common center vertex (having 3k+1 vertices in total). Is it true that for all sufficiently large n, the exact Turán number is ex_4(n, L_k^4) = |L_2(n, 4, k, 1)|? Furthermore, is the unique extremal 4-uniform hypergraph on n vertices up to isomorphism given by the construction L_2(n, 4, k, 1)?

*Why:* Theorem 1.2 determines the exact Turán number ex_r(n, L_k^r) = |L_2(n,r,k,1)| and the unique extremal hypergraph for every odd k >= 3 and every uniformity r >= 5 for sufficiently large n. The case r = 3 was resolved in 1987. For r = 4, prior work in 2023 established the asymptotic bound ex_4(n, L_k^4) \approx k^2 n^2, but left the exact Turán number and extremal hypergraphs open for all k. The proof of Theorem 1.2 does not extend to r=4 because the homogeneous subfamily reduction requires r >= 3p+q+2, which equals 5 for linear stars (p=1, q=0). Hence the exact value for r=4 and odd k remains open and is the unique missing uniformity between r=3 and r >= 5.

*In Lean:* Defined in Lean 4 via 4-uniform hypergraphs on Fin n. The construction L_2(n, 4, k, 1) takes a core graph G_2 \cong 2 K_k on 2k vertices and consists of all 4-element subsets of Fin n whose trace on V(G_2) induces a subgraph with no isolated vertices. For small instances such as k=3, n=7, the maximum number of edges in an L_3^4-free 4-graph can be determined by finite exhaustive search or SAT solving via decide.

*Note:* referee: vetoed (tractability 1) -- A genuine open problem in extremal hypergraph theory isolating the unique missing uniformity between r=3 and r >= 5. However, because the standard reduction method fails at r=4 and Mathlib currently lacks hypergraph Turán theory, it is entirely intractable for formalization at this stage.

### OP-313 · Self-exponentiation poset cancellation for connected infinite posets of finite height

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.20802, Thm 1.1; the paper does not ask it — *Two Short Proofs of the $A^A$ Theorem*

Let A and B be connected partially ordered sets of finite height h ≥ 1, meaning that every chain in A and every chain in B has at most h + 1 elements. Let A^A and B^B denote the partially ordered sets of order-preserving maps from A to A and from B to B, respectively, ordered pointwise (f ≤ g if and only if f(x) ≤ g(x) for all x). If A^A ≅ B^B as partially ordered sets, does it follow that A ≅ B?

*Why:* The paper proves that A^A ≅ B^B implies A ≅ B for finite nonempty posets (Theorem 1.1). Both the interval-averaging and the invariant-based proofs rely on finiteness: the height formula height(X^Y) = |Y| * height(X), component multiplicities, and the homomorphism counting theorem for finite structures. For infinite antichains, cardinal arithmetic collapse can yield isomorphic function posets from non-isomorphic bases; however, for connected infinite posets of finite height h ≥ 1, this cardinality obstruction does not apply, leaving open whether cancellation holds.

*In Lean:* In Lean 4, a partially ordered set of finite height h can be modeled by a type `α` with `[PartialOrder α]` and `[Nonempty α]` satisfying connectedness (the reflexive transitive symmetric closure of comparability has a single equivalence class) and `∀ (c : Finset α), IsChain (· ≤ ·) (c : Set α) → c.card ≤ h + 1`. The function poset `OrderHom α α` carries the pointwise partial order `Pi.partialOrder`. The problem asks whether `Nonempty (OrderHom α α ≃o OrderHom β β) → Nonempty (α ≃o β)`.

*Note:* referee: scored 2.40 -- Removing finiteness without restricting cardinality leaves the question vulnerable to set-theoretic pathologies or standard endomorphism representation gadgets. The lack of infinite poset endomorphism infrastructure in Mathlib makes formal progress currently intractable.

### OP-357 · Optimal Discrepancy Dependence on Number of Vertices for Planar Convex Polygons

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.00375, Thm 5.1; the paper does not ask it — *Optimal discrepancy for triangles*

Does there exist an absolute constant $C > 0$ such that for all integers $n \ge 1$ and all finite subsets $X \subset \mathbb{R}^2$ with $|X| = n$, there exists a coloring $\chi : X \to \{-1, 1\}$ such that for every integer $k \ge 3$ and every convex $k$-gon $P \subset \mathbb{R}^2$ (the convex hull of at most $k$ points),
$$ \left| \sum_{x \in X \cap P} \chi(x) \right| \le C \sqrt{k} \, n^{1/4} ? $$

*Why:* Theorem 1.1 proves that any n-point set in the plane admits a two-coloring with discrepancy O(n^{1/4}) for all triangles (k=3). Since any convex k-gon in the plane can be partitioned into k-2 triangles, applying the triangle inequality to the same coloring immediately implies that the discrepancy for any convex k-gon is at most O(k n^{1/4}). However, this naive bound treats the errors on the triangles as adding up in the worst case. It is open whether the dependence on k can be improved: specifically, whether there exists an absolute constant C > 0 such that every n-point set in the plane has a two-coloring with discrepancy at most C \sqrt{k} n^{1/4} simultaneously for all convex k-gons with k >= 3.

*In Lean:* In Lean 4, a convex $k$-gon in $\mathbb{R}^2$ can be defined as `convexHull ℝ s` for `s : Finset (EuclideanSpace ℝ (Fin 2))` with `s.card ≤ k`. The finite point set $X$ is a `Finset (EuclideanSpace ℝ (Fin 2))` with `X.card = n`. The coloring is $\chi : X \to \{-1, 1\}$, and the sum is over `X.filter (· ∈ P)`. For fixed small $n$ and $k$, this can be framed as a finite verification over the finitely many combinatorially distinct point-polygon configurations.

*Note:* referee: vetoed (significance 1, novelty 1, depth 1) -- Quantifying over all k \ge 3 is fatal: for n points in convex position, taking the majority color class gives a convex k-gon with k \ge n/2 and discrepancy k, refuting C \sqrt{k} n^{1/4} \le C n^{3/4} for all large n (meaningful only if restricted to k \ll n^{1/2}).

### OP-374 · Attainment of the quadratic cover-free threshold at composite plus one: T(5) = 36

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.24442, Corollary 1.2; the paper does not ask it — *A proof of the strong Erd\H{o}s--Frankl--F\"uredi cover-free conjecture*

Let an r-cover-free family on a finite set X be a collection F of nonempty subsets of X such that no member A ∈ F is a subset of the union of any at most r other members in F \ {A}. Let T(r) be the minimum integer n ≥ 1 such that there exists an r-cover-free family of subsets of an n-element set with strictly more than n members. Is T(5) = 36, or equivalently, does there exist a 5-cover-free family of nonempty subsets of a 36-element set containing at least 37 members?

*Why:* The paper proves T(r) ≥ (r+1)² for all r ≥ 1 (Theorem 1.1) and notes that T(r) = (r+1)² when r+1 is a prime power via affine planes (Corollary 1.2). For r = 5, r+1 = 6 is not a prime power, and no affine plane of order 6 exists. The known bounds on T(5) are 36 ≤ T(5) ≤ 49 (the upper bound coming from the affine plane of order 7). Whether T(5) = 36—meaning there exists a 5-cover-free family with more than 36 members on 36 points—remains completely open.

*In Lean:* In Lean 4, define an $r$-cover-free family on `Fin n` using `Finset (Finset (Fin n))`: a family `F` of nonempty subsets is $r$-cover-free if `∀ A ∈ F, ∀ B ⊆ F \ {A}, B.card ≤ r → ¬(A ⊆ B.biUnion id)`. The existence of a 5-cover-free family of size at least 37 on `Fin 36` is a finite combinatorial problem expressible as a Boolean constraint satisfaction problem, decidable in principle by exhaustive search or SAT solving (`decide` on a computable mirror).

*Note:* referee: vetoed (tractability 1) -- Determining whether T(5) = 36 is the natural first open case following the non-existence of an affine plane of order 6, but it is an unresolved open problem in extremal set theory. A naive SAT or computational search is hindered by the vast search space of 37 subsets on 36 elements, and the formalization route in Lean is currently intractable as Mathlib lacks both the theory of cover-free families and the non-existence of order-6 designs.

### OP-378 · Existence of undecorated polycubes in three dimensions with arbitrarily large finite Heesch number

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.24281, Sec. 5, paragraph 1; the paper does not ask it — *The Heesch number in $\mathbb{E}^3$ is unbounded*

For every positive integer h, does there exist an undecorated polycube K in ℝ³ (a connected finite union of closed unit cubes v + [0,1]³ with v in ℤ³) whose Heesch number under full Euclidean isometries (translations, rotations, and reflections) is finite and at least h?

*Why:* The paper proves that finite Heesch numbers in ℝ³ are unbounded by constructing polycubes and decorating their boundary faces with matching bumps and nicks to mechanically force translations. This leaves open whether undecorated polycubes—without boundary notches or protrusions—can achieve arbitrarily large finite Heesch numbers under full Euclidean isometries, or whether rotations and reflections prevent large finite corona counts.

*In Lean:* A polycube in ℤ³ is a finite connected subset S of ℤ³, regarded as the union of unit cubes v + [0,1]³ for v in S. The Heesch number under full Euclidean isometries can be defined combinatorially via grid embeddings or via standard Euclidean coronas. The question asks whether for every h in ℕ, there exists such an undecorated polycube whose Heesch number under full isometries is finite and at least h. For any fixed polycube and small corona depths, corona existence is decidable via SAT solver formulation.

*Note:* referee: vetoed (tractability 1) -- A very natural and significant open question in discrete geometry, as removing boundary decorations is the standard major hurdle in polyform Heesch problems. However, it requires genuine mathematical breakthroughs to avoid parasitic matches under 3D isometries, and Mathlib completely lacks the prerequisite theory of coronas and polycube tilings.

### OP-401 · Complexity of prefix counting for three forbidden offsets

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.23958, Remark 6.5; the paper does not ask it — *Unranking $S$-avoiding permutations with two forbidden offsets*

Let S = {-1, 0, 1}. For a positive integer n and a prefix tuple α = (α_1, ..., α_ℓ) of distinct elements of {1, ..., n} with 0 ≤ ℓ ≤ n satisfying α_i - i - s ≢ 0 (mod n) for all 1 ≤ i ≤ ℓ and all s ∈ S, let #prefix(α) denote the number of permutations π of {1, ..., n} extending α (i.e. π(i) = α_i for all 1 ≤ i ≤ ℓ) that are S-avoiding: π(i) - i - s ≢ 0 (mod n) for all i ∈ {1, ..., n} and all s ∈ S. Is there an algorithm computing #prefix(α) in time polynomial in n, or is the problem #P-hard under polynomial-time Turing reductions?

*Why:* Theorem 5.3 shows that prefix counting for S-avoiding permutations is solvable in O(n^2) arithmetic operations whenever |S| ≤ 2, because the forbidden board graph is 2-regular, so every prefix restriction leaves only paths and cycles whose rook polynomials factor. However, for |S| = 3, each forbidden square has degree 4. Deleting rows and columns under an arbitrary prefix removes vertices from this 4-regular graph, which can potentially generate subgraphs of unbounded treewidth. Because ranking and unranking in lexicographic order polynomial-time reduce to prefix counting (Theorem 2.5), determining whether prefix counting for S = {-1, 0, 1} is in P or #P-hard is the key complexity barrier left open by the paper.

*In Lean:* In Lean 4, `#prefix(α)` can be defined as the cardinality `Finset.card` of the filter of `Equiv.Perm (Fin n)` extending `α` and avoiding S. This is computable for every n and α, and decidable by exhaustive evaluation on `Finset.univ` for small n. The computational complexity question concerns whether this function belongs to FP or is #P-hard under Turing reductions, which could be framed via reduction from counting matchings in bipartite graphs of maximum degree 3.

*Note:* referee: vetoed (novelty 1, tractability 1) -- The reader's rationale is flawed: the forbidden bipartite graph has bandwidth at most 3, so every vertex-deleted subgraph retains treewidth at most 4, meaning the rook polynomial and #prefix(α) are computable in polynomial time via standard transfer matrices / DP. Moreover, formalizing complexity dichotomies involving #P-hardness and Turing reductions is completely out of scope for Mathlib.

### OP-434 · Order of Growth of the Minimization Parameter b(t)

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.28029, Theorem 1.1; the paper does not ask it — *Intersecting families with large covering number - On a conjecture of Frankl, Ota, and Tokushige*

For an integer $t \ge 2$, let $b(t)$ denote the infimum over all positive integers $k$, all $k$-uniform intersecting hypergraphs $\mathcal{F}$ with covering number $\tau(\mathcal{F}) = t$, all partitions of $\mathcal{F}$ into $t$ subfamilies $\mathcal{F}_1, \dots, \mathcal{F}_t$, and all pairwise disjoint non-empty subsets $X_1, \dots, X_t$ satisfying $X_i \subseteq \bigcap \mathcal{F}_i$ ($1 \le i \le t$), of the quantity $\sum_{i=1}^t (k - |X_i|)$. Does there exist a real constant $C > 0$ such that $b(t) \le C t^{3/2}$ for all $t \ge 2$?

*Why:* Theorem 1.1 establishes $(2/3^{3/4})t^{3/2} - O(t) \le b(t) \le 2\sqrt{2}t^{3/2}\sqrt{\log t} + O(t^{3/2})$, disproving the Frankl--Ota--Tokushige conjecture that $b(t) = \binom{t}{2}$. The paper leaves open whether the $\sqrt{\log t}$ factor in the upper bound is an artifact of the random block construction or whether $b(t) = \Theta(t^{3/2})$.

*In Lean:* Can be formalized in Lean using Mathlib's `Finset` and `Combinatorics.SetFamily.Intersecting`. The covering number $\tau(\mathcal{F})$ is the minimum cardinality of a set intersecting every edge of $\mathcal{F}$. The minimization parameter $b(t)$ is defined as the infimum of $\sum_{i=1}^t (k - |X_i|)$ over all tuples $(k, \mathcal{F}, (\mathcal{F}_i)_{i=1}^t, (X_i)_{i=1}^t)$ satisfying the uniformity, intersection, partition, and core conditions. The question is stated as $\exists C > 0, \forall t \ge 2, b(t) \le C \cdot t^{3/2}$.

*Note:* referee: vetoed (tractability 1) -- A natural and important open problem arising from the gap in Theorem 1.1, but closing the sqrt(log t) factor requires an unsolved breakthrough in extremal hypergraph constructions, making it currently intractable for formalization.

### OP-472 · Commonality of Higher Apices of Sidorenko Graphs with Edge-Vertex Deficit One

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.29469, Remark 3.4; the paper does not ask it — *An entropy proof of the commonality of apices of trees*

Let $H$ be a finite simple graph (possibly disconnected and containing cycles) with the Sidorenko property, such that $e(H) = v(H) - 1$. For an integer $k \ge 6$, let $H^{+k}$ denote the $k$-apex of $H$, obtained by adding $k$ pairwise non-adjacent vertices each adjacent to every vertex of $H$. Is $H^{+k}$ common, i.e., does $t(H^{+k}, W) + t(H^{+k}, 1-W) \ge 2^{1-e(H^{+k})}$ hold for every graphon $W$?

*Why:* Král’, Krnc and Lamaison (2024) proved that H^{+k} is common for every Sidorenko graph H with e(H) = v(H) - 1 when 1 <= k <= 5, even if H is disconnected and contains cycles. Chen (2026) extends this to all k >= 1 for trees and forests with average degree at least one, but explicitly notes in Remark 3.4 that the entropy forest-gluing technique requires acyclicity and cannot handle bases with cycles such as C_4 \sqcup K_1. Hence the question for disconnected Sidorenko graphs with cycles and e(H) = v(H) - 1 remains open for k >= 6.

*In Lean:* Requires defining graphons, homomorphism densities, and the Sidorenko property. The base graphs H and apex extensions H^{+k} are defined as simple graphs. Concrete counterexample searches for small graphs such as (C_4 \sqcup K_1)^{+6} can be approximated by semidefinite programming or flag algebras, but general commonality is not decidable by computation.

*Note:* referee: vetoed (tractability 1) -- This question targets a technical boundary artifact of earlier techniques ($e(H) = v(H) - 1$ with cycles, such as $C_4 \sqcup K_1$) that should first be tested numerically against small block graphons. More critically, Mathlib completely lacks graphon theory, integration of graph limits, and homomorphism densities, making both stating and proving this question currently intractable in Lean.

### OP-500 · Linear Dependence on k in Sample Complexity for Testing k-Colorability

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.31489, Theorem 1.1; the paper does not ask it — *Near-Optimal Bounds for Testing k-Colorability*

Does there exist an absolute constant C > 0 such that for every integer k ≥ 2 and every ε > 0, the sample complexity of testing k-colorability in the dense graph model satisfies S_k(ε) ≤ C · (k / ε)?

*Why:* The paper establishes the upper bound S_k(ε) = O((k log k)/ε), improving the previous O((k log(1/ε))/ε) and matching the optimal Θ(1/ε) dependence on ε for fixed k. However, the dependence on k has an extra log k factor compared to the conjectured linear or sublinear bounds. Eliminating the log k factor to achieve O(k/ε) is the natural next milestone.

*In Lean:* In Lean 4, formalize the existence of an absolute constant C > 0 such that for any integer k ≥ 2, real ε > 0, and any finite simple graph G on n vertices that is ε-far from being k-colorable, sampling ⌈C * k / ε⌉ vertices uniformly at random yields a non-k-colorable induced subgraph with probability at least 2/3. Small finite instances with fixed k, n, q could in principle be checked by exhaustive enumeration.

*Note:* referee: vetoed (tractability 1) -- While removing the log k factor to achieve O(k/ε) sample complexity is a natural and well-motivated open problem in dense graph property testing, it is mathematically open and currently intractable for Lean formalization since Mathlib lacks the foundational theory of property testing and randomized graph algorithms.

### OP-507 · Characterization of Parabolic Triple Cosets that form Bruhat Intervals

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.31602, Sec. 2, after Theorem 2.3; the paper does not ask it — *Triple parabolic cosets have unique Bruhat minima*

Let (W, S) be a finite Coxeter system, let I, J, K ⊆ S, and let u, v ∈ W. Under what necessary and sufficient conditions on the quintuple (I, u, J, v, K) is the parabolic triple coset W_I u W_J v W_K equal to the Bruhat interval [min(W_I u W_J v W_K), max(W_I u W_J v W_K)]? In particular, for the symmetric group W = S_n, can this condition be decided in polynomial time in n?

*Why:* While finite parabolic double cosets W_I w W_J are always Bruhat intervals (Theorem 2.1), the authors prove that parabolic triple cosets W_I u W_J v W_K always have a unique Bruhat minimum and maximum (Theorems 2.2 and 2.3), yet fail in general to be Bruhat intervals, giving the counterexample s_2 W_{{s_1}} s_2 in S_3. They leave completely open the problem of characterizing which triple cosets form Bruhat intervals.

*In Lean:* In Lean 4, once the strong Bruhat order on Coxeter systems is defined, a set s : Set W is an interval via `∃ u v : W, s = Set.Icc u v`. For finite Coxeter groups such as Fin n ≃ Fin n (the symmetric group), whether W_I u W_J v W_K is an interval is decidable by finite computation.

*Note:* referee: vetoed (tractability 1) -- As phrased, this is an open-ended characterization problem and a computational complexity question rather than a formalizable Lean proposition. To make this tractable for formalization, one would need a concrete conjectural condition (e.g. an explicit pattern avoidance or Coxeter diagram condition on the quintuple) to state and verify as a Lean theorem.

### OP-479 · Linear Bound on Minor-Minimal Matroids Containing a 4-Connected Set

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.29979, Thm 1.3; the paper does not ask it — *On $k$-connected Sets in Matroids*

Does there exist an absolute constant $C > 0$ such that for every finite matroid $M$ and every $4$-connected set $Z \subseteq E(M)$ with $|Z| \ge 4$, if $M$ is minor-minimal with respect to having $Z$ as a $4$-connected set (that is, for every element $x \in E(M) \setminus Z$, the set $Z$ is not $4$-connected in $M \setminus x$ and not $4$-connected in $M / x$), then $|E(M)| \le C |Z|$?

*Why:* arXiv:2610.29979 proves that for $k = 3$, every minor-minimal matroid $M$ containing a $3$-connected set $Z$ with $|Z| \ge 4$ satisfies $|E(M)| \le 3|Z| - 4$, which is linear in $|Z|$. The paper leaves open whether for $k = 4$, the maximum size $|E(M)|$ remains bounded by a linear function of $|Z|$ or can grow superlinearly.

*In Lean:* Stated as an existential statement: `∃ C : ℝ, ∀ (M : Matroid α) [Fintype α] (Z : Finset α), IsMinorMinimal4Connected M Z → (M.E : Finset α).card ≤ C * Z.card`. The predicate `IsMinorMinimal4Connected` relies on the connectivity function λ_M and deletion/contraction minors in Mathlib.

*Note:* referee: scored 2.77 -- The lower bound |Z| ≥ 4 is carried over directly from the k = 3 result; for k = 4, a non-trivial separation dividing Z requires at least 3 elements on each side, making the 4-connectivity condition vacuous for |Z| < 6 (or |Z| < 8 depending on the convention). The problem only becomes meaningful for |Z| ≥ 6, and any formalization currently lacks the underlying matroid connectivity theory in Mathlib.

### OP-534 · Vanishing density of maximum triangle-free sets in Hamming graphs at odd distances

- **topic** combinatorics · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.32789, Sec. 6, open question 3; the paper does not ask it — *Triangle-Free Sets in Exact-Distance Hamming Graphs*

Let q ≥ 3 and r ≥ 3 be fixed integers with r odd. For n ≥ r, let T_q(n, r) be the maximum cardinality of a subset A ⊆ [q]^n inducing a triangle-free subgraph in the Hamming graph of exact distance r. Is lim_{n → ∞} T_q(n, r) / q^n = 0 for all fixed q ≥ 3 and odd r ≥ 3?

*Why:* The paper proves that controlling triangles directly avoids the polynomial decay of independent sets at ternary distance 3, yielding density Ω(log log n / log n). For general odd r ≥ 3 and alphabet sizes q ≥ 3, the best upper bounds from coordinate counting remain constant density. Whether the density vanishes is open across all odd r ≥ 3.

*In Lean:* For fixed q ≥ 3 and odd r ≥ 3, let T_q(n, r) be the maximum size of a triangle-free vertex set in the distance-r Hamming graph on [q]^n. The statement is Filter.Tendsto (fun n : ℕ => ((T_q q n r : ℝ) / (q : ℝ)^n)) Filter.atTop (nhds 0).

*Note:* referee: vetoed (tractability 1) -- Extending the paper's open question from ternary distance 3 to general odd r and q ≥ 3 is natural, but determining whether the asymptotic density vanishes is a wide-open problem with an enormous gap between the Ω(log log n / log n) lower bound and constant upper bounds. It is currently intractable for Lean formalization as Mathlib lacks the necessary extremal combinatorics and Fourier/container machinery.

### OP-227 · Two-way communication lower bound for the coin problem in the low-error regime

- **topic** communication · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.16830, Theorem 1.2; the paper does not ask it — *The Communication Complexity of the Coin Problem*

Does every randomized two-player communication protocol (with an arbitrary number of communication rounds) that solves the coin problem on at most $n$ coins with success probability at least $1 - \delta$ require $\Omega(\log(1/\delta))$ bits of communication, for error parameter $\delta \in [n^{-0.1}, 1/4)$?

*Why:* Theorem 1.2 establishes that one-way randomized protocols for Coin_n with error delta require Omega(log(1/delta)) bits, using a fooling-set argument specific to one-way messages. In the multi-round setting, Theorem 1.4 characterizes the cost only for constant error delta = 1/100, leaving open whether two-way communication can reduce the log(1/delta) term or if Omega(log(1/delta)) communication is mandatory even with unbounded rounds.

*In Lean:* State using `CommunicationComplexity.PrivateCoin.Protocol` or interactive protocol definitions over input types `CoinTape a` and `CoinTape b` for $a, b \le n$. The question asks whether for any protocol $p$ achieving `ApproxComputes` within error $\delta$, the communication cost of $p$ is bounded below by $c \log(1/\delta)$ for a universal constant $c > 0$.

*Note:* referee: vetoed (tractability 1) -- The question reasonably asks whether the one-way lower bound of Theorem 1.2 extends to arbitrary multi-round protocols, but it is currently intractable for Lean formalization because Mathlib completely lacks the theory of communication complexity. Moreover, the range parameter is uncalibrated: $[n^{-0.1}, 1/4)$ is empty for all $n \le 4^{10} \approx 10^6$, so the statement must be restricted to sufficiently large $n$ to be non-vacuous.

### OP-228 · Optimal round dependence for the multi-round coin problem

- **topic** communication · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.16830, Theorem 1.4; the paper does not ask it — *The Communication Complexity of the Coin Problem*

For an integer $r \ge 2$, what is the optimal dependence on $r$ in the randomized $r$-round communication complexity of solving the two-player coin problem on $n$ coins with error probability at most $1/100$, closing the factor $r^3 \log r$ gap between the upper bound $O((\log\log n)^{1/r} \cdot r \log r)$ and lower bound $\Omega((\log\log n)^{1/r}/r^2)$?

*Why:* Theorem 1.4 proves an upper bound of $O((\log\log n)^{1/r} \cdot r \log r)$ bits and a lower bound of $\Omega((\log\log n)^{1/r}/r^2)$ bits for randomized $r$-round protocols achieving error at most 1/100. While tight up to polynomial factors in $r$ for constant $r$, there is an $r^3 \log r$ gap in the round dependence when $r$ is a function of $n$.

*In Lean:* State in terms of $r$-round communication protocols for computing the majority of $a + b$ independent fair coin tosses. The bounds can be formalized as relations between the communication cost $C(r, n)$, the number of rounds $r$, and the input size parameter $n$.

*Note:* referee: vetoed (tractability 1) -- This is posed as an open-ended question ('what is the optimal dependence') rather than a formalizable proposition or conjecture, so it cannot even be stated as a theorem in Lean without guessing the exact bound. Closing this $r^3 \log r$ gap is an unsolved research problem in complexity theory, and Mathlib currently contains none of the underlying communication complexity foundations.

### OP-355 · Communication Complexity Gap for Symmetric Boolean Functions in Multiparty PSM

- **topic** communication · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.21216, Section 1.1, Theorems 2 and 3; the paper does not ask it — *On the Complexity of Symmetric Boolean Functions in Multiparty Private Simultaneous Messages*

Let f : {0, 1}^n → {0, 1} be a symmetric Boolean function (depending only on the Hamming weight of the input). In the multiparty Private Simultaneous Messages model where each of n parties holds one input bit, does every symmetric Boolean function admit a perfectly correct, perfectly private PSM protocol with total communication complexity O(n log^k n) for some constant k, or does there exist an infinite family of symmetric Boolean functions requiring communication complexity Ω(n^c) for some c > 1?

*Why:* The paper proves that every symmetric Boolean function on n bits has a perfectly private PSM protocol of total communication O~(n^{3/2}) (Theorem 3), and a support-private protocol of communication O~(n) (Theorem 5). For lower bounds under support privacy, it proves Ω(n log n) for Majority and Exact Majority (Theorem 2). This leaves a gap between Ω(n log n) and O~(n^{3/2}) for general symmetric Boolean functions under perfect privacy. It is open whether every symmetric Boolean function can be computed with communication O(n polylog n) under perfect privacy, or whether some symmetric Boolean function requires Ω(n^c) for some c > 1 (e.g. c = 3/2).

*In Lean:* Formalized in Lean 4 by defining symmetric Boolean functions f : (Fin n → Bool) → Bool invariant under Perm (Fin n), or equivalently functions g : Fin (n + 1) → Bool applied to the Hamming weight. The communication complexity C(f) is the minimum over perfectly private, perfectly correct n-party PSM protocols of the maximum total transcript length in bits. The problem asks whether sup_{f symmetric} C(f) = O(n polylog n) or Ω(n^c) for some c > 1. Alphabet lower bounds for concrete small n can be verified computationally via SMT/SAT solvers.

*Note:* referee: vetoed (tractability 1) -- This poses a genuine open problem in theoretical computer science—closing the gap between O~(n^{3/2}) and Ω(n log n) for symmetric PSM protocols. It is completely intractable for Lean formalization currently, as Mathlib entirely lacks the framework for multiparty PSM and solving the question requires breakthrough techniques in communication complexity.

### OP-515 · Decomposition of Eight-Variable Quartic Counterexample into Three Bent Functions

- **topic** cryptography · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.32239, Thm 4.2; the paper does not ask it — *A counterexample to Tokareva's conjecture on sums of two bent functions*

Let f₈ : F₂⁸ → F₂ be the Boolean function defined by f₈(x₁, ..., x₈) = x₁ x₂ (x₃ x₄ + x₅ x₆ + x₇ x₈). Can f₈ be expressed as the sum f₈ = b₁ + b₂ + b₃ of three bent functions b₁, b₂, b₃ : F₂⁸ → F₂?

*Why:* Theorem 4.2 shows that f₈ cannot be expressed as the sum of two bent functions on F₂⁸, disproving Tokareva's conjecture that every Boolean function of degree at most n/2 is a sum of two bent functions. For n = 8, every cubic function is known to be the sum of at most four bent functions (Tokareva 2014) and in fact two bent functions experimentally. Since f₈ has degree 4, it requires at least three bent functions. The paper leaves open whether f₈ (or any Boolean function of degree at most 4 on F₂⁸) can be expressed as the sum of three bent functions.

*In Lean:* Represented on `(Fin 8 → ZMod 2) → ZMod 2`. A Boolean function `b` is bent if for all `ω`, `|∑ x, (-1 : ℤ)^(ZMod.val (b x + ∑ i, x i * ω i))| = 16`, or equivalently `∀ a ≠ 0, Finset.card (Finset.filter (fun x => b (x + a) - b x = 1) Finset.univ) = 128`. The question asks for the existence of three bent functions `b₁, b₂, b₃` such that `b₁ + b₂ + b₃ = f₈`. This is a finite search over functions on 256 points, decidable in principle by SAT or SMT solvers.

*Note:* referee: scored 2.17 -- This asks about the bent decomposition number of a single isolated 8-variable polynomial, which an SAT or heuristic search could settle by finding an ad hoc witness. To be significant, it would need to address whether any Boolean function requires four bent functions, or establish a general structural decomposition for degree n/2 functions.

### OP-220 · Maximum Nonlinearity of 10-variable Balanced Boolean Functions

- **topic** cryptography · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.17897, Sec. 4, after Open problem 4; the paper does not ask it — *The Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116*

Is the maximum nonlinearity $NLB_{10}$ of balanced Boolean functions in 10 variables equal to 492? Equivalently, does every balanced function $f : \mathbb{F}_2^{10} \to \mathbb{F}_2$ satisfy $nl(f) \le 492$, and does there exist a balanced function achieving 492?

*Why:* The paper determines NLB_8 = 116 and highlights that the next open even dimension is 10 variables, noting that a similar polar rank analysis could be pursued for 10 or more variables. For n=5, since NLB_5 = 12, Dobbertin's recursion predicts NLB_10 = 512 - 32 + 12 = 492, whereas Open problem 3 asks if nonlinearity 494 is achievable. Settling whether NLB_10 = 492 is the natural next milestone.

*In Lean:* State as: does there exist a balanced Boolean function f : (Fin 10 -> ZMod 2) -> ZMod 2 with nl(f) = 492, and does every balanced f satisfy nl(f) <= 492? This asks whether the maximum nonlinearity NLB_10 equals 492. Defined using Mathlib's finite types and functions over ZMod 2.

*Note:* referee: vetoed (tractability 1) -- Determining whether NLB_{10} is 492 or 494 is a celebrated open problem in cryptography that is currently out of reach mathematically, let alone for formalization in Lean. A viable Lean project in this area would be formalizing Dobbertin's recursive construction achieving nonlinearity 492 or the n=8 upper bound framework.

### OP-498 · Expected insertion time of O(1/ε) for quadratic probing in open addressing

- **topic** data_structures · **origin** proposed · **tractability** 2/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.31363, Sec. 1, after line 135; the paper does not ask it — *A Sharp Analysis of Fixed Offset Hash Tables*

Consider an open addressing hash table of size $n$ operating under quadratic probing, where each element with hash $h(x) \in \mathbb{Z}/n\mathbb{Z}$ probes slots $(h(x) + i^2) \bmod n$ for $i = 0, 1, \dots, n-1$. Under a uniformly random hash function $h : U \to \mathbb{Z}/n\mathbb{Z}$, when $t = \lfloor (1-\epsilon)n \rfloor$ keys have been inserted into an initially empty table (with $0 < \epsilon < 1$), is the expected number of probes required to insert the $(t+1)$-th key bounded by $O(\epsilon^{-1})$ as $\epsilon \to 0$, uniformly in $n$?

*Why:* The paper proves that any fixed offset sequence achieves expected insertion time at most 1 + 2ε⁻² at load factor 1 - ε, which is tight for linear probing. However, the authors note that this bound is not tight for quadratic probing. Recent work by Hu et al. (2026) established an ε^{-(1+o(1))} bound for quadratic probing when ε > 1/√(log n), approaching the conjectured O(ε⁻¹) bound. The longstanding conjecture that quadratic probing achieves expected insertion time O(ε⁻¹) uniformly for all ε ∈ (0, 1) remains open.

*In Lean:* Can be formalized combinatorially in Mathlib without continuous probability. For table size $n$ and quadratic probing offset sequence $r_i = i^2 \pmod n$, an input sequence of length $t$ is represented by $A \in (\text{Fin } n)^t$. An insertion function `insert : List (Fin n) → Fin n → ℕ` simulates open addressing with quadratic probing, returning the probe count for the next element. The average insertion cost is the uniform average over all $(n^{t+1})$ pairs $(A, a_{t+1}) \in (\text{Fin } n)^t \times \text{Fin } n$. The conjecture asserts the existence of an absolute constant $C > 0$ such that for all $n \ge 1$ and $t = \lfloor (1-\epsilon)n \rfloor$ with $0 < \epsilon < 1$, the average probe count is at most $C / \epsilon$. For small concrete $n$, the exact average probe counts are computable rational numbers evaluable by `decide`.

*Note:* referee: scored 2.00 -- The question is quantified more widely than the setting permits: the probe sequence (h(x) + i²) mod n covers at most (n+1)/2 slots for any n, so for ε < 1/2 insertions can fail entirely and the expected probe count is undefined. To be meaningful, it must specify a full-permutation probing sequence (such as triangular numbers modulo 2^k) and restrict to n sufficiently large relative to ε (e.g., ε > 1/√(log n)) rather than asserting uniformity as ε → 0.

### OP-264 · Dominance of Nonnegative Bases Over Mixed Bases in the Postage Stamp Problem

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.19470, Theorem 3.1; the paper does not ask it — *Positivity and negativity for $h$-bases for $n$*

Let $h \ge 1$ and $k \ge 3$ be positive integers. Is it true that $n^\flat_h(k) \le n_h(k)$? That is, for every set $A \subset \mathbb{Z}$ of cardinality $k+1$ containing at least one negative integer, does there exist a set $B \subset \mathbb{N}_0$ of cardinality $k+1$ such that $n_h(B) \ge n_h(A)$?

*Why:* Theorem 3.1 proves that $n^\flat_h(2) \le n_h(2)$ for all $h \ge 1$, establishing that negative elements cannot strictly increase the extremal postage stamp range for 3-element bases. The authors completely leave open whether this inequality persists for $k \ge 3$, or whether extra cancellation from negative elements allows $n^\flat_h(k) > n_h(k)$ for larger sets.

*In Lean:* Stated in Lean using `Finset ℤ` and `Finset.Icc`. For fixed small parameters such as $k=3, h=2$, the statement that every 4-element set of integers with a negative element has postage stamp range at most $n_2(3) = 8$ is decidable by bounded computation over reduced coordinate representatives.

*Note:* referee: vetoed (tractability 1) -- A natural open question extending Nathanson's result from k=2 to k \ge 3, but highly intractable since even the classical positive extremal ranges n_h(k) remain unsolved in general for k \ge 3, and Mathlib has no postage-stamp infrastructure. Restricting to small fixed parameters such as h=2, k=3 or formalizing Nathanson's baseline Theorem 3.1 would be a realistic first step.

### OP-330 · Exact Generalized Erdős–Ginzburg–Ziv Constant of Rank-Three Abelian Groups for Non-Prime-Powers

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.21577, Theorem 1.4; the paper does not ask it — *Generalized Erd\H{o}s--Ginzburg--Ziv Constants for finite abelian groups of rank three*

Let $n \ge 1$ and $k \ge 3$ be positive integers. Is the generalized Erdős–Ginzburg–Ziv constant of $C_n^3 = (\mathbb{Z}/n\mathbb{Z})^3$ exactly given by $s_{kn}(C_n^3) = (k + 3)n - 3$? In particular, does the equality hold for the first non-prime-power $n = 6$ and $k = 3$?

*Why:* Theorem 1.4 proves the exact formula s_{kq}(C_q^3) = (k+3)q - 3 for all prime powers q and all k ≥ 3, but for a general integer n only establishes the asymptotic estimate s_{kn}(C_n^3) = (k+3)n + O(n / log n). Since the lower bound (k+3)n - 3 holds unconditionally from the Davenport constant, whether the exact equality holds for all non-prime-powers n remains open.

*In Lean:* State for `n : ℕ` with `n ≥ 1` and `k ≥ 3` that `s (k * n) (Fin 3 → ZMod n) = (k + 3) * n - 3`. The base cases such as `n = 6` (the smallest integer not a prime power) and `k = 3` concern sequences of length 33 in `(Fin 3 → ZMod 6)` and can be checked by computation.

*Note:* referee: vetoed (tractability 1) -- Extending the exact formula from prime powers to composite integers n (with n = 6 being the first open case) is a natural question, but it is intimately connected to the notoriously open problem of determining the Davenport constant D(C_n^3). With no known paper proof and no additive combinatorics infrastructure in Mathlib, this is far out of reach.

### OP-260 · Exact Value of Fixed-Length Zero-Sum Constant in Rank Two

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.19965, Remark 1.1; the paper does not ask it — *Proofs and disproofs of some conjectures on zero-sum problems of new types*

For integers $r \ge 1$ and $n \ge 2$, let $s_r(n)$ be the least integer $N$ such that every sequence $(\mathbf{a}_1, \dots, \mathbf{a}_N)$ in $\mathbb{Z}^r$ with $\mathbf{a}_i \not\equiv \mathbf{0} \pmod n$ for all $i$ contains a subsequence of exactly $n$ terms whose sum is $\mathbf{0} \pmod n$ but not $\mathbf{0} \pmod{n^2}$. For $n \ge 4$, what is the exact value of $s_2(n)$, and in particular, does $s_2(n) = 6n - 5$ hold for all $n \ge 4$?

*Why:* The authors disprove Sun's conjecture $s_2(n) = 4n+1$ for $n \ge 4$ by establishing the lower bound $s_r(n) \ge (2^{r+1}-2)(n-1)+1$, which gives $s_2(n) \ge 6n-5 > 4n+1$ for $r=2$. By Nill's bound on reflexive lattice polytopes, the authors' polytope construction cannot yield any larger lower bound. The only known upper bound is Sun's cubic bound $s_2(n) \le n^3 - n + 1$. The exact value of $s_2(n)$ remains completely open for all $n \ge 4$, with $n=4$ being the first open case ($s_2(4) \ge 19$).

*In Lean:* In Mathlib, define `s_r(n)` as the least `N` such that every admissible sequence `S` of length `N` in `(Fin r → ℤ)` has a submultiset `T ≤ S` with `Multiset.card T = n` whose sum is `0 mod n` but not `0 mod n^2`. For `r = 2` and `n = 4`, the search space modulo 16 is finite and can in principle be examined computationally.

*Note:* referee: vetoed (tractability 1) -- Conjecturing s_2(n) = 6n - 5 simply equates the invariant to the bound from a single polytope construction, despite the huge gap to the O(n^3) upper bound. The problem is wide open mathematically and far beyond current Mathlib additive combinatorics; small cases like n = 4 should be checked via SAT/ILP solvers before pursuing this.

### OP-349 · Minimality of g-adic Bases with Finite Partition Blocks for g Greater Than h

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.23152, Theorem 1.1; the paper does not ask it — *Minimal asymptotic \(g\)-adic bases from arbitrary partitions*

Let $g > h \geq 2$ be integers. For a nonempty subset $W \subseteq \mathbb{N}$, define $A_g(W) = \{\sum_{f \in F} a_f g^f : F \subseteq W \text{ finite nonempty}, 1 \leq a_f \leq g - 1\}$. Let $\mathbb{N} = W_1 \sqcup \cdots \sqcup W_h$ be a partition into nonempty subsets such that at least one part $W_i$ is finite. Can $A = \bigcup_{i=1}^h A_g(W_i)$ be a minimal asymptotic basis of order $h$ (that is, an asymptotic basis of order $h$ such that for every $a \in A$, the set $hA \setminus h(A \setminus \{a\})$ is infinite)?

*Why:* Theorem 1.1 requires that all $h$ parts $W_1, \dots, W_h$ are infinite. While it is known that $A = \bigcup_{i=1}^h A_g(W_i)$ remains an asymptotic basis of order $h$ whenever the sets $W_i$ are merely nonempty (even if some are finite), the minimality argument in Step 3 crucially selects elements in other parts strictly greater than the maximum digit index of any given element $a$. If one or more parts $W_i$ are finite, this construction cannot be applied, leaving open whether $A$ can ever be a minimal asymptotic basis.

*In Lean:* Directly formalizable in Lean over `ℕ` with elementary definitions of base-g representation and sumsets. Small finite partitions (such as $g=3, h=2$ with $W_1 = \{0\}$ and $W_2 = \mathbb{N} \setminus \{0\}$) can be tested and verified constructively.

*Note:* referee: vetoed (known theorem) -- For h = 2 the question is completely answered in the negative by Nathanson (1974), where minimality is characterized as holding if and only if both parts are infinite. For h >= 3, the question is meaningful and natural, but phrasing it as quantified over all h >= 2 collides directly with this classical result.

### OP-522 · Strict Lower Bound Improvement for Distinct Subset Sums of Even Cardinality

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.32580, Sec. 2, after Theorem 1; the paper does not ask it — *New approaches to the Erd\H{o}s Distinct Subset Sums Problem*

Let $n \ge 4$ be an even integer. Is it true that every set $A \subset \mathbb{Z}^+$ of $n$ positive integers with distinct subset sums satisfies $\max A \ge \binom{n}{n/2} + 1$?

*Why:* The paper proves that any set of n positive integers with distinct subset sums satisfies a_n ≥ 2 * choose(n-1, ⌊(n-1)/2⌋). For odd n, this strictly improves the classical bound choose(n, ⌊n/2⌋) by the Catalan number C_{(n-1)/2}. For even n, however, 2 * choose(n-1, (n-2)/2) = choose(n, n/2), so no improvement is gained over the classical bound. For small even n (e.g., n = 4, where choose(4, 2) = 6 but the minimum max element is known to be 7), the bound is strictly loose.

*In Lean:* Stated in Lean 4 as: `∀ n : ℕ, 4 ≤ n → Even n → ∀ A : Finset ℕ, A.card = n → (∀ x ∈ A, 0 < x) → (∀ s t : Finset ℕ, s ⊆ A → t ⊆ A → s.sum id = t.sum id → s = t) → Nat.choose n (n / 2) + 1 ≤ A.max.getD 0`. The case `n = 4` is verifiable by `decide` on a bounded search.

*Note:* referee: scored 2.17 -- Asking merely for a +1 improvement is very weak when the odd case gains an exponential Catalan term C_{(n-1)/2}; a more meaningful question would ask for an asymptotic or growing lower-order term for even n. Furthermore, Mathlib currently lacks the foundational distinct subset sums theory needed to attack equality cases.

### OP-525 · Attainability of the sharp Frobenius bound when largest generator is not divisible by n minus one

- **topic** elementary_number_theory · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.32219, Thm 2; the paper does not ask it — *A Sharp Upper Bound for the Frobenius Number*

Let $n \ge 3$ be an integer. Does there exist a coprime tuple of positive integers $0 < a_1 < a_2 < \dots < a_n$ such that $a_n$ is not divisible by $n-1$ and their Frobenius number satisfies $F(a_1, \dots, a_n) = a_{n-1} \lceil a_n / (n-1) \rceil - a_n - 1$?

*Why:* The paper proves that F(a₁,...,aₙ) ≤ a_{n-1} ⌈aₙ/(n-1)⌉ - aₙ - 1 (Theorem 1) and shows sharpness (Theorem 2) via the infinite family S_{n,q} = {iq : 1 ≤ i ≤ n-1} ∪ {(n-2)q + 1}. In this extremal family, the largest generator aₙ = (n-1)q is always a multiple of n-1. The paper does not address whether the bound can ever be attained with equality when aₙ is not divisible by n-1.

*In Lean:* Stated using `Mathlib.NumberTheory.FrobeniusNumber`. For `n = 3`, this asks whether `∃ a₁ a₂ a₃ : ℕ, 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ Nat.Coprime (Nat.gcd a₁ a₂) a₃ ∧ ¬ (2 ∣ a₃) ∧ FrobeniusNumber (a₂ * ((a₃ + 1) / 2) - a₃ - 1) {a₁, a₂, a₃}`. Small finite cases are decidable by computation on bounded ranges.

*Note:* referee: scored 2.17 -- A search over small instances for n = 3 (e.g., odd a₃ ∈ {5, 7, 9} across all coprime pairs a₁ < a₂ < a₃) reveals that the bound is strictly loose with a deficit that grows with a₃, strongly refuting the existence of such tuples. Checking these small cases first would quickly reveal that the ceiling function introduces unavoidable slack when n - 1 does not divide aₙ.

### OP-272 · Lower Bound of Order N^{N-1} log log N for Pythagorean-Leg-Free Subsets of Prime Boxes

- **topic** elementary_number_theory · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.20311, Thm 1.1 and Remark 7.1; the paper does not ask it — *Quantitative lower bound for Pythagorean pairs in boxes of prime powers*

For each positive integer N, let p_i be the i-th prime, and let Phi_N = {prod_{i=1}^N p_i^{a_i} : a_i in {0, 1, ..., N-1}}. Let f(N) denote the maximum size of a subset A of Phi_N containing no distinct u, v such that u^2 + v^2 = w^2 for some positive integer w. Does there exist an absolute constant c > 0 such that f(N) >= c N^{N-1} log log N for all sufficiently large N?

*Why:* Theorem 1.1 proves f(N) >> N^{N-1} log log log N. In Remark 7.1, the author discusses the scale y = delta log x log log x needed to replace log_3 N by log_2 N, shows that the zero-free region estimates of their analytic framework fail at this scale, and explicitly remarks that this does not assert that log_3 N is optimal. It remains open whether f(N) >> N^{N-1} log log N holds.

*In Lean:* Define the prime basis via Mathlib's `Nat.nth Nat.Prime`, construct the box `Phi N : Finset ℕ := (Fintype.piFinset (fun _ : Fin N => Finset.range N)).image (...)`, and define admissibility `IsAdmissible (A : Finset ℕ) : Prop := ∀ u v ∈ A, u ≠ v → ∀ w : ℕ, u^2 + v^2 ≠ w^2`. Then define `f (N : ℕ) : ℕ := Finset.sup (Finset.filter (fun A => A ⊆ Phi N ∧ IsAdmissible A) (Finset.powerset (Phi N))) Finset.card`. The open problem is stated as `∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, (f N : ℝ) ≥ c * (N : ℝ)^(N - 1) * Real.log (Real.log N)`.

*Note:* referee: vetoed (tractability 1) -- A natural question directly targeting the analytical barrier identified in Remark 7.1, but formalization is currently out of reach because Mathlib lacks the necessary analytic number theory infrastructure.

### OP-273 · Power-Type Upper Bound for Pythagorean-Leg-Free Subsets of Prime Boxes

- **topic** elementary_number_theory · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.20311, Thm 1.1; the paper does not ask it — *Quantitative lower bound for Pythagorean pairs in boxes of prime powers*

For each positive integer N, let Phi_N = {prod_{i=1}^N p_i^{a_i} : a_i in {0, 1, ..., N-1}}, and let f(N) be the maximum cardinality of a subset of Phi_N containing no two distinct legs of an integral right triangle. Does there exist an absolute constant ε > 0 such that f(N) <= N^{N - ε} for all sufficiently large N?

*Why:* The paper notes that N^{N-1} log log log N << f(N) << N^N (log log N)^{-1/1296}. This leaves a wide power gap in the exponent of N (between N-1 and N). It is open whether the density of admissible sets decays as a power of N, i.e., whether f(N) <= N^{N - ε} for some constant ε > 0.

*In Lean:* Using the definition of `f (N : ℕ)` as above, the statement is `∃ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, (f N : ℝ) ≤ (N : ℝ)^((N : ℝ) - ε)`. Real powers and logarithms are standard in Mathlib (`Real.rpow`).

*Note:* referee: vetoed (tractability 1) -- An ambitious question asking for a polynomial power saving over the current iterated-logarithmic upper bound, but completely intractable for formalization given the massive theoretical gap.

### OP-281 · Uniform Boundedness of Mondrian Defect Across All Large Canvas Sizes

- **topic** elementary_number_theory · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.19193, Theorem 1.1; the paper does not ask it — *A Bounded-Defect Construction for the Mondrian Art Problem*

Does there exist an absolute integer constant C and an integer threshold N₀ such that for every integer n ≥ N₀, the minimum defect M(n) in the Mondrian art problem satisfies M(n) ≤ C (that is, is limsup_{n → ∞} M(n) < ∞)?

*Why:* Theorem 1.1 proves that M(n) ≤ 280 along an exponentially sparse sequence of side lengths n_{j+2} = 340n_{j+1} - n_j with n_j ≡ 315 (mod 630), and Corollary 2 shows that for any integer k, infinitely many multiples of k satisfy M(n) ≤ 560. However, the paper explicitly notes that its Pell-based approach only produces sparse subsequences and does not guarantee bounded defect for every sufficiently large side length, nor even for all large side lengths within a fixed residue class. The best known upper bound for arbitrary large n remains O(n^{5/6}) (arXiv:2609.01998). It remains unknown whether M(n) is uniformly bounded by an absolute constant for all sufficiently large n.

*In Lean:* Using the definition of the minimum defect function M : ℕ → ℕ for n ≥ 3, the question is stated in Lean 4 as `∃ C N₀ : ℕ, ∀ n ≥ N₀, M n ≤ C`, or equivalently `Filter.limsup (fun n : ℕ => (M n : ℝ)) Filter.atTop < ⊤`. Mathlib's filter limits (`Topology.Instances.Real` or `Order.Filter.Basic`) provide the standard framework. Small instances are computationally verifiable, but the global bound requires bounding M(n) for all intermediate residue classes and composite structures.

*Note:* referee: vetoed (tractability 1) -- This is the natural central open question following sparse bounded-defect constructions, but establishing whether M(n) is universally bounded for all large n is a major open problem with no plausible path currently available.

### OP-336 · Lonely Runner Conjecture for Seven Speeds

- **topic** elementary_number_theory · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.23790, Theorem 1.1; the paper does not ask it — *Near optimal gap in the Lonely Runner Conjecture*

Let $V \subset \mathbb{N}$ be any set of $7$ distinct positive integers. Does there exist $t \in \mathbb{R}/\mathbb{Z}$ such that $\|v t\| \ge 1/8$ for all $v \in V$, where $\|x\| = \mathrm{dist}(x, \mathbb{Z})$?

*Why:* The paper establishes a constant relative improvement ML(V) > (1+c)/(2n) over the trivial 1/(2n) bound for all n ≥ 2, narrowing the gap toward the conjectured 1/(n+1). The conjecture is known for all n ≤ 6 (Bohman, Holzman, and Kleitman, 2001), leaving n = 7 (8 runners) as the first open case.

*In Lean:* In Lean 4: `∀ (V : Finset ℕ), V.card = 7 → (∀ v ∈ V, 0 < v) → ∃ t : ℝ, ∀ v ∈ V, (1 : ℝ) / 8 ≤ |(v * t : ℝ) - round (v * t)|`. For any concrete set of 7 speeds, the condition is decidable via rational search or linear programming, but the universal statement over all 7-element sets remains open.

*Note:* referee: vetoed (novelty 1, tractability 1) -- This is the famous first open case (k = 8 runners) of the Lonely Runner Conjecture (Wills 1967, Cusick 1974), with k = 7 resolved by Barajas and Serra (2008). While of high mathematical interest, it is not a novel question and is currently entirely intractable for a formalization project.

### OP-241 · Ex-ante envy-free and ex-post EFX lotteries for four or more lexicographic agents

- **topic** fair_division · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.14994, Sec. 4.4 and Sec. 5.2 (after Theorem 4.4 and Theorem 5.2); the paper does not ask it — *Best-of-Both-Worlds Fair Division via Subsidies*

Let $N$ be a set of $n \ge 4$ agents and $M$ a finite set of indivisible goods. Suppose each agent $i \in N$ has a lexicographic valuation $v_i: 2^M \to \mathbb{R}_{\ge 0}$, meaning $v_i$ is additive and there is a strict ranking $g_{i,1} \succ_i \dots \succ_i g_{i,m}$ of $M$ such that $v_i(g_{i,r}) > \sum_{s > r} v_i(g_{i,s})$ for each $r \in [m]$. Does there always exist a lottery $q$ over complete allocations $A = (A_1, \dots, A_n)$ of $M$ such that $q$ is ex-ante envy-free ($\mathbb{E}_{A \sim q}[v_i(A_i)] \ge \mathbb{E}_{A \sim q}[v_i(A_j)]$ for all $i, j \in N$) and ex-post EFX (for every allocation $A$ with $q_A > 0$, for all $i, j \in N$, and for all $g \in A_j$, $v_i(A_i) \ge v_i(A_j \setminus \{g\})$)?

*Why:* For three agents with lexicographic valuations, Theorem 4.4 proves that an allocation simultaneously satisfying EFX, Pareto optimality, and envy-freeability always exists, which implies the existence of an ex-ante envy-free and ex-post EFX+PO lottery. For four agents, Theorem 5.2 shows that EFX and envy-freeability can be incompatible, so the subsidy-to-lottery reduction cannot establish existence directly; nevertheless, the four-agent counterexample in Theorem 5.2 still admits an ex-ante envy-free and ex-post EFX+PO lottery. Whether an ex-ante envy-free and ex-post EFX lottery exists for all instances with four or more lexicographic agents remains open.

*In Lean:* In Lean 4, represent the four agents as `Fin 4` and goods as `Fin m`. Define an allocation as a partition `Fin m → Fin 4`. Valuations are additive functions from `Fin m` to `ℝ≥0` such that goods are strictly ranked and the value of any good strictly exceeds the total value of all less-preferred goods (or equivalently, bundle comparison is governed by the highest-ranked item in the symmetric difference). EFX requires `v_i (A i) ≥ v_i (A j \ {g})` for all `g ∈ A j`. A lottery is a finitely supported distribution `q` over complete allocations. Ex-ante envy-freeness requires `∑_A q_A * v_i (A i) ≥ ∑_A q_A * v_i (A j)`. For any fixed finite instance, the existence of such a lottery reduces to LP feasibility over the finite set of EFX allocations, which is decidable by linear programming.

*Note:* referee: scored 2.21 -- This is an optimistic conjecture whose underlying envy-freeability mechanism already breaks down at n = 4 (Theorem 5.2). A computational search over small instances with 4 agents and 5 or 6 goods via linear programming over EFX allocations is likely to refute it before formalization is worthwhile.

### OP-242 · Ex-ante envy-free and ex-post EFX lotteries for three additive agents

- **topic** fair_division · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.14994, Sec. 4.4, before Theorem 4.4; the paper does not ask it — *Best-of-Both-Worlds Fair Division via Subsidies*

Let $N = \{1, 2, 3\}$ be a set of three agents and $M$ a finite set of indivisible goods. Suppose each agent $i \in N$ has an additive valuation $v_i: 2^M \to \mathbb{R}_{\ge 0}$ defined by $v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$ for all $g \in M$. Does there always exist a lottery $q$ over complete allocations $A = (A_1, A_2, A_3)$ of $M$ such that $q$ is ex-ante envy-free ($\mathbb{E}_{A \sim q}[v_i(A_i)] \ge \mathbb{E}_{A \sim q}[v_i(A_j)]$ for all $i, j \in \{1, 2, 3\}$) and ex-post EFX (for every allocation $A$ with $q_A > 0$, and for all $i, j \in \{1, 2, 3\}$ and every $g \in A_j$, $v_i(A_i) \ge v_i(A_j \setminus \{g\})$)?

*Why:* For two agents with additive valuations, an ex-ante envy-free and ex-post EFX+PO lottery always exists (arXiv:2608.08966, Corollary 4.2). For three agents with additive valuations, it was shown in arXiv:2608.08966 that ex-ante envy-freeness, ex-post EFX, and ex-post Pareto optimality can be mutually incompatible. However, deterministic EFX allocations are known to always exist for three agents with additive valuations (arXiv:2004.02554). Dropping the requirement of Pareto optimality leaves open whether an ex-ante envy-free lottery supported entirely on EFX allocations always exists for three additive agents.

*In Lean:* In Lean 4, represent the three agents as `Fin 3` and goods as `Fin m`. Valuations are given by item weights `Fin 3 → Fin m → ℝ≥0` extending additively to subsets. An allocation is a map `Fin m → Fin 3`. EFX requires `v_i (A i) ≥ v_i (A j \ {g})` for every item `g ∈ A j`. A lottery is a probability mass function `q` supported on the finite set of EFX allocations, and ex-ante envy-freeness requires `∑_A q_A * v_i (A i) ≥ ∑_A q_A * v_i (A j)` for all `i, j : Fin 3`. For any fixed instance with rational item values, the existence of such a lottery is a finite linear feasibility problem and decidable via linear programming duality.

*Note:* referee: vetoed (tractability 1) -- While this is a significant and natural open problem at the frontier of best-of-both-worlds fair division, it is mathematically unresolved and presupposes heavy unformalized machinery (such as the 3-agent deterministic EFX theorem), giving it very low tractability in Lean at present.

### OP-458 · Pareto optimal EFX allocations for three agents with positive additive valuations

- **topic** fair_division · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.29201, Sec. 1.1, under 'Fairness and efficiency'; the paper does not ask it — *Pareto Inefficiency of EFX*

Let $N = \{1, 2, 3\}$ be a set of three agents and $M$ a finite set of indivisible goods. Suppose each agent $i \in N$ has a strictly positive additive valuation $v_i: 2^M \to \mathbb{R}_{>0}$ defined by $v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) > 0$ for all $g \in M$. Does there always exist an allocation $A = (A_1, A_2, A_3)$ partitioning $M$ that is simultaneously EFX ($v_i(A_i) \ge v_i(A_j \setminus \{g\})$ for all $i \neq j$ and all $g \in A_j$) and Pareto optimal (no partition $B$ satisfies $v_i(B_i) \ge v_i(A_i)$ for all $i$ with at least one strict inequality)?

*Why:* Prior work in 2018 showed that a Pareto optimal EFX allocation always exists for 2 agents with positive additive valuations. This paper disproves existence for 4 or more agents (Theorem 1 provides a 4-agent, 8-good counterexample). The case of 3 agents remains the only unsettled agent count.

*In Lean:* Specialization of the general EFX and Pareto optimality definitions to Fin 3 agents. Small instances (e.g. up to 7 goods) can be checked computationally by decide or SAT-based finite solvers.

*Note:* referee: vetoed (tractability 1) -- A central open problem in fair division that isolates the exact boundary between the positive 2-agent result and the 4-agent counterexample. However, resolving it either way requires a major theoretical breakthrough or an extensive non-trivial computer search, making formalization in Lean completely intractable at present.

### OP-459 · Existence of Pareto optimal 2/3-EFX allocations for positive additive goods

- **topic** fair_division · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.29201, Theorem 2; the paper does not ask it — *Pareto Inefficiency of EFX*

Let $N$ be a finite set of agents and $M$ a finite set of indivisible goods, and suppose each agent $i \in N$ has a strictly positive additive valuation $v_i: 2^M \to \mathbb{R}_{>0}$ with $v_i(g) > 0$ for all $g \in M$. Does there always exist an allocation $A = (A_1, \dots, A_n)$ partitioning $M$ that is both $2/3$-EFX (satisfying $v_i(A_i) \ge \frac{2}{3} v_i(A_j \setminus \{g\})$ for all $i \neq j$ and all $g \in A_j$) and Pareto optimal?

*Why:* Theorem 2 proves that for every α > 2/3, there exists an instance with four agents and nine goods admitting no Pareto optimal α-EFX allocation. The paper leaves open whether the exact threshold is 2/3 (i.e. whether 2/3-EFX is always compatible with Pareto optimality) or whether the threshold is strictly below 2/3.

*In Lean:* Specialization of the approximate EFX and Pareto optimality definitions in Lean with α = 2/3 (using Rat or Real). Small finite instances can be checked via exhaustive search using decide.

*Note:* referee: scored 2.17 -- The proposer's own rationale already doubts this ('or whether the threshold is strictly below 2/3'). A computational search on small instances with 4 agents and 9 or 10 goods—the exact setting of Theorem 2—is likely to refute the alpha = 2/3 boundary case, so significance and depth are scored down to 2.

### OP-495 · Polynomial query complexity for envy-free suffix cake allocation

- **topic** fair_division · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30370, Section 5, Algorithm 5 and Lemma 6; the paper does not ask it — *Cutting a Cake For Human Consumption: An Elementary $n$-agent Cake Cutting Protocol*

Let N be a set of n agents and let P_1, ..., P_n be n pairwise disjoint pieces of the cake [0,1] (each a finite union of intervals), where each agent i in N has a continuous, additive valuation function V_i given by an integrable density on [0,1]. Does there exist a deterministic algorithm in the Robertson-Webb query model that computes a partial allocation Y = (Y_1, ..., Y_n) using at most n^c queries (for an absolute constant c) such that: (1) Y is envy-free among N; (2) there exists a bijection pi : N -> {1, ..., n} such that each Y_i is a suffix of P_{pi(i)}; (3) at least one agent receives their assigned piece whole, i.e., Y_{i^*} = P_{pi(i^*)} for some i^* in N; and (4) for every non-empty subset S subseteq N such that Y_i != P_{pi(i)} for all i in S, there exist agents i^* in S and j^* notin S with V_{j^*}(Y_{i^*}) = V_{j^*}(Y_{j^*})?

*Why:* The protocol in arXiv:2610.30370 implements the Permute subroutine (Algorithm 5) by an exhaustive search over all n! agent orderings and n! piece orderings, proving via an envy-cycle elimination and compactness argument that at least one candidate allocation satisfies conditions (1)-(4) (Lemma 6). This brute-force search is the primary bottleneck requiring O(n^2 (n!)^2) prefix cuts. It is open whether an allocation satisfying the specifications of Lemma 6 can be found with poly(n) Robertson-Webb queries, or whether finding such an envy-free suffix allocation requires superpolynomial queries.

*In Lean:* Could be formalized in Lean 4 by defining cake partitions as finite collections of disjoint half-open intervals in [0,1], valuation measures with non-atomic densities, and Robertson-Webb evaluation and cut query oracles. The suffix condition specifies that each bundle is an interval suffix of an assigned piece. For n=2 and n=3, explicit protocols (cut-and-choose and Selfridge-Conway) can be verified directly, but for general n, the problem concerns existence of an algorithm with polynomial decision-tree depth.

*Note:* referee: scored 2.54 -- This asks whether the Permute subroutine of arXiv:2610.30370 can be made polynomial-time. While a natural question for optimizing that specific protocol, it is narrowly tied to one technical lemma, and Lean 4 currently lacks the Robertson-Webb query framework entirely.

### OP-496 · Subexponential Robertson-Webb query complexity for bounded envy-free cake cutting

- **topic** fair_division · **origin** proposed · **tractability** 1/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30370, Theorem 2, Section 2; the paper does not ask it — *Cutting a Cake For Human Consumption: An Elementary $n$-agent Cake Cutting Protocol*

Let the cake be the interval [0,1] and consider n agents, each having a private valuation measure v_i that is non-negative, additive, and non-atomic on [0,1] with v_i([0,1]) = 1. In the standard Robertson-Webb query model (supporting evaluation queries Eval_i([x,y]) and cut queries Cut_i(x, alpha)), does there exist a deterministic protocol that outputs a complete envy-free allocation of [0,1] to the n agents using 2^{o(n)} queries as n -> infty?

*Why:* arXiv:2610.30370 presents an elementary protocol using 2 * 32^n * n^7 * (n!)^2 = 2^{O(n log n)} Robertson-Webb queries, improving conceptually upon earlier unbounded or tower-of-exponentials bounds. A concurrent manuscript (arXiv:2609.05191) reports 2^{O(n)} queries, while the known lower bound is Omega(n^2) (from 2009). While OP-424 asks whether a polynomial n^{O(1)} query protocol exists, it remains completely open whether the query complexity can be reduced below single-exponential to any subexponential function 2^{o(n)} (e.g., 2^{O(sqrt{n})} or n^{O(log n)}).

*In Lean:* Requires formalizing the Robertson-Webb model of cake cutting in Lean 4: an interval [0,1], non-atomic Borel probability measures for each agent i in {1, ..., n}, and an adaptive decision tree over Eval and Cut queries. The statement asserts the existence of a family of protocols indexed by n with query depth bounded by 2^{o(n)}. Finite cases for small n (n <= 3) are solved with O(1) queries.

*Note:* referee: vetoed (tractability 1) -- This is a central, famous open problem in fair division (bridging the gap between Omega(n^2) and 2^{O(n)} query complexity). Because settling it requires a major mathematical breakthrough and Mathlib lacks the Robertson-Webb query model, it is completely intractable as an immediate formalization target.

### OP-262 · Internal partition existence for sufficiently large 7-regular graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.19014, Thm 1.2; the paper does not ask it — *Internal partitions of $5$-regular and $8$-regular graphs*

Does there exist an integer $n_0$ such that every 7-regular simple undirected graph on at least $n_0$ vertices admits an internal partition into two nonempty sets $A$ and $B$ such that every vertex in $A$ has at least 4 neighbors in $A$ and every vertex in $B$ has at least 4 neighbors in $B$?

*Why:* The paper proves DeVos's conjecture for r in {5, 8}, supplementing known results for r in {3, 4, 6}. The smallest degree left open is r = 7. In this case, internal parts require internal minimum degree at least 4. The paper's arithmetic method relies on p = floor(r/2) + 1 having p+1 divide 12 (which holds for p in {3, 5}), whereas for r = 7 we have p = 4 and p+1 = 5, preventing the direct application of Lemma 3.2.

*In Lean:* Represent the graph as `G : SimpleGraph V` with `[Fintype V] [DecidableEq V] [DecidableRel G.Adj]`. State: `∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v = 7) → n₀ ≤ Fintype.card V → HasInternalPartition G`. Small 7-regular graphs (order up to 16) can be verified computationally by generating all 7-regular graphs and testing for internal partitions using `decide`.

*Note:* referee: vetoed (tractability 1) -- This is DeVos's conjecture for degree 7, a major unsolved problem in structural graph theory where the paper's arithmetic framework explicitly breaks down (since 5 does not divide 12). While significant, it is an open research problem with no known proof in mathematics, making it entirely intractable for formalization right now.

### OP-312 · Existence of a planar hypohamiltonian graph of order 35

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.21210, Theorem 1.2; the paper does not ask it — *Local modifications in planar hypohamiltonian graphs*

Does there exist a planar hypohamiltonian graph of order 35? That is, does there exist a planar simple undirected graph G = (V, E) with |V| = 35 such that G has no Hamiltonian cycle, but for every vertex v in V, the vertex-deleted subgraph G - v has a Hamiltonian cycle?

*Why:* Theorem 1.2 proves that planar hypohamiltonian graphs exist for all orders n >= 36. Combined with the known order-34 planar hypohamiltonian graphs constructed in 2025, every order n >= 34 except n = 35 is settled in the affirmative. Prior work had highlighted orders 35, 36, and 39 as open; with 36 and 39 resolved by this paper, order 35 remains the unique unsettled order above 33.

*In Lean:* In Lean 4, this is stated as `∃ (V : Type) [Fintype V] (hV : Fintype.card V = 35) (G : SimpleGraph V), G.IsPlanar ∧ ¬ G.IsHamiltonian ∧ ∀ v : V, (G.induce {v}ᶜ).IsHamiltonian`. Mathlib already defines `SimpleGraph.IsHamiltonian` in `Mathlib.Combinatorics.SimpleGraph.Hamiltonian`. Graph planarity would need to be formalized (e.g. via embedding or forbidden minors). If an order-35 planar hypohamiltonian graph is found, checking planarity and hypohamiltonicity for that concrete finite graph is decidable by computation (`decide`).

*Note:* referee: vetoed (tractability 1) -- While completing the spectrum above 33 is a recognized and significant open problem in graph theory, it remains mathematically unresolved and is intractable for formalization given Mathlib's lack of planarity infrastructure.

### OP-321 · Sharp additive bound for directed cuts with minimum outdegree at least 3 for all sizes

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.21381, Theorem 1.1; the paper does not ask it — *Optimally large cuts in both directions*

Let $d \ge 3$ be an integer. Does every finite directed graph $G$ with $m$ edges and minimum outdegree at least $d$ admit a vertex bipartition $V(G) = A \mathbin{\dot{\cup}} B$ such that $\min\{e_G(A,B), e_G(B,A)\} \ge \left\lceil \frac{d-1}{2(2d-1)}m + \frac{d^2}{2(2d-1)} \right\rceil$?

*Why:* Theorem 1.1 proves that for every fixed $d \ge 2$ and all sufficiently large $m$, every digraph with $m$ edges and minimum outdegree at least $d$ has directed cuts in both directions of size at least $\lceil \frac{d-1}{2(2d-1)}m + \frac{d^2}{2(2d-1)} \rceil$. While this sharp additive bound fails for $d=2$ and $m=9$ by 1 (the counterexample being a bidirected triangle plus an apex vertex sending 3 edges to it), no counterexamples are known for $d \ge 3$. The quantitative bound from stability analysis requires $m \ge (10d)^{50}$, leaving open whether the sharp additive bound holds for all $m$ when $d \ge 3$.

*In Lean:* Stated with `G : Digraph V` on `[Fintype V]` where `∀ v, d ≤ outDegree G v`. The quantity `min e_G(A,B) e_G(B,A)` is maximized over all partitions `V = A ∪ B`. For a fixed `d = 3` and small `m` (e.g., `m ≤ 30`), whether a counterexample exists can be checked computationally using `decide` on a finite search space.

*Note:* referee: vetoed (depth 1) -- The conjecture is refuted by the exact analogue of the d=2 counterexample: a bidirected K_{d+1} plus an apex vertex sending d+1 edges to it (n = d+2, m = (d+1)^2). For d=3, this 5-vertex, 16-edge digraph achieves cut size at most 4, strictly below the predicted ceiling of 41/10 = 5; the question is only sensible for large m or with minimum in-degree assumptions.

### OP-352 · Minimum order of a planar graph requiring four colours for closed-neighbourhood conflict-free colouring

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.22559, Section 3, after Theorem 9; the paper does not ask it — *Four colours are needed for closed-neighbourhood conflict-free colouring of all planar graphs*

What is the minimum number of vertices $n$ of a planar graph $G$ such that $\chi_{\mathrm{iCFc}}(G) = 4$ (that is, $G$ admits no conflict-free vertex colouring with respect to closed neighbourhoods using at most 3 colours)? In particular, does there exist any planar graph $G$ with $|V(G)| \le 24$ satisfying $\chi_{\mathrm{iCFc}}(G) = 4$?

*Why:* The paper disproves the conjecture (Discrete Appl. Math. 324 (2023) 80–92) that 3 colours always suffice for closed-neighbourhood conflict-free colouring of planar graphs. It constructs an explicit planar graph on 25 vertices with $\chi_{\mathrm{iCFc}}(G)=4$, and two critical planar subgraphs on 25 vertices with 52 and 51 edges, but leaves open whether 25 is the minimum possible order of such a graph or whether a counterexample exists on at most 24 vertices.

*In Lean:* In Lean 4 using Mathlib's `SimpleGraph`. A colouring `c : V → Fin 3` is conflict-free with respect to closed neighbourhoods if for every `v : V`, there exists some colour `a : Fin 3` such that `∃! u ∈ (G.neighborSet v) ∪ {v}, c u = a`. Planarity can be expressed via Kuratowski's theorem or embedding into the sphere. For any fixed n ≤ 24, the non-existence of a 3-CF-colourable planar graph of order n is decidable by exhaustive computation (e.g. running a SAT solver over planar graphs generated by plantri).

*Note:* referee: scored 2.77 -- Determining whether 25 is the exact minimum order is the natural extremal question following the disproof of the conjecture. However, establishing minimality in Lean is currently intractable, as verifying no counterexample exists on at most 24 vertices would require a deep structural theorem or exhaustive planar search infrastructure that Mathlib lacks.

### OP-405 · Near-regularity of arborescence-maximizing tournaments of even order

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.25886, Theorem 1.2; the paper does not ask it — *Extremal arborescences in graph orientations*

Let $n \ge 2$ be an even integer. A tournament $T$ on $n$ vertices is near-regular if every vertex has outdegree either $n/2 - 1$ or $n/2$. Does every tournament $T$ of order $n$ that maximizes the total number of arborescences $\tau(T)$ among all tournaments on $n$ vertices have near-regular outdegrees?

*Why:* The paper settles the odd-order case by proving that every arborescence-maximizing tournament of odd order is regular. For even orders, regular tournaments do not exist because total degrees sum to $n(n-1)/2$, which is not a multiple of $n$. The natural analogue is near-regularity, where every outdegree is as close to $(n-1)/2$ as possible.

*In Lean:* A tournament on `Fin n` is a directed graph where for every $i \neq j$, exactly one of $(i, j)$ or $(j, i)$ is an edge. The arborescence count $\tau(T)$ is the sum over roots $r$ of the principal cofactors of the Laplacian matrix. Near-regularity asserts that the outdegree of every vertex belongs to $\{n/2 - 1, n/2\}$. For small even $n \in \{2, 4, 6\}$, this property is decidable by exhaustive enumeration.

*Note:* referee: scored 2.00 -- This is a naive extrapolation to even orders that can be tested directly on small instances: there are only 56 tournaments of order 6, where non-near-regular structures (such as a tournament with a sink vertex attached to a regular tournament of order 5, yielding 275 arborescences) compete closely with or can beat near-regular candidates. Check the 56 tournaments at n = 6 before formulating this as an open problem.

### OP-451 · Recolorability of all blowups for fractionally co-strongly perfect graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.27527, Thm 1.7; the paper does not ask it — *Frozen colorings and recolorability of blowups*

Let $G$ be a finite simple graph. Suppose that $G$ is fractionally co-strongly perfect, meaning that for every nonempty induced subgraph $H$ of $G$, there exists a vertex weighting $y : V(H) \to \mathbb{R}_{\ge 0}$ such that $\sum_{v \in I} y(v) = 1$ for every maximal independent set $I$ of $H$. Is every clique blowup $G(w)$ of $G$ (where each vertex $v \in V(G)$ is replaced by a clique of size $w(v) \ge 1$) recolorable, i.e., is the $k$-reconfiguration graph $R_k(G(w))$ connected for all $k \ge \chi(G(w)) + 1$?

*Why:* Theorem 1.7 proves that if every blowup of a finite simple graph $G$ is recolorable, then $G$ must be fractionally co-strongly perfect. Proposition 7.1 shows that fractional co-strong perfection is equivalent to the nonexistence of any induced subgraph with a blowup admitting a frozen coloring with more colors than its chromatic number. The paper leaves open whether fractional co-strong perfection is also sufficient for all blowups to be recolorable.

*In Lean:* In Mathlib, maximal independent sets in `SimpleGraph V` can be defined via `IsAntichain G.Adj s` and maximality under set inclusion. A saturating vertex weighting of an induced subgraph $H \subseteq G$ is a function $y : V(H) \to \mathbb{R}_{\ge 0}$ such that for every maximal independent set $I$ of $H$, $\sum_{v \in I} y(v) = 1$. The property of being fractionally co-strongly perfect requires every nonempty induced subgraph to admit such a weighting. The question asks whether this property implies that every blowup $G(w)$ has $R_k(G(w))$ connected for all $k \ge \chi(G(w)) + 1$.

*Note:* referee: vetoed (tractability 1) -- A natural converse to Theorem 1.7 asking whether fractional co-strong perfection characterizes recolorability of all blowups. However, resolving this is an open mathematical problem with a massive theory deficit in Mathlib (no reconfiguration or blowup machinery), and candidate counterexamples among small blowups of C_5 should first be explored computationally.

### OP-481 · Three-colour bipartite Ramsey number of the four-cycle C4

- **topic** graphs · **origin** proposed · **tractability** 4/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.29813, Prop 1.2; the paper does not ask it — *The three-colour bipartite Ramsey number of sufficiently long even cycles*

Does every 3-edge-colouring of the complete bipartite graph K_{6,6} contain a monochromatic 4-cycle C_4, so that br_3(C_4) = 6?

*Why:* Proposition 1.2 gives an explicit 3-edge-colouring of K_{5,5} with no monochromatic C_4, establishing br_3(C_4) >= 6. Theorem 1.1 shows that br_3(C_{2n}) = 3n for large n, but does not settle whether the threshold n_0 extends down to the base case n = 2. Verifying whether br_3(C_4) = 6 would establish the base case of the three-colour bipartite Ramsey spectrum for cycles.

*In Lean:* Let G = SimpleGraph.completeBipartiteGraph (Fin 6) (Fin 6). The statement asserts that for every edge colouring c : G.edgeSet → Fin 3, there exist distinct u_1, u_2 in the left shore and distinct v_1, v_2 in the right shore, and a colour k : Fin 3 such that all four bipartite edges {u_i, v_j} have colour k. Since G has 36 edges and 3^36 colorings, this finite instance is decidable by computation (via SAT encoding or exhaustive search).

*Note:* referee: vetoed (depth 1) -- This is refuted on the small instance K_{6,6}: partitioning the difference classes in Z_6 into {0,1}, {2,4}, and {3,5} yields three 2-factors of girth at least 6 with no monochromatic C_4, establishing br_3(C_4) >= 7. Checking K_{6,6} already settles the question negatively.

### OP-485 · Tight asymptotic order of the domination number of k-token graphs of complete bipartite graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.28936, Theorem 1.2; the paper does not ask it — *The domination number of the $k$-token graph of the complete bipartite graph $K_{m,n}$*

Let k >= 3 and m >= k be fixed integers. For n >= m, let K_{m,n} be the complete bipartite graph with parts A and B of sizes m and n, and let F_k(K_{m,n}) be its k-token graph (vertex set consisting of all k-element subsets of A ∪ B, adjacent when their symmetric difference is an edge of K_{m,n}). Is the domination number gamma(F_k(K_{m,n})) of order Theta(n^(k-1)) as n -> infty? That is, do there exist positive constants c_1, c_2 > 0 depending only on m and k such that c_1 * n^(k-1) <= gamma(F_k(K_{m,n})) <= c_2 * n^(k-1) for all n >= m?

*Why:* Theorem 1.2 establishes bounds for the domination number of F_k(K_{m,n}) when k >= 3 and m+n >= 2k: a lower bound (1/(1+mn)) * binom(m+n, k) = Omega(n^(k-2)) derived from maximum degree and an upper bound (n/(m+n-k+1)) * binom(m+n, k) = O(n^k) derived from independence number. However, for k=2, Theorem 1.1 shows gamma(F_2(K_{m,n})) = Theta(n) = Theta(n^(k-1)). Furthermore, for k=3 and m=3, dominating the layer C_0 of 3-subsets in the larger part B requires at least binom(n, 3)/(n-2) = n(n-1)/6 = Omega(n^2) vertices because each vertex in C_1 has only n-2 neighbors in C_0, while an explicit dominating set of size (n+1)(n+2)/2 = O(n^2) can be constructed, proving gamma(F_3(K_{3,n})) = Theta(n^2). It remains open whether gamma(F_k(K_{m,n})) = Theta(n^(k-1)) for all fixed k >= 3 and m >= k as n -> infty.

*In Lean:* In Lean 4, F_k(K_{m,n}) can be defined as a SimpleGraph on {s : Finset (Fin m ⊕ Fin n) // s.card = k} with adjacency defined by card (s Δ t) = 2 and the symmetric difference consisting of an edge of CompleteBipartiteGraph (Fin m) (Fin n). The domination number is sInf {s.card | s : Finset V, IsDominating G (s : Set V)}. The statement asserts the existence of real constants c_1, c_2 > 0 such that for all n >= m, c_1 * n^(k-1) <= gamma(F_k(K_{m,n})) <= c_2 * n^(k-1).

*Note:* referee: vetoed (novelty 1, depth 1) -- The question is immediately settled: the set of all k-subsets containing at least one vertex of A is a dominating set of size binom(m+n, k) - binom(n, k) = O(n^(k-1)), while dominating the independent set binom(B, k) requires at least binom(n, k)/(n - k + 1) = Omega(n^(k-1)) vertices. To make this an interesting question, ask for the exact leading coefficient lim_{n -> infty} gamma(F_k(K_{m,n})) / n^(k-1).

### OP-170 · Improved edge coverage ratio of four perfect matchings in bridgeless claw-free cubic graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.01137, Theorem 1.6; the paper does not ask it — *Covering Bridgeless Claw-Free Cubic Graphs with Perfect Matchings*

Does there exist a real constant $c > \frac{299}{315}$ such that every finite connected bridgeless claw-free cubic graph $G$ admits four perfect matchings whose union contains at least $c |E(G)|$ edges?

*Why:* The paper proves that every bridgeless claw-free cubic graph has four perfect matchings covering at least $299/315 \approx 94.92\%$ of its edges. If the four-matching cover conjecture holds for claw-free cubic graphs, the coverage fraction is 1. Short of resolving the full conjecture, it is open whether the ratio $299/315$ is optimal for this core-reduction method or whether a strictly higher universal constant $c \in (299/315, 1]$ holds for all bridgeless claw-free cubic graphs.

*In Lean:* Expressible in Lean using `SimpleGraph` and `SimpleGraph.Subgraph.IsPerfectMatching`. For a finite graph $G$, edge coverage by four perfect matchings is measured by `(⋃ i, (M i).edgeSet).toFinset.card`. The open problem asks whether there exists a fixed rational constant $c > 299/315$ such that for all finite bridgeless claw-free cubic graphs $G$, there exist four perfect matchings covering at least $c \cdot |E(G)|$ edges. Finite instances can be verified by integer linear programming or SAT solving.

*Note:* referee: vetoed (tractability 1) -- While a natural quantitative question following the paper's bound, this is an open problem in structural graph theory whose resolution requires either finding an explicit extremal family or refining the core-reduction technique. It is currently intractable for Lean formalization because Mathlib lacks matching cover theory and claw-free graph decompositions.

### OP-177 · Bounded fault-tolerant metric dimension for maximal outerplanar graphs of fixed metric dimension

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.13374, Theorem 2; the paper does not ask it — *On the fault-tolerant metric dimension of maximal outerplanar graphs*

Let $G = (V, E)$ be a maximal outerplanar graph. Let $\beta(G)$ denote the metric dimension of $G$ (the minimum cardinality of a resolving set of $G$) and $\beta'(G)$ denote the fault-tolerant metric dimension of $G$ (the minimum cardinality of a fault-tolerant resolving set of $G$). For each integer $k \ge 3$, does there exist a constant $C(k)$, depending only on $k$, such that every maximal outerplanar graph $G$ with $\beta(G) = k$ satisfies $\beta'(G) \le C(k)$?

*Why:* Theorem 2 proves that every MOP of order at least 7 with metric dimension β(G) = 2 has fault-tolerant metric dimension bounded between 4 and 6, independently of the order n of the graph. On the other hand, the paper conjectures that the general maximum of β'(G) is ceil(n/2), attained by fan graphs, which have metric dimension growing with n. It is left completely open whether fixing the metric dimension β(G) = k to any constant k ≥ 3 forces the fault-tolerant metric dimension β'(G) to remain bounded by a constant C(k) independent of n.

*In Lean:* Stated in Lean over `SimpleGraph V` with `Fintype V`. The metric dimension `β(G)` is the minimum size of a resolving set, and `β'(G)` is the minimum size of a fault-tolerant resolving set. The open question is an existential statement: `∀ k ≥ 3, ∃ C : ℕ, ∀ G : SimpleGraph V, IsMOP G → β G = k → β' G ≤ C`. Small cases can be explored computationally for small orders.

*Note:* referee: vetoed (tractability 1) -- While a natural follow-up to the paper's k = 2 result, this question is an open combinatorial problem whose truth value is unknown, and Mathlib currently lacks both outerplanar graph theory and metric dimension basics. A more viable target would be to define resolving sets in Lean and formalize the baseline theorem for k = 2 first.

### OP-190 · Optimality of the 7-color bound for 2-frugal coloring of maximum degree 4 planar graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.12640, Theorem 1.3; the paper does not ask it — *Frugal coloring in planar graphs with maximum degree 4 and 5*

Does there exist a finite simple planar graph $G$ with maximum degree at most 4 that requires 7 colors for every $2$-frugal proper vertex coloring (that is, such that $\chi_2^f(G) = 7$), or is the maximum value of $\chi_2^f(G)$ over all planar graphs with $\Delta(G) \le 4$ at most 6?

*Why:* Theorem 1.3 proves that every planar graph with maximum degree at most 4 has a 2-frugal coloring with at most 7 colors. However, the paper gives no lower bound construction or example of a planar graph with maximum degree 4 that actually requires 7 colors for a 2-frugal coloring, leaving open whether the true maximum chromatic number is 7 or at most 6.

*In Lean:* Stated as an existential proposition: `∃ (V : Type) [Fintype V] (G : SimpleGraph V) (h_planar : IsPlanar G) (h_deg : G.maxDegree ≤ 4), ∀ (c : G.Coloring (Fin 6)), ¬ IsTwoFrugal c`. For any fixed small order, existence of a 4-regular planar graph requiring 7 colors is decidable by exhaustive enumeration and SAT checking.

*Note:* referee: vetoed (tractability 1) -- Settling whether the bound is 6 or 7 is an open graph-coloring problem requiring either a nontrivial lower-bound construction or a refined discharging argument; moreover, Mathlib currently lacks a theory of planar graphs and discharging.

### OP-194 · Chromatic lower bound for G-stable Kneser graphs of paths and cycles

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.17884, Theorem 1.5; the paper does not ask it — *The chromatic number of $G$-stable Kneser graphs*

Let $k \ge 2$, and let $G$ be a graph on $n \ge 2k$ vertices whose connected components are $c$ paths and cycles. Does the chromatic number of the $G$-stable Kneser graph satisfy $\chi(\operatorname{KG}(G, k)) \ge n - 2k + 3 - c$? In particular, if $G$ is a disjoint union of $p$ paths, does $\chi(\operatorname{KG}(G, k)) \ge n - 2k + 3 - p$?

*Why:* The paper proves the lower bound $\chi(\operatorname{KG}(G,k)) \ge n - 2k + 3 - c$ when $G$ is a disjoint union of $c$ cycles (Theorem 1.5). Since paths can be embedded as subgraphs of cycles and deleting edges only increases independent sets (thereby enlarging the stable Kneser graph), it is natural to ask whether the same lower bound holds when some or all of the $c$ components are paths.

*In Lean:* Stated using `SimpleGraph` where every connected component is isomorphic to a path or cycle, and counting components. Small finite instances can be checked using `decide`.

*Note:* referee: vetoed (significance 1, novelty 1, depth 1) -- This follows immediately from the baseline by subgraph monotonicity: since deleting edges only adds independent sets, $\operatorname{KG}(H, k)$ is an induced subgraph of $\operatorname{KG}(G, k)$ whenever $G \subseteq H$ on the same vertex set, so $\chi(\operatorname{KG}(G, k)) \ge \chi(\operatorname{KG}(H, k))$. Any disjoint union of paths embeds into a single cycle $C_n$ (for $n \ge 2k \ge 4$), immediately giving the strictly stronger bound $\chi(\operatorname{KG}(G, k)) \ge n - 2k + 2 \ge n - 2k + 3 - p$ from Schrijver's theorem.

### OP-251 · Exact order of (r, z, 4)-mixed cages in the subcritical degree regime

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.14110, Section 6, after Theorem 6.3; the paper does not ask it — *New mixed cages, bounds and computational results*

Let $r \geq 1$ and $z \geq 2$ be integers with $(r,z) \neq (1,2)$ such that $r < 2z - 2$. What is the exact value of the minimum order $n(r,z,4)$ of an $(r,z,4)$-mixed cage? In particular, for which pairs $(r,z)$ does $n(r,z,4)$ attain the upper bound $2r+4z$, and does $n(r,z,4)$ attain the lower bound $3r+2z+2$ for any $r \geq 2$?

*Why:* Theorem 6.3 establishes the exact mixed cage order n(r,z,4) = 2r + 4z for r >= 2z - 2, and the lower bound n(r,z,4) >= 3r + 2z + 2 for r <= 2z - 2 (with (r,z) != (1,2)). However, in the regime r < 2z - 2, a gap remains between 3r + 2z + 2 and 2r + 4z. Computational data indicates that while some cases with r < 2z - 2 attain 2r + 4z (e.g. n(2,3,4) = 16 and n(3,3,4) = 18), others do not (e.g. n(2,4,4) = 16 < 20 and n(2,5,4) = 20 < 24). The exact value of n(r,z,4) across this entire subcritical regime remains uncharacterized.

*In Lean:* Using the Lean 4 definition of an (r,z,g)-mixed graph, define n(r,z,4) as the minimum order of such a graph. For specific small parameter pairs (such as r=2, z=4 or r=2, z=5), the existence of an (r,z,4)-mixed graph of order N is a finite combinatorial problem decidable by exhaustive backtracking or SAT encoding.

*Note:* referee: vetoed (tractability 1) -- This is an open-ended inquiry rather than a formalizable conjecture, and the sub-question of whether the lower bound 3r+2z+2 is attained for r >= 2 is already answered affirmatively by the small case (r,z) = (2,4), where 3(2)+2(4)+2 = 16 = n(2,4,4). Furthermore, Mathlib currently lacks any infrastructure for mixed graphs and mixed cages.

### OP-299 · Uniqueness of Manhattan spectral distance minimizer for complete multipartite graphs

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.18636, Remark 16; the paper does not ask it — *Two conjectures on the cospectrality of complete tripartite graphs are false*

Let $n \ge 3$ be an integer. Let $\mathcal{M}_{3n}$ denote the family of graphs of order $3n$ of the form $t K_1 \cup K_{n_1, \ldots, n_k}$ with $t \ge 0$, $k \ge 1$, $n_i \ge 1$, and $t + \sum_{i=1}^k n_i = 3n$. For any two graphs $G_1, G_2$ of order $3n$ with sorted adjacency eigenvalues $\lambda_1 \ge \cdots \ge \lambda_{3n}$, let $\sigma(G_1, G_2) = \sum_{i=1}^{3n} |\lambda_i(G_1) - \lambda_i(G_2)|$. Is it true that for all $n \ge 3$, the minimum of $\sigma(K_{n,n,n}, H)$ over all graphs $H \in \mathcal{M}_{3n} \setminus \{K_{n,n,n}\}$ is attained uniquely at $H \cong K_{n-1,n,n+1}$?

*Why:* Theorem 15 proves that for the Euclidean distance $\sigma^{(2)}$, the leading asymptotic term over all complete multipartite graphs with isolated vertices is uniquely minimized by $K_{n-1,n,n+1}$ (and verified exact for $4 \le n \le 40$). For the Manhattan spectral distance $\sigma$, Remark 16 notes that the unique minimizer among all $t K_1 \cup K_{n_1, \ldots, n_k}$ of order $3n$ was verified computationally only for $3 \le n \le 14$. The question of whether this holds for all $n \ge 3$ remains open.

*In Lean:* Can be stated in Lean using `SimpleGraph.IsCompleteMultipartite` from `Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite` with disjoint union of isolated vertices `t • K₁`, and spectral distance defined via eigenvalues of `SimpleGraph.adjMatrix`. For any fixed $n$, the optimization over complete multipartite graphs of order $3n$ is finite and can be checked by evaluating the characteristic polynomials of candidate part partitions.

*Note:* referee: scored 2.77 -- A solid, well-grounded question directly continuing Remark 16 and Theorem 15 within the structured family of multipartite graphs, already checked up to n = 14. Formalization will require building theory for secular equations of complete multipartite graphs in Mathlib.

### OP-327 · Elphick-Wocjan conjecture for graphs with two positive eigenvalues and zero nullity

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.21388, Sec. 3, after Example 3.8; the paper does not ask it — *Stronger Spectral Bound for Clique Number*

Let $t$ be an integer with $5 \le t \le 12$ and let $n_1, \dots, n_t$ be positive integers. Let $G = B_t(n_1, \dots, n_t)$ be the generalized lexicographic product of the graph $G_t$ (as defined in Definition 2.1) with cliques $K_{n_1}, \dots, K_{n_t}$, having $n = \sum_{i=1}^t n_i$ vertices. Let $s^+(G) = \sum_{\lambda_i > 0} \lambda_i^2$ be the sum of squares of the positive adjacency eigenvalues of $G$. Does the Elphick-Wocjan inequality $\sqrt{s^+(G)} \le n(1 - 1/\omega(G))$ hold for every such graph $G$?

*Why:* The paper establishes the Elphick-Wocjan conjecture for all graphs $B_3(n_1, n_2, n_3)$ (Corollary 3.4) and $B_4(n_1, n_2, n_3, n_4)$ (Corollary 3.6). By a classification theorem of connected graphs with two positive eigenvalues and zero nullity (Theorem 2.2), every such connected graph is of the form $B_t(n_1, \dots, n_t)$ for some $3 \le t \le 12$. The paper observes in Example 3.8 that while its stronger bound $\sqrt{\sum_{\lambda_i \ne -1} \lambda_i^2} \le n(1 - 1/\omega)$ fails on $B_5(1,2,1,1,1)$, the Elphick-Wocjan conjecture itself still holds there. Settling whether the conjecture holds for all $B_t(n_1, \dots, n_t)$ with $5 \le t \le 12$ would completely resolve the conjecture for all connected graphs with two positive eigenvalues and zero nullity.

*In Lean:* The graphs $G_t$ are explicitly defined for each $t \in \{5, \dots, 12\}$. By Theorem 2.3, the spectrum of $B_t(n_1, \dots, n_t)$ consists of $-1$ with multiplicity $n - t$ and the eigenvalues of an explicit $t \times t$ matrix $M$. The clique number $\omega(G)$ is given in closed form in terms of $(n_1, \dots, n_t)$. In Lean, each fixed $t$ can be expressed as a parameterized family of $t \times t$ matrices, and the inequality can be studied analytically or verified on finite parameter grids.

*Note:* referee: vetoed (tractability 1) -- This should be tested computationally on small instances first—specifically the base graphs G₅ through G₁₂ and small blowups with nᵢ ∈ {1, 2}—especially since the paper's stronger bound already fails on B₅(1,2,1,1,1) (n = 6). Furthermore, Mathlib currently lacks the spectral graph theory and equitable partition machinery needed to pursue this.

### OP-353 · Minimum order of a plane triangulation requiring four colours for closed-neighbourhood conflict-free colouring

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.22559, Section 4.1, after Theorem 17; the paper does not ask it — *Four colours are needed for closed-neighbourhood conflict-free colouring of all planar graphs*

What is the minimum number of vertices of a plane triangulation $T$ such that $\chi_{\mathrm{iCFc}}(T) = 4$? In particular, does there exist a plane triangulation on fewer than 80 vertices with $\chi_{\mathrm{iCFc}}(T) = 4$?

*Why:* The paper proves that for every 2-connected plane graph $H$ with chromatic number 4, the plane triangulation $G(H)$ obtained by gadget replacement has $\chi_{\mathrm{iCFc}}(G(H)) = 4$. For the smallest choice $H = K_4$, this triangulation has $13 \cdot 6 + 2 = 80$ vertices. The paper leaves open whether 80 is minimal for plane triangulations, or whether a much smaller plane triangulation requiring four colours exists.

*In Lean:* In Lean 4 with `SimpleGraph`. A plane triangulation is a maximal planar graph. The property that every closed neighbourhood has a uniquely coloured vertex for at most 3 colours can be formalized over finite graphs. The question asks for the minimum `Fintype.card V` among plane triangulations with no 3-CF-colouring. For small fixed orders, existence of a 3-CF-colouring is decidable by `decide` on each graph.

*Note:* referee: scored 2.00 -- The bound of 80 vertices is an artifact of an unoptimized gadget reduction on K_4 that the reader's own rationale already doubts; moderate-sized triangulations (e.g. order 25–40) or simple gadget pruning will almost certainly beat 80, keeping significance and depth at 2.

### OP-383 · Extremal graphs for two-component star forest size Ramsey numbers

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.25958, Thm 1.2; the paper does not ask it — *Size Ramsey numbers of star forests with two components on one side*

Let $a \ge b \ge 1$ and $n_1 \ge \cdots \ge n_q \ge 1$ be positive integers. Is it true that every graph $G$ satisfying $G \to (K_{1,a} \sqcup K_{1,b}, \bigsqcup_{i=1}^q K_{1,n_i})$ with edge count $e(G) = \hat{r}(K_{1,a} \sqcup K_{1,b}, \bigsqcup_{i=1}^q K_{1,n_i})$ is isomorphic to a disjoint union of stars?

*Why:* The paper determines the exact value of the size Ramsey number of a two-component star forest versus an arbitrary star forest, and proves that this minimum is attained by a disjoint union of q+1 stars. However, it does not characterize the extremal graphs. Prior work characterized size Ramsey minimal graphs for a single star versus a star forest and for tuples of uniform star forests (arXiv:2606.04439), but the structure of all extremal graphs in the two-component setting remains uncharacterized.

*In Lean:* Define `IsSizeRamseyMinimal G F H` as `G → (F, H)` and `G.edgeFinset.card = sizeRamseyNumber F H`. The property that G is a disjoint union of stars can be stated as: every connected component of G is a star graph (i.e. has a vertex connected to all other vertices of the component, and no edges between other vertices). For small parameters, this can be tested by exhaustive search over graphs of size up to the formula bound.

*Note:* referee: vetoed (significance 1, depth 1) -- The conjecture fails on small instances: for $a=b=1, q=1, n_1=2$, the 4-cycle $C_4$ satisfies $C_4 \to (2K_2, K_{1,2})$ with $e(C_4) = 4 = \hat{r}(2K_2, K_{1,2})$, and for $a=2, b=1, q=1, n_1=2$, the 5-cycle $C_5$ satisfies $C_5 \to (K_{1,2} \sqcup K_2, K_{1,2})$ with $e(C_5) = 5 = \hat{r}(K_{1,2} \sqcup K_2, K_{1,2})$; neither is a disjoint union of stars.

### OP-453 · Sharp lower bound on the number of vertex-removal invariant vertices in trees

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.26912, Thm. 2.21; the paper does not ask it — *Vertex Removal and Vertex-Edge Domination*

Let $T$ be a tree on $n \ge 3$ vertices, and let $V^0(T) = \{v \in V(T) : \gamma_{ve}(T - v) = \gamma_{ve}(T)\}$, where $\gamma_{ve}(G)$ is the minimum cardinality of a vertex-edge dominating set of $G$. What is the sharp lower bound on $|V^0(T)|$ as a function of $n$? In particular, does there exist an infinite sequence of trees $T_n$ with $|V(T_n)| \to \infty$ such that $|V^0(T_n)| = 1$, or does $\min \{|V^0(T)| : T \text{ is a tree of order } n\} \to \infty$ as $n \to \infty$?

*Why:* Theorem 2.21 proves that every tree T of order at least 3 has V^0(T) nonempty, i.e., |V^0(T)| >= 1. The paper does not address whether |V^0(T)| can equal 1 for arbitrarily large trees, or whether the minimum cardinality of V^0(T) grows as a function of the order n.

*In Lean:* For `(T : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree) (hn : Fintype.card V = n)`, define `V0 T : Finset V` as the finset of vertices `v` satisfying `gammaVe (T.induce {v}ᶜ) = gammaVe T`. The minimum of `(V0 T).card` over all trees of size `n` can be computed for small `n` (e.g. `n ≤ 10`) via exhaustive generation and `decide`.

*Note:* referee: scored 2.60 -- Small instances refute the $|V^0(T)| = 1$ branch: all trees on $3 \le n \le 6$ vertices satisfy $|V^0(T)| \ge 2$, and any support vertex with at least two leaves forces all those leaves into $V^0$. The question should ask whether $\min \{|V^0(T)| : |V(T)| = n\}$ is bounded by a constant (such as 2) or tends to infinity with $n$.

### OP-454 · Characterization of extremal graphs achieving equality in the vertex-edge domination deletion bound

- **topic** graphs · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.26912, Cor. 2.19; the paper does not ask it — *Vertex Removal and Vertex-Edge Domination*

Let $G$ be a finite simple graph. Let $V^0(G) = \{v \in V(G) : \gamma_{ve}(G-v) = \gamma_{ve}(G)\}$ and $V^+(G) = \{v \in V(G) : \gamma_{ve}(G-v) > \gamma_{ve}(G)\}$, where $\gamma_{ve}$ denotes the vertex-edge domination number. For all graphs with $V_{\mathrm{fix}}^0(G) = \emptyset$ (in particular, all forests), Corollary 2.19 yields $|V^0(G)| \ge 2|V^+(G)|$. Characterize the finite connected graphs $G$ satisfying $V^+(G) \neq \emptyset$ and $|V^0(G)| = 2|V^+(G)|$.

*Why:* Corollary 2.19 establishes |V^0(G)| >= 3|V_fix^0(G)| + 2|V^+(G)| for all graphs, which implies |V^0(G)| >= 2|V^+(G)| whenever V_fix^0(G) is empty (such as for all forests, by Corollary 2.23). The paper questions whether these coefficients can be improved; characterizing the graphs achieving equality |V^0(G)| = 2|V^+(G)| with V^+(G) nonempty determines whether the factor 2 is optimal and what structural properties extremal graphs must satisfy.

*In Lean:* Using `gammaVe` on `SimpleGraph V` with `[Fintype V]`, define `V0 G` as vertices `v` with `gammaVe (G.induce {v}ᶜ) = gammaVe G`, and `VPlus G` as vertices `v` with `gammaVe (G.induce {v}ᶜ) > gammaVe G`. Extremal graphs achieving `(V0 G).card = 2 * (VPlus G).card` with `(VPlus G).card > 0` can be searched and verified computationally on small orders.

*Note:* referee: scored 2.17 -- Characterizing extremal graphs presupposes equality is achievable, but the paper already questions whether the coefficient 2 can be improved, and for $\gamma_{ve}(G) = 1$ no graph achieves equality with $V^+ \neq \emptyset$. The question should first ask whether $|V^0(G)| = 2|V^+(G)|$ is achievable at all with $V^+ \neq \emptyset$, rather than seeking a full characterization.

### OP-167 · Symmetry of tournament minimum rank under dijoins

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.13798, Conjecture 4.1; the paper does not ask it — *On the failure of additivity of inversion numbers for dijoins*

Let $D$ be a finite tournament on vertex set $\{v_1, \dots, v_n\}$. A symmetric matrix $M \in \mathbb{F}_2^{n \times n}$ is called a decycling matrix for $D$ if reversing the orientation of all directed edges $v_i v_j$ for which $M_{ij} = 1$ yields an acyclic tournament. The tournament minimum rank $\operatorname{tmr}(D)$ is the minimum of $\operatorname{rank}_{\mathbb{F}_2}(M)$ over all decycling matrices $M$ for $D$. For any two finite tournaments $D_1$ and $D_2$, does the equality $\operatorname{tmr}(D_1 \to D_2) = \operatorname{tmr}(D_2 \to D_1)$ hold?

*Why:* Conjecture 4.1 poses symmetry for the inversion number. The authors observe that the rank of a decycling matrix for a dijoin depends on how the transitive orders of the two tournaments intertwine, and reversing the dijoin alters this intertwining. They explicitly note their suspicion that asymmetry can occur for large tournaments and that the same question applies with tournament minimum rank in place of inversion number ('and similarly with tmr in place of inv'). Settling symmetry for tournament minimum rank is the natural linear algebraic formulation of the problem.

*In Lean:* In Lean, decycling matrices can be represented as symmetric matrices `M : Matrix (Fin n) (Fin n) (ZMod 2)` using Mathlib's linear algebra library. A matrix decycles a tournament on `Fin n` if flipping arcs where `M i j = 1` results in an acyclic tournament. The tournament minimum rank `tmr D` is the infimum of `M.rank` over all decycling symmetric matrices `M`. The symmetry statement `tmr (D₁ → D₂) = tmr (D₂ → D₁)` is a direct equality of natural numbers. For tournaments of small order (e.g. `n₁ + n₂ ≤ 6`), this is decidable by exhaustive computation (`decide`).

*Note:* referee: scored 2.54 -- A finite search over small tournaments (pairs of tournaments on 3 to 6 vertices, such as the 3-cycle and transitive tournaments) is very likely to settle this question, especially given the suspicion that asymmetry can occur. If small cases already refute symmetry, significance and depth are at most 2.

### OP-186 · Shortness exponent of r-connected simplicial d-polytopes in dimension at least five

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.12836, Cor. 1.10; the paper does not ask it — *Connectivity, toughness, and hamiltonicity of simplicial polytopes*

Let $d \ge 5$ and $r \ge d$ be integers, and let $\mathcal{S}_{d,r}$ denote the family of 1-skeleta (graphs) of simplicial $d$-polytopes having vertex connectivity exactly $r$. Is the Grünbaum--Walther shortness exponent $\sigma(\mathcal{S}_{d,r}) := \liminf_{G \in \mathcal{S}_{d,r}, |V(G)| \to \infty} \frac{\log c(G)}{\log |V(G)|}$ strictly less than $1/2$, where $c(G)$ denotes the circumference (length of a longest cycle) of $G$? In particular, can it achieve the Moon--Moser value $\log_d 2$?

*Why:* The paper proves (Corollary 1.10) that for every d >= 4 and every r >= d, the family of graphs of simplicial d-polytopes with connectivity exactly r has shortness exponent at most 1/2. For d = 4, this matches the Moon--Moser (1967) bound of log_4 2 = 1/2. However, for d >= 5, Moon and Moser obtained a shortness exponent of at most log_d 2 < 1/2 using Kleetopes of a simplex, whose 1-skeleta have connectivity exactly d. The paper leaves open whether the shortness exponent of the family of simplicial d-polytopes with prescribed connectivity r can be strictly less than 1/2 when d >= 5 and r >= d (for instance reaching log_d 2), or whether the connectivity requirement or the bipartite-like obstruction forces 1/2 as the optimal exponent.

*In Lean:* In Lean 4, graphs are represented using `SimpleGraph V`. Defining convex polytopes and their 1-skeleta requires formalizing the face lattice of bounded convex polyhedra in `ℝ^d`. A simplicial d-polytope is one whose proper faces are simplices. Vertex connectivity is defined via `SimpleGraph.Connected` under vertex deletion. The circumference `c(G)` is the maximum length of a cycle in `SimpleGraph.Walk.IsCycle`. The shortness exponent is defined as the liminf of `Real.log (c(G)) / Real.log (Fintype.card V)` over sequences in `S_{d,r}` with vertex count tending to infinity.

*Note:* referee: scored 2.17 -- Quantified too widely: for the boundary case r = d, Moon and Moser (1963) already established that iterated Kleetopes of a simplex have vertex connectivity exactly d and shortness exponent log_d 2 < 1/2. The problem only becomes meaningful and open in the range r ≥ d + 1.

### OP-208 · Tuza's conjecture for dense graphs with linear edge deficiency at parameter c = 2

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15539, Theorem 1.3; the paper does not ask it — *Tuza's Conjecture under an Edge-Count Condition*

Does there exist an integer $n_0$ such that every finite simple graph $G$ on $n \ge n_0$ vertices with at least $n^2/4 - 2n$ edges satisfies $\tau(G) \le 2\nu(G)$, where $\nu(G)$ is the maximum size of a triangle packing and $\tau(G)$ is the minimum size of a triangle cover?

*Why:* Theorem 1.3 establishes that for every fixed constant $c < 2$, every sufficiently large $n$-vertex graph $G$ with $e(G) \ge n^2/4 - cn$ satisfies $\tau(G) \le 2\nu(G)$. By Proposition 1.2, establishing this property for all fixed $c \ge 0$ is equivalent to proving Tuza's conjecture in full generality. In Case 3 of the proof of Theorem 1.3, an inequality of the form $(2 - c)n \le O(n^{2/3})$ yields a contradiction for large $n$ only under the strict inequality $c < 2$. Thus $c = 2$ is the first open boundary case where this proof method fails.

*In Lean:* Stated in Lean 4 using Mathlib's `SimpleGraph` on `Fin n`. For a graph $G$, $e(G)$ is `G.edgeFinset.card`. The problem asks: `∃ n₀ : ℕ, ∀ (n : ℕ) (hn : n ≥ n₀) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.edgeFinset.card ≥ (n^2 / 4 : ℤ) - 2 * n → tau G ≤ 2 * nu G`. For any fixed $n$, checking whether all graphs on $n$ vertices with the edge condition satisfy $\tau(G) \le 2\nu(G)$ is decidable by exhaustive search on a computable mirror.

*Note:* referee: vetoed (tractability 1) -- This isolates the exact boundary where the paper's (2 - c)n ≤ O(n^{2/3}) estimate ceases to yield a contradiction; resolving c = 2 requires either refining the structural stability bounds or a new idea, and Mathlib currently lacks the extremal graph theory machinery to support this.

### OP-298 · Cospectrality minimizer of complete tripartite graphs K_{n,n,n}

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.18636, Sec. 5; the paper does not ask it — *Two conjectures on the cospectrality of complete tripartite graphs are false*

Let $n \ge 4$ be an integer, and let $\mathcal{G}_{3n}$ denote the set of all simple undirected graphs on $3n$ vertices up to isomorphism. Let $H_n = (n-1)K_1 \nabla (K_1 \cup K_{n,n})$ be the graph on $3n$ vertices obtained from the complete tripartite graph $K_{n-1, n, n}$ with parts of size $n-1, n, n$ by adding a single vertex adjacent to all $n-1$ vertices of the first part. Is $H_n$ the unique spectrally nearest graph to $K_{n,n,n}$ in $\mathcal{G}_{3n}$ with respect to both the Manhattan spectral distance $\sigma(G_1, G_2) = \sum_{i=1}^{3n} |\lambda_i(G_1) - \lambda_i(G_2)|$ and the squared Euclidean spectral distance $\sigma^{(2)}(G_1, G_2) = \sum_{i=1}^{3n} (\lambda_i(G_1) - \lambda_i(G_2))^2$? That is, does the cospectrality of $K_{n,n,n}$ satisfy $\mathrm{cs}(K_{n,n,n}) = \sigma(K_{n,n,n}, H_n)$ and $\mathrm{cs}^{(2)}(K_{n,n,n}) = \sigma^{(2)}(K_{n,n,n}, H_n)$ for all $n \ge 4$, with $H_n$ as the unique minimizer?

*Why:* The authors disprove the 2022 conjectures by showing that for all $n \ge 3$, the rank-4 graph $H_n$ satisfies $\sigma(K_{n,n,n}, H_n) < \sigma(K_{n,n,n}, K_{n-1,n,n+1})$ and $\sigma^{(2)}(K_{n,n,n}, H_n) < \sigma^{(2)}(K_{n,n,n}, K_{n-1,n,n+1})$, establishing the upper bounds $\mathrm{cs}(K_{n,n,n}) \le 1 + o(1)$ and $\mathrm{cs}^{(2)}(K_{n,n,n}) \le 1/2 + o(1)$. For $n=3$, earlier work proved that $H_3$ is the unique spectrally nearest graph to $K_{3,3,3}$ in both metrics. However, whether $H_n$ is the unique minimizer for all $n \ge 4$, or whether some other graph is even closer, remains open.

*In Lean:* In Lean 4, graphs are represented via `SimpleGraph (Fin (3*n))`. Adjacency matrices are provided in `Mathlib.Combinatorics.SimpleGraph.AdjMatrix`, and their real eigenvalues in non-increasing order are given by `Matrix.IsHermitian.eigenvalues₀` from `Mathlib.Analysis.Matrix.Spectrum`. The Manhattan and Euclidean spectral distances $\sigma$ and $\sigma^{(2)}$ between two graphs on $3n$ vertices are defined as the $\ell_1$ and $\ell_2^2$ norms of the difference of their sorted eigenvalue vectors. For small fixed values of $n$ (such as $n=4$), the question is decidable by exhaustive computation over graph isomorphism classes or by branch-and-bound eigenvalue bounding.

*Note:* referee: vetoed (tractability 1) -- Extrapolating from an ad-hoc counterexample H_n to claiming it is the unique global spectral minimizer over all 3n-vertex graphs is unmotivated and likely false. Proving global minimality across all graphs of order 3n is completely intractable both mathematically and in Lean.

### OP-368 · Multiplicative Merino-Welsh inequality for planar graphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.25817, Thm 1.1; the paper does not ask it — *The multiplicative Merino--Welsh inequality for chordal graphs*

Let $G$ be a finite connected bridgeless planar graph. Let $\tau(G)$ denote the number of spanning trees of $G$, $\alpha(G)$ the number of acyclic orientations of $G$, and $\alpha^*(G)$ the number of totally cyclic orientations of $G$. Does the multiplicative Merino-Welsh inequality $\alpha(G)\alpha^*(G) \ge \tau(G)^2$ hold for all such graphs $G$?

*Why:* The paper settles the multiplicative Merino-Welsh inequality for chordal graphs, which have arbitrary clique number but no induced long cycles. The other canonical family of graphs where Tutte polynomial dualities are natural is planar graphs, where spanning trees and orientations are dual under planar duality: $\tau(G^*) = \tau(G)$ and $\alpha(G) = \alpha^*(G^*)$. Whether $\alpha(G)\alpha^*(G) \ge \tau(G)^2$ holds for all connected bridgeless planar graphs remains an open and natural frontier.

*In Lean:* In Lean 4 with Mathlib's `SimpleGraph`, planar graphs can be characterized via combinatorial embeddings or forbidden minors ($K_5$ and $K_{3,3}$). For any fixed planar graph, the orientation and tree counts are computable, so counterexamples of bounded size can be searched for or ruled out via `decide`.

*Note:* referee: vetoed (tractability 1) -- This is the planar case of the multiplicative Merino-Welsh conjecture (Conde-Merino 2009), a well-known open problem. While mathematically significant, it is intractable for formalization: the result is wide open in the literature, and Mathlib currently lacks Tutte polynomials, orientation enumerations, and planar duality.

### OP-375 · Eventual stabilization of the zero forcing number of generalized Petersen graphs at 2k + 2

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.24059, Theorem 1.1; the paper does not ask it — *Sharp zero forcing numbers for the generalized Petersen graphs $P(n,3)$ and $P(n,4)$*

Let $k \ge 5$ be an integer. For an integer $n > 2k$, let $P(n,k)$ denote the generalized Petersen graph with vertex set $\{u_i, v_i : i \in \mathbb{Z}/n\mathbb{Z}\}$ and edges $u_i u_{i+1}$, $u_i v_i$, and $v_i v_{i+k}$ for all $i \in \mathbb{Z}/n\mathbb{Z}$. Let $Z(G)$ denote the zero forcing number of a graph $G$. Does there exist an integer $N(k)$ such that for every $n \ge N(k)$, $Z(P(n,k)) = 2k + 2$?

*Why:* Prior work in 2018 proved that $Z(P(n,k)) \le 2k+2$ for all $n > 2k$. The present paper establishes that $Z(P(n,3)) = 8 = 2(3)+2$ for all $n \ge 13$ and $Z(P(n,4)) = 10 = 2(4)+2$ for all $n \ge 18$. The authors cite prior work asking for stabilization thresholds and uniform lower bounds for $k \ge 4$. However, whether $Z(P(n,k))$ eventually stabilizes at $2k+2$ for every fixed $k \ge 5$ remains open.

*In Lean:* Generalized Petersen graphs $P(n,k)$ can be defined as a `SimpleGraph (Fin 2 × ZMod n)`. The zero forcing number $Z(G)$ is the minimum cardinality of a set of vertices whose closure under the standard color-change rule is the full vertex set. The problem asks to prove or disprove $\forall k \ge 5, \exists N, \forall n \ge N, Z(P(n,k)) = 2k+2$.

*Note:* referee: vetoed (tractability 1) -- A natural open problem that extends the stabilization phenomenon from k <= 4 to general k. However, resolving this for all k is an open mathematical conjecture where existing proofs rely on case-heavy fort analyses, and Mathlib currently lacks even the basic definition and theory of zero forcing.

### OP-460 · Reduction of Small Quasi-Kernel Conjecture to Large Quasi-Kernel Conjecture

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.29659, Sec. 1, after Conjecture 2; Sec. 4, Theorem 2; the paper does not ask it — *Small and Large Quasi-Kernels in General Digraphs*

Does the large quasi-kernel hypothesis imply the small quasi-kernel conjecture? Specifically, if every finite digraph on n vertices contains a quasi-kernel Q such that |N^+[Q]| >= n/2, does it follow that every source-free finite digraph on n vertices contains a quasi-kernel of size at most n/2?

*Why:* The work in arXiv:2404.07305 proved that if every source-free n-vertex digraph has a quasi-kernel of size at most n/2, then every n-vertex digraph has a quasi-kernel with |N^+[Q]| >= n/2. In the converse direction, prior work in 2025 proved that the large quasi-kernel hypothesis implies the weaker bound |Q| <= 2n/3, and this paper establishes a reduction (Theorem 2) for sublinear bounds, which for linear f(n') = n'/2 gives |Q| <= (1 - (3*sqrt(2)-4)/(6*sqrt(2)))*n ≈ 0.9714n. It remains open whether the large quasi-kernel hypothesis implies the full n/2 bound of the small quasi-kernel conjecture, which would establish the complete equivalence of the two central conjectures in the area.

*In Lean:* In Lean 4, with a finite digraph type `V` with `[Fintype V]` and `Adj : V → V → Prop`, define independent sets (`∀ u v ∈ Q, ¬ Adj u v`) and quasi-kernels (`IsIndependent Q ∧ ∀ v, v ∈ Q ∨ (∃ u ∈ Q, Adj u v) ∨ (∃ u ∈ Q, ∃ w, Adj u w ∧ Adj w v)`), and closed out-neighborhood `N^+[Q] = Q ∪ {v | ∃ u ∈ Q, Adj u v}`. The problem asks whether `(∀ (V : Type) [Fintype V] (G : Digraph V), ∃ Q : Finset V, IsQuasiKernel Q ∧ 2 * (N^+[Q]).card ≥ Fintype.card V) → (∀ (V : Type) [Fintype V] (G : Digraph V), (∀ v, ∃ u, Adj u v) → ∃ Q : Finset V, IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V)`. Small finite instances can be checked by exhaustive search (`decide`).

*Note:* referee: vetoed (tractability 1) -- While establishing full equivalence between the large and small quasi-kernel conjectures is a significant open question, the mathematical step from 2n/3 to n/2 is currently unknown and Mathlib lacks even basic quasi-kernel foundations. Formalizing the Chvátal–Lovász quasi-kernel theorem and the known 2n/3 reduction would be a much more tractable first milestone.

### OP-480 · Three-colour bipartite Ramsey number of even cycles for all n >= 2

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.29813, Thm 1.1; the paper does not ask it — *The three-colour bipartite Ramsey number of sufficiently long even cycles*

Does the equality br_3(C_{2n}) = 3n hold for every integer n >= 2, where br_3(C_{2n}) is the minimum integer N such that every 3-edge-colouring of the complete bipartite graph K_{N,N} contains a monochromatic cycle C_{2n}?

*Why:* Theorem 1.1 proves that the three-colour bipartite Ramsey number br_3(C_{2n}) equals 3n for all sufficiently large n, while Proposition 1.2 provides an explicit construction showing br_3(C_{2n}) >= 3n for every n >= 2. However, the upper bound uses regularity and multi-scale extraction arguments that only apply above an unspecified large constant n_0, leaving open whether br_3(C_{2n}) = 3n holds for all n >= 2 without exception.

*In Lean:* In Lean 4, for a given natural number n >= 2, let G = SimpleGraph.completeBipartiteGraph (Fin (3*n)) (Fin (3*n)). One asks whether for every 3-coloring χ : G.edgeSet → Fin 3, there exists a monochromatic subgraph isomorphic to a cycle of length 2n. Together with the lower bound construction on K_{3n-1, 3n-1}, this asserts br_3(C_{2n}) = 3n. Small cases such as n = 2, 3 can be framed as finite combinatorial search problems.

*Note:* referee: scored 2.00 -- The question is quantified too widely: the base case n = 2 is already false because K_{6,6} admits a 3-colouring without C_4 (showing br_3(C_4) >= 7 > 6). The question only means something for n >= 3, or phrased as determining the exact threshold n_0 above which br_3(C_{2n}) = 3n holds.

### OP-490 · Order-Dependent Bound on Shortest Optimal Strategy Length in Graph Water Transport

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.31499, Section 6, after Theorem 3; the paper does not ask it — *Water Transport on 3-Spiders: Unbounded Lengths of Shortest Optimal Strategies*

Does there exist a function $f: \mathbb{N} \to \mathbb{N}$ such that for every finite connected simple graph $G$ with $|V(G)| = n$, every target vertex $x \in V(G)$, and every nonnegative initial weight function $\omega: V(G) \to \mathbb{R}_{\ge 0}$, the minimum number of connected-set averaging operations $t(G, x, \omega)$ needed to attain the maximum reachable weight at $x$ satisfies $t(G, x, \omega) \le f(n)$?

*Why:* The paper shows that on 3-spiders $S(m,1,1)$ on $n = m+3$ vertices, the shortest optimal strategy length satisfies $t(S(m,1,1), o, \omega_m) \ge m+2 = n-1$. This rules out any uniform bound across all graphs of maximum degree 3, but is consistent with an upper bound depending on the order n. The paper leaves open whether $t(G, x, \omega)$ is bounded by some function $f(n)$ of the number of vertices $n$ alone, uniformly over all initial nonnegative weight functions.

*In Lean:* In Lean 4 with Mathlib's `SimpleGraph`, quantify over all connected graphs G with `Fintype.card V = n`, vertices x : V, and functions ω : V → ℝ with nonnegativity. Define reachable weights after k steps inductively. The question asks whether `∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [G.Connected] (x : V) (ω : V → ℝ), (∀ v, 0 ≤ ω v) → t G x ω ≤ f (Fintype.card V)`. Small vertex counts (e.g. n = 3, 4) can be verified by analyzing the finitely generated monoid of averaging projections.

*Note:* referee: scored 2.65 -- Because the number of connected simple graphs on n vertices is finite, the existence of f(n) is equivalent to asking whether \sup_\omega t(G, x, \omega) < \infty for each individual fixed graph G. This is a deep problem about semigroups of projection operators, but its broad quantification over all graphs makes formalization and progress far less tractable than on paths.

### OP-503 · Vertex-pancyclicity of 3-connected graphs with equal independence number and radius

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30165, Theorem 4; the paper does not ask it — *Connected graphs with equal independence number and radius*

Let $G$ be a 3-connected simple graph on $n \ge 3$ vertices with $\alpha(G) = \rad(G)$. Is $G$ vertex-pancyclic, meaning that for every vertex $v \in V(G)$ and each integer $k$ with $3 \le k \le n$, there exists a cycle of length $k$ containing $v$?

*Why:* The paper proves in Theorem 4 that every 3-connected graph with equal independence number and radius is pancyclic (it contains at least one cycle of every length from 3 to the order of the graph), based on a theorem of Gould, Luczak, and Pfender for 3-connected induced {K_{1,3}, N_{2,1,1}}-free graphs. Pancyclicity only asserts the existence of some cycle of each length. In claw-free graphs, any vertex of degree at least 3 is contained in a triangle because its neighborhood cannot contain an independent set of size 3; thus in any 3-connected graph with alpha = rad, every vertex lies in a 3-cycle. Whether every vertex belongs to cycles of all intermediate lengths up to n is open.

*In Lean:* In Lean 4, this would be formulated using Mathlib's `SimpleGraph`. A cycle of length $k$ containing vertex $v$ is a closed walk on $k$ distinct vertices with $v$ in its vertex set. Vertex-pancyclicity asserts that for each $v : V$ and each $k \in [3, n]$, there exists an induced or simple cycle of length $k$ containing $v$. Graph radius is the minimum eccentricity (using shortest-path distance), and independence number is the maximum cardinality of an independent set of vertices. For small orders $n$, instances are decidable by computation on finite graphs via `decide`.

*Note:* referee: scored 2.77 -- The question is quantified for n ≥ 3, but 3-connected graphs by definition satisfy n ≥ κ(G) + 1 ≥ 4, so n = 3 is degenerate; the question is only meaningful for n ≥ 4. Furthermore, Ryjáček-type closures do not preserve vertex-pancyclicity, so lifting pancyclicity to vertex-pancyclicity requires delicate cycle-extension machinery that is completely absent from Mathlib.

### OP-511 · Optimal leading constant for maximum induced cographs in interval graphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.30299, Section 1, after Theorem 1; the paper does not ask it — *Cographs in chordal graphs*

For any finite simple graph $G$, let $\text{cg}(G)$ denote the maximum order of an induced cograph in $G$, that is, the maximum cardinality of a subset $X \subseteq V(G)$ such that the induced subgraph $G[X]$ contains no induced four-vertex path $P_4$. Every chordal graph on $n \ge 2$ vertices satisfies $\text{cg}(G) \ge n / (\lfloor \log_2 n \rfloor + 1)$, and arXiv:2610.30299 constructs an $n$-vertex interval graph with $\text{cg}(G) < 64 n / \log_2 n$. What is the optimal leading constant $c = \inf \{ \limsup_{k \to \infty} \frac{\text{cg}(G_k) \log_2 |V(G_k)|}{|V(G_k)|} \}$ where the infimum is taken over all sequences of interval graphs $(G_k)_{k \ge 1}$ with $|V(G_k)| \to \infty$? In particular, is $c = 1$?

*Why:* Every n-vertex chordal graph satisfies cg(G) >= n / (floor(log_2 n) + 1), giving a lower bound of (1 - o(1)) n / log_2 n. Theorem 1 establishes the upper bound cg(G) < 64 n / log_2 n for interval graphs (a subclass of chordal graphs). The true asymptotic leading constant c_min = liminf_{n -> infty} min_{G interval, |V(G)|=n} cg(G) (log_2 n) / n lies in [1, 64], and determining whether c_min = 1 remains completely open.

*In Lean:* Stated in terms of Mathlib's `SimpleGraph` and Real logarithms. The cograph predicate on induced subgraphs is defined by the absence of induced `pathGraph 4`. The infimum of the asymptotic ratio cg(G) * Real.log 2 * log (n) / n over families of interval graphs can be expressed using filter `atTop`.

*Note:* referee: vetoed (tractability 1) -- Determining the exact asymptotic constant between 1 and 64 is an open mathematical problem with no clear route, and Mathlib currently lacks the structural theory of interval graphs and induced cographs needed even to state and verify existing bounds. A more tractable starting point would be formalizing the baseline theorem or establishing concrete finite bounds for small families.

### OP-514 · Chromatic number of bowtie-free ISK_4-free graphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.32404, Sec. 1, after Theorem 1.2; the paper does not ask it — *The chromatic number of $\{\mathrm{ISK}_4, \textup{diamond}\}$-free graphs*

Let a bowtie be the graph consisting of two triangles sharing exactly one vertex. Let $G$ be a finite simple graph that contains no induced subdivision of $K_4$ and no induced bowtie. Is the chromatic number of $G$ at most 4; that is, does $\chi(G) \le 4$ hold for all $\{\mathrm{ISK}_4, \text{bowtie}\}$-free graphs?

*Why:* Chen et al. (2021) proved that every {ISK_4, diamond, bowtie}-free graph is 4-colorable. The present paper removes the bowtie-free hypothesis to show that every {ISK_4, diamond}-free graph is 4-colorable. Symmetrically, removing the diamond-free hypothesis instead of the bowtie-free hypothesis leaves the question whether all {ISK_4, bowtie}-free graphs are 4-colorable, which is open and an important intermediate step toward the general conjecture.

*In Lean:* Stated in Mathlib using `SimpleGraph`, `SimpleGraph.induce`, and `SimpleGraph.chromaticNumber`. A bowtie is defined as a graph on 5 vertices with two triangles sharing exactly one vertex. Counterexamples on small graphs can be checked computationally by exhaustive search.

*Note:* referee: vetoed (tractability 1) -- While this is a natural companion question that targets an open step toward the Lévêque–Maffray–Trotignon conjecture, it is an unsolved mathematical problem rather than an established theorem. Formalization is completely out of reach at present because Mathlib lacks the extensive structural decomposition machinery (2-joins, star cutsets, and coloring reductions) required even for the known subcases.

### OP-168 · Failure of additivity of inversion numbers for all pairs of size at least 3

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.13798, Theorem 1.4; the paper does not ask it — *On the failure of additivity of inversion numbers for dijoins*

For every pair of integers $\ell, r \ge 3$, do there exist finite tournaments $D_1$ and $D_2$ such that $\operatorname{inv}(D_1) = \ell$, $\operatorname{inv}(D_2) = r$, and $\operatorname{inv}(D_1 \to D_2) < \operatorname{inv}(D_1) + \operatorname{inv}(D_2)$?

*Why:* Conjecture 1.3 originally posited that sub-additivity occurs for all pairs (l, r) with l ≥ 3 or r ≥ 3. Prior work showed this is false when one parameter is 1 and the other is even. Theorem 1.4 proves that sub-additivity does hold whenever l, r ≥ k for some constant k (the proof gives k = 33). Whether the phenomenon holds for all pairs with l, r ≥ 3 remains completely open.

*In Lean:* Stated in Lean as: `∀ l r : ℕ, 3 ≤ l → 3 ≤ r → ∃ (D₁ D₂ : Tournament), inv D₁ = l ∧ inv D₂ = r ∧ inv (dijoin D₁ D₂) < l + r`. Here `Tournament`, `inv`, and `dijoin` are as defined above. For small fixed pairs such as `l = 3, r = 3`, the existence of such a counterexample on small orders is decidable by finite exhaustive search.

*Note:* referee: scored 2.77 -- The universal quantification over all pairs ℓ, r ≥ 3 is too broad: the asymptotic techniques of Theorem 1.4 require large parameters (k = 33), and small pairs like (3, 3) or (3, 4) may behave degenerately or require case-by-case construction. The meaningful question concerns either determining the sharp threshold k or analyzing the small fixed pairs independently.

### OP-230 · Upper bound on the rich-neighbor chromatic index of connected loopless multigraphs

- **topic** graphs · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.16446, Sec. 5, after Conjecture 13; the paper does not ask it — *The rich-neighbor chromatic index is linear in the maximum degree*

Let $G$ be a connected loopless multigraph with maximum degree $\Delta = \Delta(G) \ge 2$. Is the rich-neighbor chromatic index bounded by $\chi_{\mathrm{rn}}'(G) \le 2\Delta$? Furthermore, if $G$ is not isomorphic to $C_4$, $C_7$, $K_4$, $K_{2,2,2}$, or $K_6$, does $G$ satisfy $\chi_{\mathrm{rn}}'(G) \le 2\Delta - 1$?

*Why:* The paper establishes a linear upper bound chi'_rn(G) ≤ 6Delta - 8 for all loopless multigraphs with Delta ≥ 3, but restricts Conjecture 13 to simple graphs. However, the original subcubic conjecture of 2024 was posed for subcubic multigraphs. Since parallel edges only decrease the number of edges adjacent to an edge, multiple edges do not increase the local color requirements for rich edges. It is open and natural whether the bound chi'_rn(G) ≤ 2Delta (or 2Delta - 1 for non-exceptional multigraphs) holds for all connected loopless multigraphs.

*In Lean:* Formalize loopless multigraphs as graphs with edge multiplicities m : Sym2 V → ℕ or via an incidence structure. Define rich edges and rich-neighbor colorings for multigraphs. The problem asks whether chi'_rn(G) ≤ 2 * maxDegree G holds for every connected loopless multigraph with maxDegree G ≥ 2, and whether the bound 2 * maxDegree G - 1 holds whenever G is not one of the five exceptional simple graphs. Small cases are decidable by finite computation.

*Note:* referee: scored 2.00 -- Extending Conjecture 13 to multigraphs while retaining only the five simple graph exceptions is premature and likely refuted by small instances: multigraphs on n ≤ 6 vertices with Δ ∈ {3, 4} (such as multigraphs on 3 or 4 vertices with parallel edges) should be checked first for additional exceptions. Furthermore, establishing the upper bound 2Δ for all multigraphs is far beyond current reach given that even the simple graph conjecture is wide open.

### OP-381 · Nowhere-zero 3-flows for all 4-edge-connected graphs

- **topic** graphs · **origin** proposed · **tractability** 1/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.07034, Sec. 5.2, Proposition 5.2; the paper does not ask it — *Graphic additive bases and graph flows*

Does every 4-edge-connected finite multigraph admit a nowhere-zero 3-flow, that is, can the hypothesis forbidding bonds of size 6, 7, and 8 in Proposition 5.2 be completely removed?

*Why:* Proposition 5.2 proves that every 4-edge-connected graph with no bond of size 6, 7, or 8 has a nowhere-zero 3-flow. The famous open conjecture asserts that every 4-edge-connected graph has a nowhere-zero 3-flow, which corresponds to completely removing the forbidden bond size conditions {6, 7, 8}.

*In Lean:* Define 4-edge-connected multigraphs G = (V, E). A nowhere-zero 3-flow is an orientation together with an assignment f : E -> {1, 2} satisfying Kirchhoff's current law at every vertex. Stating the conjecture in Lean requires multigraphs, edge cuts, and flow conservation. Finite instances are decidable by search.

*Note:* referee: vetoed (novelty 1, tractability 1) -- This is Tutte's celebrated 3-flow conjecture (1972), one of the most famous open problems in graph theory. As a well-known open conjecture rather than a new question, it has no novelty as a research pitch and is far beyond reach for formalization.

### OP-456 · Occurrence of target weights in sums of nine or more degree-7 coordinate monomials

- **topic** information · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.29807, Section 4.3, after Proposition 4.14; the paper does not ask it — *Some Results on the Weight Spectrum of Binary Reed-Muller Codes $RM(m-7,m)$*

For any subset I of {1, ..., 14} of cardinality 7, let m_I = prod_{i in I} x_i denote the corresponding squarefree coordinate monomial of degree 7 in 14 variables over F_2. Does there exist an integer s >= 9 and a collection of s distinct 7-element subsets I_1, ..., I_s of {1, ..., 14} such that the Boolean function f = sum_{r=1}^s m_{I_r} has Hamming weight in {322, 326, 330, 334}? In particular, can any of these target weights be attained with s = 9?

*Why:* Proposition 4.14 proves that no sum of at most eight squarefree coordinate monomials of degree 7 in 14 variables over F_2 can have Hamming weight in T = {322, 326, 330, 334}. The paper establishes this via profile exclusion and case analysis up to s = 8, but leaves open whether any sum of s >= 9 such monomials (in particular s = 9) can attain any of these four weights.

*In Lean:* Defined using `Finset (Finset (Fin 14))` where each element has cardinality 7. The Hamming weight of f = sum_{r=1}^s m_{I_r} can be expressed via the inclusion-exclusion formula wt(f) = sum_{empty != J subset [s]} (-2)^(|J|-1) 2^(14 - |union_{j in J} I_j|), which is computable for any fixed configuration without enumerating over all 2^14 points. For a fixed small s such as s = 9, the existence of such a family can be attacked by constraint satisfaction or SAT solving modulo the action of the symmetric group S_14.

*Note:* referee: vetoed (tractability 1) -- This asks for the residual cases (s >= 9) where the paper's profile exclusion and case analysis halted at s = 8. Without any Reed-Muller or Boolean-function spectral theory in Mathlib, and facing a search space of binom(3432, 9) ~ 10^26, this is currently intractable for formalization.

### OP-492 · Exact length threshold for q-ary codes with distances 2 and 4 for alphabet sizes 5 to 25

- **topic** information · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.30613, Theorem 1.2; the paper does not ask it — *Asymptotically Sharp Length Thresholds for \texorpdfstring{$q$}{q}-ary Codes with Distances \texorpdfstring{$2$}{2} and \texorpdfstring{$4$}{4}*

Let $q \in \{5, 6, \ldots, 25\}$, and let $\Sigma$ be an alphabet of cardinality $q$. For integers $n \ge 1$, let $A_q(n, \{2,4\})$ be the maximum cardinality of a code $\mathcal{C} \subseteq \Sigma^n$ with all mutual Hamming distances in $\{2, 4\}$. Let $N_*(q)$ be the smallest integer such that $A_q(n, \{2,4\}) = 1 + \binom{n}{2}$ for all integers $n \ge N_*(q)$. It is known that $2q - 1 \le N_*(q) \le \lceil (17 + \sqrt{8q^2 + 96q - 95})/2 \rceil$. What is the exact value of $N_*(q)$ for each $q \in \{5, \dots, 25\}$, and in particular for $q = 5$ (where $9 \le N_*(5) \le 21$)?

*Why:* The paper establishes that for $q \ge 5$, the threshold satisfies $N_*(q) \ge 2q-1$, and proves the upper bound $N_*(q) \le N(q) = \lceil \max\{2q+1, (17 + \sqrt{8q^2 + 96q - 95})/2\} \rceil$. While $N(q) = 2q+1$ for $q \ge 26$, for smaller alphabet sizes $5 \le q \le 25$ the upper bound $N(q)$ is strictly larger than $2q+1$ (for instance, $N(5) = 21$ while $2q-1 = 9$). The paper leaves untouched the exact value of $N_*(q)$ in this small-alphabet regime $5 \le q \le 25$. Because the search spaces for moderate lengths are finite, small cases such as $q=5$ could be approached computationally or by tighter case analysis of intersecting families.

*In Lean:* In Lean 4, using Mathlib's `hammingDist` on `Fin n → Fin q`, define the property that all distinct pairs in `C : Finset (Fin n → Fin q)` have Hamming distance 2 or 4. Define `A_q (q n : ℕ)` as the maximum cardinality of such a code, and `N_star (q : ℕ)` as the least $N$ such that $A_q(n, \{2,4\}) = 1 + \binom{n}{2}$ for all $n \ge N$. For a specific value like $q=5$ and small $n \in [9, 21]$, deciding whether $A_5(n, \{2,4\}) = 1 + \binom{n}{2}$ can be framed as maximum clique search or integer linear programming on the distance graph of size $5^n$.

*Note:* referee: scored 2.40 -- Determining exact transition thresholds for the 21 small alphabet sizes is a parameter-chasing gap left by an analytical artifact; furthermore, Mathlib lacks extremal distance-set coding theory, making either the analytic tightening or the large-scale clique verification out of reach.

### OP-468 · Maximum length bound for cyclic MDS codes of prime length

- **topic** information · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.29810, Lemma 4.4; the paper does not ask it — *On the maximum length of cyclic MDS codes*

Let $\ell \ge 11$ be an odd prime number and let $\mathbb{F}_q$ be a finite field of order $q$ with $\gcd(\ell, q) = 1$. Let $\mathcal{C} \subseteq \mathbb{F}_q^\ell$ be a nontrivial cyclic code of dimension $k$ (with $2 \le k \le \ell - 2$) that is maximum distance separable (MDS), having minimum Hamming distance $\ell - k + 1$. Is it necessarily true that $\ell \le q + 1$?

*Why:* Lemma 4.4 proves that any nontrivial simple-root [n, k]_q cyclic MDS code of length n = ε ℓ^e (with ε in {1, 2} and ℓ = 2r+1 for odd prime r) violating n <= q + 1 must satisfy q = p^2, ord_n(q) = r, ord_ℓ(p) = 2r, and ℓ^e | (p^r+1)/(p+1). The authors resolve the even-length cases n = 2ℓ (Lemma 4.8) and n = 2ℓ^2 (Lemma 4.9) using circulant matrix properties, but the odd prime length case n = ℓ is left completely open because Lemma 4.6 requires an even length 2h.

*In Lean:* Stated for an odd prime `ℓ ≥ 11` using Mathlib's `Nat.Prime`, finite field `F_q = FiniteField q`, and cyclic MDS subspace of `Fin ℓ → F_q`. For small primes like `ℓ = 11` or `13` and prime powers `q < ℓ - 1` with `gcd(ℓ, q) = 1`, the nonexistence of a nontrivial cyclic MDS code can be verified by exhaustive enumeration of divisor polynomials of `X^ℓ - 1` over `F_q` via `decide`.

*Note:* referee: vetoed (tractability 1) -- The question is phrased for all odd primes l >= 11, omitting the paper's key hypothesis that (l - 1) / 2 is prime (from Lemma 4.4). On safe primes l = 2r + 1, this touches the open cyclic MDS conjecture where Griesmer bounds fail to rule out potential counterexamples like l = 47 over GF(25), making full formal resolution far out of reach of Mathlib's present coding theory library.

### OP-433 · MDS length bound for general cyclic codes of composite length

- **topic** information · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.28047, Sec. 7.4, Example 7.7; the paper does not ask it — *Length Bounds for Irreducible Cyclic MDS Codes*

Let F_q be a finite field of order q, and let n be a composite integer. Let C be a linear [n, k]_q cyclic code over F_q with 2 <= k <= n - 2 (not necessarily irreducible). If C is maximum distance separable (MDS), that is, the minimum Hamming distance of C is n - k + 1, does n <= q + 1 hold?

*Why:* Theorem 7.5 establishes the MDS length bound for all composite lengths under the assumption that the check polynomial is irreducible. In Example 7.7 the author highlights that the proof does not extend to reducible cyclic codes. Investigating whether the composite-length bound holds without the irreducibility assumption is the natural next step.

*In Lean:* A cyclic code of length n over F_q is an ideal in F_q[X]/(X^n - 1). The MDS property asserts that the minimum Hamming distance equals n - k + 1. Mathlib defines polynomials, ideals, and quotient rings; finite instances are decidable by enumeration.

*Note:* referee: vetoed (tractability 1) -- Removing the irreducibility hypothesis recovers the classical cyclic MDS conjecture for composite lengths, where the paper's trace-evaluation methods break down as noted in Example 7.7. This is a formidable open problem in algebraic coding theory and is currently intractable for formalization given Mathlib's lack of cyclic code infrastructure.

### OP-421 · Linear MDS conjecture for non-prime fields of odd characteristic

- **topic** information · **origin** proposed · **tractability** 1/5 · **interest** 5/5
- **source** proposed here, building on arXiv:2610.28208, Section 1, after Theorem 1.1; the paper does not ask it — *On the MDS conjecture in even characteristic*

Let p > 2 be an odd prime number, h ≥ 2 an integer, and let q = p^h. Let C be a linear [n, k] code over the finite field F_q of dimension k, with 2 ≤ k ≤ n - 2 (that is, C is a k-dimensional linear subspace of F_q^n). Suppose that C is maximum distance separable (MDS), meaning that every non-zero codeword in C has Hamming weight at least n - k + 1, or equivalently every k columns of a generator matrix of C are linearly independent. Is it true that n ≤ q + 1?

*Why:* The linear MDS conjecture asserts that every nontrivial linear [n, k] MDS code over a finite field F_q satisfies n ≤ q + 1, with the only exceptions being k ∈ {3, q - 1} in even characteristic where n ≤ q + 2. Ball (2012) resolved the conjecture for all prime fields (q = p). Theorem 1.1 of this paper resolves the conjecture for all even prime powers (q = 2^e). This leaves the linear MDS conjecture open precisely for proper extension fields of odd characteristic: q = p^h with p > 2 prime and h ≥ 2.

*In Lean:* In Lean 4, a linear code is formalized as a submodule/subspace of `Fin n → F` for a finite field `F` (such as `GaloisField p h`). Hamming weight is `hammingNorm` from `Mathlib.InformationTheory.Hamming`. The MDS condition is that every non-zero codeword `v ∈ C` satisfies `hammingNorm v ≥ n - k + 1`. The conjecture is a universal statement over primes `p > 2`, integers `h ≥ 2`, code lengths `n`, dimensions `k`, and subspaces `C`. For fixed small parameters (e.g. q = 9), the nonexistence of [11, k] MDS codes is a finite search over generator matrices up to monomial equivalence and can be checked by computation.

*Note:* referee: vetoed (novelty 1, tractability 1) -- This is the remaining open case of Segre's linear MDS conjecture (1955). While of the highest mathematical significance, posing it has zero novelty and it is an internationally famous open problem that is completely intractable as a target for automated or casual formal proof.

### OP-196 · Smoothness conjecture on the integer decomposition property in dimension four

- **topic** integer_programming · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.17270, Theorem 1; the paper does not ask it — *Integer decomposition property of three-dimensional smooth polytopes: a shorter proof*

Let P ⊂ ℝ^4 be a four-dimensional smooth lattice polytope, meaning that P is the convex hull of a finite subset of ℤ^4 and for every vertex v of P, the direction cone cone(P ∩ ℤ^4 - v) is generated by a ℤ-basis of ℤ^4. Does P have the integer decomposition property, that is, for every integer k ≥ 2 and every rational point x ∈ P ∩ (1/k)ℤ^4, do there exist lattice points x_1, ..., x_k ∈ P ∩ ℤ^4 such that x_1 + ... + x_k = kx?

*Why:* The paper resolves the 3-dimensional case of the smoothness conjecture. Dimension 4 is the first open case. The 3D proof relies on two facts that do not directly generalize: the classification of normal fan flips in dimension 3 (only (1,2) and (1,3) flips), and the dimension 3 flatness constant bound of 3.972 (since in dimension 4 the flatness constant is strictly greater than 4). Thus dimension 4 requires new techniques.

*In Lean:* For d = 4, by the 1991 reduction theorem of Ewald and Wessels, it suffices to test k ∈ {2, 3}. A candidate counterexample polytope could be tested algorithmically by computing the Hilbert basis of the cone over P × {1} or by checking whether (kP) ∩ ℤ^4 = k(P ∩ ℤ^4) for k ∈ {2, 3}. Stated in Lean using `convexHull ℝ (s : Set (Fin 4 → ℝ))` with s ⊂ ℤ^4, smoothness via unimodular vertex cones, and IDP restricted to k ∈ {2, 3}.

*Note:* referee: vetoed (novelty 1, tractability 1) -- This asks for the dimension 4 case of Oda's 1988 conjecture, which remains a major open problem in toric and discrete geometry. Because it is mathematically unsolved and Mathlib lacks even the foundational theory of smooth lattice polytopes and fan flips, it is completely intractable for formalization.

### OP-234 · Maximum virtual extension complexity of 3-dimensional polytopes

- **topic** integer_programming · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15909, Theorem 1.3; the paper does not ask it — *Two Linear Programs are Better than One*

For each integer n ≥ 4, let Polytopes3(n) denote the family of all 3-dimensional convex polytopes in ℝ^3 with n vertices. What is the asymptotic order of magnitude of the maximum virtual extension complexity max_{P ∈ Polytopes3(n)} vxc(P) as n → ∞? In particular, does it grow as Θ(n^{1/2}), Θ(n^{2/3}), or Θ(n^c) for some exponent c ∈ [1/3, 1]?

*Why:* Theorem 1.3 establishes that the maximum virtual extension complexity of an n-vertex polygon (dimension 2) is Θ(√n). In the 2022 work on extension complexity of low-dimensional polytopes (arXiv:2106.01180), extension complexity was investigated in dimensions 2 and 3, showing worst-case bounds for 3-polytopes between Ω(n^{1/3}) and O(n^{2/3}). The paper's geometric refinement technique applies in dimension 2, leaving the 3-dimensional case open.

*In Lean:* In Lean 4, let Polytopes3(n) be the set of 3-dimensional convex polytopes in ℝ^3 having n vertices. Define f(n) = sup { vxc(P) : P ∈ Polytopes3(n) }. The question asks to determine the asymptotic growth of f(n), specifically whether f(n) = Θ(n^c) for a specific exponent c ∈ [1/3, 1]. Finite configurations could in principle be approximated computationally using slack matrix factorizations.

*Note:* referee: vetoed (tractability 1) -- This is an open-ended research question rather than a concrete conjecture, and Mathlib currently lacks the polyhedral and extended-formulation infrastructure needed even to define and work with virtual extension complexity. To be viable for formalization, it must first be stated as a specific conjectured upper or lower bound.

### OP-325 · Polylogarithmic sample complexity for list-replicable learning

- **topic** learning · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.20657, Sec. 1, after Theorem 1.1; the paper does not ask it — *A polylogarithmic bound for list replicability*

Does there exist an absolute constant $c > 0$ such that for every finite domain $X$ of size $N \ge 2$, every concept class $\mathcal{C} \subseteq \{-1, 1\}^X$ of size $M \ge 2$, and all $\varepsilon, \delta \in (0, 1/2)$, there is a randomized learning algorithm $A$ that draws $m \le (\log M \log N / (\varepsilon \delta))^c$ independent samples from an arbitrary realizable distribution $\mu$ on $X \times \{-1, 1\}$, and with probability at least $1 - \delta$ outputs a hypothesis $h : X \to \{-1, 1\}$ belonging to a deterministic list $S_\mu \subseteq \{-1, 1\}^X$ (depending only on $\mu$) of cardinality $|S_\mu| \le (\log M \log N)^c$, such that $\loss_\mu(h') \le \varepsilon$ for all $h' \in S_\mu$?

*Why:* Theorem 1.1 proves that the list replicability number LR(C) is bounded by O(log² M log N) using topological covering arguments, but as noted immediately after the theorem ('it provides no quantitative bounds on sample complexity, nor any guarantees of computational efficiency'), this topological bound only controls the list size and provides no sample complexity guarantee. Standard PAC learning achieves sample complexity O(log M / epsilon), but replicability constraints can require substantially larger sample sizes. It remains open whether there exists a list-replicable learner achieving polylogarithmic list size with sample complexity polynomial in log M, log N, and 1/epsilon.

*In Lean:* Can be formalized in Lean using standard probabilistic learning notions. An algorithm is a function from (X × Bool)^m to (X → Bool) or distributions thereon. The list replicability property asserts the existence of a set S_mu of hypotheses with bounded cardinality such that the output falls in S_mu with probability at least 1 - delta under product measure mu^m. Finite cases could potentially be analyzed for small sample sizes via linear programming.

*Note:* referee: vetoed (tractability 1) -- While this represents a significant open problem highlighting the gap between non-constructive topological list bounds and effective learning, it is wide open mathematically and far out of reach for Lean formalization given Mathlib's complete absence of learning-theoretic foundations.

### OP-202 · Maximal Tail Probability for Independent Non-Identical Nonnegative Random Variables

- **topic** measure_probability · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.16203, Section 1.1, after Hoeffding-Shrikhande and Samuels discussion; the paper does not ask it — *A Proof of the Erd\H{o}s Matching Conjecture for Large Matchings via Sharp Tail Probability for Sums of i.i.d. Nonnegative Random Variables*

Let k >= 3 be an integer, and let x_1, ..., x_k in (0, 1) be real numbers with sum less than 1. Let P(x_1, ..., x_k) denote the class of tuples of independent nonnegative random variables (X_1, ..., X_k) on a probability space with E[X_i] <= x_i for each i in {1, ..., k}. What is the supremum of P(X_1 + ... + X_k >= 1) over P(x_1, ..., x_k), and is it always attained by two-point distributions supported on {0, a_i}?

*Why:* The paper completely resolves the tail bound for sums of independent and identically distributed nonnegative random variables. For independent non-identically distributed nonnegative random variables, Samuels' conjecture studied bounds with different means, but the exact supremum and the characterization of extremal distributions remain open in general for k >= 3.

*In Lean:* In Lean 4, this can be stated using Mathlib's ProbabilityTheory library with ProbabilityMeasure (Set.Ici (0 : Real)), product measures for independence, and integral for expectations and the tail probability of the sum exceeding 1.

*Note:* referee: vetoed (novelty 1, tractability 1) -- This is literally Samuels' 1966 conjecture: it is already solved for k = 3 and k = 4, while for general k >= 5 it is a notorious 60-year-old open problem that cannot realistically be tackled in Lean. Moreover, it is phrased as an open-ended 'What is...' question rather than a formalizable assertion.

### OP-371 · Approximation ratio of separate selling and bundling for regular distributions

- **topic** mechanism_design · **origin** proposed · **tractability** 3/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.24973, Thm 1.1; the paper does not ask it — *Improved Approximation and Tight Competition for Simple Auctions*

Let $D = \prod_{j=1}^m F_j$ be a product distribution on $\mathbb{R}_{\ge 0}^m$ where every marginal distribution $F_j$ is regular (meaning its revenue curve $q \mapsto q v_{F_j}(q)$ is concave on $(0, 1)$). Is the worst-case ratio $\sup_{D \text{ regular}} \frac{\mathrm{REV}(D)}{\max\{\mathrm{SREV}(D), \mathrm{BREV}(D)\}}$ strictly strictly less than $2$, or does there exist a sequence of regular product distributions for which the ratio approaches $2$?

*Why:* Theorem 1.1 proves REV(D) ≤ 2 BREV(D) for regular marginals, and Theorem 3.4 shows REV(D) can approach 2 BREV(D). However, in that construction SREV(D) ≈ REV(D), so max{SREV, BREV} gives a 1-approximation. The lower bound of 2.11 relies on highly irregular (equal-revenue tail) distributions. Whether max{SREV, BREV} can achieve a worst-case ratio strictly bounded below 2 under regularity is not answered.

*In Lean:* Formalize regular 1D distributions (concave revenue curves q ↦ q * v_F(q)) and product distributions of regular marginals. Formulate the ratio REV(D) / max{SREV(D), BREV(D)} and test on small discrete regular instances via linear programming (duality formulation of optimal mechanism design).

*Note:* referee: vetoed (tractability 1) -- The question is framed as an unresolved dichotomy rather than a directed conjecture, making it unclear which Lean theorem to target. Furthermore, formalizing and resolving this requires a massive missing theory: Mathlib currently possesses no framework for multidimensional mechanism design, incentive compatibility, or regular distributions.

### OP-237 · Polynomial-Time Computation or Compact Recurrence for Optimal Online Facility Assignment on Cycle

- **topic** online_algorithms · **origin** proposed · **tractability** 3/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15776, Prop. 16 and Sec. 11.1; the paper does not ask it — *Exact and Asymptotic Analysis of Greedy Online Facility Assignment on Cycle Metrics*

For the online facility assignment problem on the cycle $C_n$ with $n$ unit-capacity facilities and $n$ independent uniform arrivals, does there exist a polynomial-time algorithm (running in time $\mathrm{poly}(n)$) to compute the exact rational expected cost $V_n^*$ of the optimal online policy, or a compact structural recurrence for $V_n^*$ having at most polynomially many states in $n$?

*Why:* The paper proves that greedy is optimal for n=3 (V_3^* = G_3 = 17/12) but strictly suboptimal for n=4 (V_4^* = 1135/512 while G_4 = 71/32 = 1136/512). The greedy expected cost G_n has an exact closed-form product formula computable in O(n) scalar steps via the additive coalescent. In contrast, the optimal online policy currently requires backward induction over all 2^n occupied facility subsets (or their dihedral orbits), leaving open whether a polynomial-time algorithm or a compact structural recurrence on gap states exists.

*In Lean:* The optimal Bellman value V_n^* on subsets of Fin n is computable in rational arithmetic by backward induction on the Boolean lattice (Finset (Fin n) → ℚ) using the exact formula h(A, B) for the edge integrals. The open problem asks whether V_n^* can be computed in time polynomial in n, or whether the state space reduces to an integer-partition or gap-composition recurrence of polynomial size in n. Small cases (n ≤ 7) can be computed and verified by `decide` on ℚ.

*Note:* referee: vetoed (tractability 1) -- This is an open algorithmic complexity problem rather than a mathematical theorem ready for Lean: 'compact structural recurrence' is mathematically undefined, and Lean currently lacks the computational complexity foundation to formalize polynomial-time computability of stochastic MDPs. To make this tractable, formulate a concrete structural conjecture about the optimal policy's value function, such as whether states collapse to gap-multisets.

### OP-239 · Optimal Polynomial Exponent for FirstFit Coloring of Bipartite Graphs in the Random Order Model

- **topic** online_algorithms · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.15468, Sec. 1.1, after Corollary 1.2; Sec. 12; the paper does not ask it — *FirstFit coloring process of random bipartite graphs and an online coloring lower bound in the random order model*

For an integer n ≥ 1, let M(n) denote the maximum over all finite bipartite graphs G on n vertices of the expected number of colors used by the FirstFit greedy coloring algorithm when the vertices of G arrive in a uniformly random order (drawn uniformly from the symmetric group S_n). What is the exact value of the optimal polynomial exponent α* = limsup_{n → ∞} (log M(n) / log n)? In particular, is α* = 1 (meaning there exists c > 0 such that M(n) ≥ c n for all large n), or is M(n) = o(n)?

*Why:* The paper shows that the maximum expected number of colors FirstFit uses on an n-vertex bipartite graph in the random order model satisfies M(n) ≥ Ω(n^(1/2000)), refuting the conjecture that M(n) is polylogarithmic. However, the paper notes that the exponent 1/2000 leaves substantial slack. In the adversarial arrival order, crown graphs achieve n/2 colors, but under random arrival order crown graphs require only O(1) expected colors. It is entirely open what the supremum of achievable exponents is, and in particular whether M(n) = Θ(n) or M(n) = o(n).

*In Lean:* In Lean 4, a bipartite graph on n vertices can be formalized as `G : SimpleGraph (Fin n)` satisfying `G.Colorable 2`. For a permutation `π : Equiv.Perm (Fin n)`, the FirstFit coloring process is defined recursively along the sequence `π 0, π 1, ..., π (n - 1)`, assigning to each vertex the smallest positive integer `c` not assigned to any earlier neighbor in the ordering. The expected number of colors is the uniform average over `Finset.univ` in `Equiv.Perm (Fin n)`. Defining `M n = ⨆ (G : SimpleGraph (Fin n)) (hG : G.Colorable 2), ∑ π, (FF G π : ℝ) / (n.factorial : ℝ)`, the asymptotic polynomial exponent is `Filter.limsup (fun n => Real.log (M n) / Real.log n) Filter.atTop`. For small fixed `n` (e.g. `n ≤ 7`), `M n` is computable by exhaustive evaluation over bipartite graphs and permutations.

*Note:* referee: vetoed (tractability 1) -- Determining whether M(n) is linear or sublinear is the premier open problem left by the paper, but resolving α* requires a major mathematical breakthrough and is completely intractable for formalization right now.

### OP-240 · Exact Polynomial Exponent of FirstFit Colors on Random Bipartite Graphs

- **topic** online_algorithms · **origin** proposed · **tractability** 2/5 · **interest** 3/5
- **source** proposed here, building on arXiv:2610.15468, Sec. 12, Proposition 12.1; the paper does not ask it — *FirstFit coloring process of random bipartite graphs and an online coloring lower bound in the random order model*

Fix x ∈ (0, 1). Consider the random bipartite graph G on n vertices where each vertex independently receives a part label in {A, B} with equal probability 1/2, and each pair of vertices in opposite parts independently forms an edge with probability p = n^(-x). Let π be a uniformly random permutation of the vertices of G, independent of the graph generation. What is the exact exponent c(x) such that the number of colors FirstFit assigns to G under arrival order π satisfies FF(G, π) = n^(c(x) + o(1)) with probability 1 - o(1) as n → ∞?

*Why:* For random bipartite graphs with independent edge probability p = n^(-x) for fixed x ∈ (0, 1) and vertices arriving in uniformly random order, Proposition 12.1 proves that FirstFit uses at least n^c colors with high probability for any c ≤ x/2000. The paper notes that this bound is far from tight due to slack throughout the energy method and young-color stopping arguments. The true asymptotic growth rate and polynomial exponent of FirstFit on this natural random bipartite model remain undetermined.

*In Lean:* Let `n : ℕ` and `p : ℝ`. The random bipartite graph distribution assigns each vertex in `Fin n` an independent fair coin flip in `{0, 1}` and independently adds cross-edges with probability `p`. For a fixed graph and arrival order `π : Equiv.Perm (Fin n)`, the number of colors `FF G π` is a well-defined integer. The question concerns the tight asymptotic power `c(x)` such that for `p = n^(-x)`, `FF G π = n^(c(x) ± o(1))` with probability 1 - o(1). Small instances can be simulated or computed exactly on finite probability spaces.

*Note:* referee: vetoed (tractability 1) -- This is a technical question tied specifically to the random bipartite model used in the lower bound construction, making it narrower than OP-239 while remaining an unsolved problem far out of reach for Lean formalization.

### OP-317 · Polynomial bound on matching index in terms of vertex connectivity

- **topic** quantum · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.22190, Theorem 10 (Section 1.3); the paper does not ask it — *Connectivity Bounds for GHZ Graphs*

Does there exist a polynomial $P(k)$ such that for every simple connected graph $G$ with $|V(G)| \ge 4$ and vertex connectivity $\kappa(G) = k$, the matching index satisfies $\mu(G) \le P(k)$?

*Why:* The paper establishes the first upper bound on the matching index in terms of vertex connectivity alone, proving $\mu(G) \le 2^{\kappa(G)-1} + \binom{\kappa(G)}{2}$ for simple connected graphs. However, the exponential factor $2^{\kappa(G)-1}$ arises from considering all subsets of the separator, and the authors explicitly state that it is unknown whether a polynomial bound in $\kappa(G)$ holds.

*In Lean:* Stated over `SimpleGraph V` with `Fintype V` and `Fintype.card V ≥ 4`. Vertex connectivity `κ(G)` is defined as the minimum cardinality of a separating set of vertices. The question asks whether there exists a polynomial $P : ℕ → ℕ$ such that `μ(G) ≤ P(κ(G))` for all simple connected graphs $G$ on at least 4 vertices.

*Note:* referee: vetoed (tractability 1) -- While closing the exponential-to-polynomial gap is a natural open question following Theorem 10, it is currently intractable for Lean formalization: Mathlib lacks the underlying theory of GHZ graph states and the matching index invariant, and settling the question requires substantial new mathematical theory rather than formalizing an existing argument.

### OP-417 · Exact Oracle Approximation Threshold for Non-Monotone k-Submodular Maximization with k in {2,3,4}

- **topic** submodular · **origin** proposed · **tractability** 2/5 · **interest** 4/5
- **source** proposed here, building on arXiv:2610.26677, Theorem 1.1; the paper does not ask it — *A Tight Oracle Threshold for \(k\)-Submodular Maximization*

Let V be a finite ground set and k ∈ {2, 3, 4}. Let (k+1)^V denote the family of assignments x : V → {0, 1, ..., k}, with meet (x ⊓ y)_e = (if x_e = y_e then x_e else 0) and join (x ⊔ y)_e = (if y_e = 0 then x_e else if x_e = 0 then y_e else 0) (for compatible labels). A function f : (k+1)^V → ℝ_{≥0} is k-submodular if f(x) + f(y) ≥ f(x ⊓ y) + f(x ⊔ y) for all x, y. For each k ∈ {2, 3, 4}, does there exist a randomized algorithm in the value-oracle model that makes polynomially many queries in |V| and guarantees an approximation ratio of (k/(2k-1) - ε) for maximizing an arbitrary nonnegative (not necessarily monotone) k-submodular function for every ε > 0? In particular, for bisubmodular functions (k=2), is the optimal value-oracle approximation ratio equal to 2/3, or is there an oracle upper bound strictly less than 2/3?

*Why:* The paper establishes that for every k >= 2, no polynomial-query randomized algorithm can achieve an approximation ratio exceeding k/(2k-1) for maximizing general nonnegative k-submodular functions. For k >= 5, this matches the recent (k/(2k-1) - eta) algorithmic guarantee of Aggarwal (arXiv:2610.04049). However, for k in {2, 3, 4}, the known approximation algorithms do not reach k/(2k-1) (which evaluates to 2/3 for k=2, 3/5 for k=3, and 4/7 for k=4). The paper notes this gap in the abstract and introduction, leaving the exact oracle threshold open for these three small values of k.

*In Lean:* Can be formalized in Lean by modeling assignments as `Fin n → Option (Fin k)`, defining the meet and join operations on `(Fin k) option`, and formulating the value-oracle query model or Yao's minimax framework. Finite cases (e.g. small ground set n and k=2) with restricted query families or symmetry gaps can be checked computationally using linear programming solvers or `decide`.

*Note:* referee: vetoed (tractability 1) -- While closing this oracle complexity gap is a genuine open problem in submodular optimization, it is completely intractable for formalization: Mathlib entirely lacks the framework for randomized value-oracle query complexity, and resolving the gap mathematically requires major new algorithmic or lower-bound techniques.
