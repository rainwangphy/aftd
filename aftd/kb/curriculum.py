"""The curriculum: **domains**, each holding **topics**.

A domain is a field of theory the system can formalize; TCS is one of them. A
topic is a coherent area inside a domain with its own coverage target -- the
number of *proved* declarations that counts as adequate coverage. The scheduler
steers the proposer toward whichever active topic is furthest behind, which is
what turns "cover the whole field" into a mechanical property rather than a hope.

Adding a domain is pure data: append a `Domain` below and add its name to
`active_domains` in the config. `mathlib_hint` matters more than it looks -- it
tells the agents where the existing formalization lives, which is the difference
between building on Mathlib and re-founding it badly.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Topic:
    name: str
    title: str
    description: str
    target: int = 20
    # The canonical references for this topic: the textbooks and papers whose
    # phrasing the formalization should match. The Proposer is shown these and
    # is asked to cite one for every statement it submits -- that is what keeps
    # the knowledge base legible to someone who knows the field but not this
    # system. `aftd papers add` pulls them into the local corpus.
    sources: tuple[str, ...] = ()


@dataclass(frozen=True)
class Domain:
    name: str
    title: str
    description: str
    mathlib_hint: str
    topics: tuple[Topic, ...]

    @property
    def target(self) -> int:
        return sum(t.target for t in self.topics)


# --------------------------------------------------------------------- TCS
TCS = Domain(
    "tcs",
    "Theoretical Computer Science",
    "The mathematics of computation: what can be computed, at what cost, and "
    "with what guarantees. Machine models, complexity classes, algorithm "
    "analysis, and the lower-bound techniques that go with them.",
    "Mathlib has a real computability library under `Mathlib/Computability/`: "
    "Turing machines (`TuringMachine.lean`, `PostTuringMachine.lean`, "
    "`TMComputable.lean`), partial recursive functions (`Partrec.lean`, "
    "`PartrecCode.lean`, `Halting.lean`), `Language`, `DFA`, `NFA`, "
    "`EpsilonNFA`, `RegularExpression`, `ContextFreeGrammar`, `MyhillNerode` "
    "and `Reduce`/`TuringDegree`. Complexity classes are essentially absent, so "
    "those definitions have to be built here -- carefully.",
    (
        Topic(
            "computability",
            "Computability & Recursion Theory",
            "Turing machines and equivalent models, the halting problem, s-m-n, "
            "the recursion/fixed-point theorem, Rice's theorem, many-one and Turing "
            "reducibility, r.e. sets, the arithmetical hierarchy, Post's problem, "
            "oracle machines, Kolmogorov complexity and incompressibility.",
            30,
            sources=(
                "Sipser, Introduction to the Theory of Computation, ch. 3-5",
                "Soare, Recursively Enumerable Sets and Degrees",
                "Rogers, Theory of Recursive Functions and Effective Computability",
                "Li & Vitanyi, An Introduction to Kolmogorov Complexity and Its Applications",
            ),
        ),
        Topic(
            "automata",
            "Automata & Formal Languages",
            "DFA/NFA/epsilon-NFA equivalence, regular expressions, closure properties, "
            "the pumping lemma, Myhill-Nerode, minimisation, two-way automata, "
            "context-free grammars, Chomsky normal form, pushdown automata, the CFL "
            "pumping lemma, Ogden's lemma, deterministic CFLs, the Chomsky hierarchy.",
            30,
            sources=(
                "Hopcroft, Motwani & Ullman, Introduction to Automata Theory, Languages, and Computation",
                "Sipser, ch. 1-2",
                "Kozen, Automata and Computability",
                "Nerode 1958, Linear automaton transformations",
            ),
        ),
        Topic(
            "complexity_basics",
            "Complexity Classes & Machine Models",
            "Time and space complexity, P, NP, coNP, PSPACE, EXP, L, NL, the class "
            "definitions via TMs and via verifiers, linear speedup, tape reduction, "
            "closure of classes under complement/union, padding arguments.",
            30,
            sources=(
                "Arora & Barak, Computational Complexity: A Modern Approach, ch. 1-4",
                "Sipser, ch. 7-8",
                "Papadimitriou, Computational Complexity",
                "Hartmanis & Stearns 1965, On the computational complexity of algorithms",
            ),
        ),
        Topic(
            "hierarchy",
            "Diagonalisation & Hierarchy Theorems",
            "The time and space hierarchy theorems, the gap theorem, the speedup "
            "theorem, Ladner's theorem on NP-intermediate problems, relativisation "
            "and the Baker-Gill-Solovay theorem.",
            15,
            sources=(
                "Hartmanis & Stearns 1965",
                "Arora & Barak, ch. 3",
                "Ladner 1975, On the structure of polynomial time reducibility",
                "Baker, Gill & Solovay 1975, Relativizations of the P =? NP question",
                "Blum 1967, A machine-independent theory of the complexity of recursive functions",
            ),
        ),
        Topic(
            "np_completeness",
            "NP-Completeness & Reductions",
            "Karp reductions, Cook-Levin, SAT/3SAT/CLIQUE/VERTEX-COVER/SUBSET-SUM/"
            "HAMPATH and their reductions, completeness under composition of "
            "reductions, self-reducibility, NP-hardness of optimisation problems.",
            30,
            sources=(
                "Cook 1971, The complexity of theorem-proving procedures",
                "Levin 1973, Universal sequential search problems",
                "Karp 1972, Reducibility among combinatorial problems",
                "Garey & Johnson, Computers and Intractability",
                "Arora & Barak, ch. 2",
            ),
        ),
        Topic(
            "space_complexity",
            "Space Complexity",
            "Savitch's theorem, PSPACE-completeness of TQBF, NL and NL-completeness "
            "of PATH, Immerman-Szelepcsenyi, L vs NL, configuration graphs, "
            "logspace reductions and their composability.",
            20,
            sources=(
                "Savitch 1970, Relationships between nondeterministic and deterministic tape complexities",
                "Immerman 1988 / Szelepcsenyi 1987, Nondeterministic space is closed under complementation",
                "Arora & Barak, ch. 4",
                "Sipser, ch. 8",
            ),
        ),
        Topic(
            "circuits",
            "Circuit Complexity & Lower Bounds",
            "Boolean circuits and formulas, P/poly, Karp-Lipton, the counting "
            "argument for hard functions, AC0 and the parity lower bound, monotone "
            "circuits, decision trees, certificate/sensitivity/degree measures.",
            20,
            sources=(
                "Arora & Barak, ch. 6 and 14",
                "Jukna, Boolean Function Complexity",
                "Hastad 1986, Almost optimal lower bounds for small depth circuits",
                "Razborov 1985, Lower bounds on the monotone complexity of some Boolean functions",
                "Karp & Lipton 1980, Some connections between nonuniform and uniform complexity classes",
            ),
        ),
        Topic(
            "randomness",
            "Randomised Computation",
            "BPP, RP, ZPP, one-sided vs two-sided error, amplification via Chernoff "
            "bounds, BPP in P/poly (Adleman), Sipser-Gacs, polynomial identity "
            "testing and Schwartz-Zippel, the probabilistic method, derandomisation "
            "via pairwise independence and expanders.",
            25,
            sources=(
                "Arora & Barak, ch. 7",
                "Motwani & Raghavan, Randomized Algorithms",
                "Adleman 1978, Two theorems on random polynomial time",
                "Schwartz 1980 / Zippel 1979, probabilistic polynomial identity testing",
                "Alon & Spencer, The Probabilistic Method",
            ),
        ),
        Topic(
            "interactive",
            "Interactive Proofs & PCP",
            "IP, Arthur-Merlin, public vs private coins, sumcheck, IP = PSPACE, "
            "the PCP theorem statement, hardness of approximation via gap-preserving "
            "reductions, MIP, zero knowledge.",
            15,
            sources=(
                "Goldwasser, Micali & Rackoff 1985, The knowledge complexity of interactive proof systems",
                "Lund, Fortnow, Karloff & Nisan 1992, Algebraic methods for interactive proof systems",
                "Shamir 1992, IP = PSPACE",
                "Arora, Lund, Motwani, Sudan & Szegedy 1998, Proof verification and the hardness of approximation problems",
                "Arora & Barak, ch. 8 and 11",
            ),
        ),
        Topic(
            "approximation",
            "Approximation & Inapproximability",
            "Approximation ratios, greedy set cover, LP relaxation and rounding, "
            "primal-dual, PTAS/FPTAS, APX-hardness, the unique games conjecture, "
            "the Goemans-Williamson bound.",
            20,
            sources=(
                "Vazirani, Approximation Algorithms",
                "Williamson & Shmoys, The Design of Approximation Algorithms",
                "Goemans & Williamson 1995, Improved approximation algorithms for maximum cut and satisfiability",
                "Hastad 2001, Some optimal inapproximability results",
            ),
        ),
        Topic(
            "algorithms",
            "Algorithm Design & Analysis",
            "Correctness and running time of sorting/selection/divide-and-conquer, "
            "the master theorem, comparison-sorting lower bounds, greedy correctness "
            "via exchange arguments and matroids, dynamic programming optimality, "
            "amortised analysis, union-find, hashing.",
            30,
            sources=(
                "Cormen, Leiserson, Rivest & Stein, Introduction to Algorithms",
                "Kleinberg & Tardos, Algorithm Design",
                "Knuth, The Art of Computer Programming, vol. 1 and 3",
            ),
        ),
        Topic(
            "data_structures",
            "Data Structures",
            "Balanced search trees, heaps, the potential method, universal and "
            "perfect hashing, Bloom filters, van Emde Boas, succinct structures, "
            "cell-probe lower bounds.",
            15,
            sources=(
                "Cormen et al., ch. 6 and 17-21",
                "Tarjan, Data Structures and Network Algorithms",
                "Fredman & Tarjan 1987, Fibonacci heaps and their uses",
                "Fredman & Saks 1989, The cell probe complexity of dynamic data structures",
            ),
        ),
        Topic(
            "graphs",
            "Graph Theory & Graph Algorithms",
            "Connectivity, trees and spanning trees, matchings and Hall's theorem, "
            "Konig's theorem, max-flow min-cut, shortest paths and their correctness, "
            "planarity and Euler's formula, colouring, expander basics, "
            "matroid intersection.",
            30,
            sources=(
                "Diestel, Graph Theory",
                "Bondy & Murty, Graph Theory",
                "Bollobas, Modern Graph Theory",
                "Menger 1927 / Hall 1935 / Konig 1931, the classical min-max theorems",
            ),
        ),
        Topic(
            "combinatorics",
            "Combinatorics for TCS",
            "Counting arguments, pigeonhole, inclusion-exclusion, Ramsey, "
            "the Lovasz local lemma, entropy and the entropy method, "
            "extremal set theory, the probabilistic method in combinatorics.",
            25,
            sources=(
                "Alon & Spencer, The Probabilistic Method",
                "van Lint & Wilson, A Course in Combinatorics",
                "Stanley, Enumerative Combinatorics",
                "Bollobas, Combinatorics",
            ),
        ),
        Topic(
            "information",
            "Information Theory & Coding",
            "Shannon entropy, mutual information, the chain rule, Kraft's inequality, "
            "source coding, channel capacity, Hamming and Singleton bounds, "
            "linear codes, Reed-Solomon, list decoding.",
            20,
            sources=(
                "Cover & Thomas, Elements of Information Theory",
                "Shannon 1948, A mathematical theory of communication",
                "Csiszar & Korner, Information Theory: Coding Theorems for Discrete Memoryless Systems",
            ),
        ),
        Topic(
            "cryptography",
            "Foundations of Cryptography",
            "One-way functions, hardcore predicates and Goldreich-Levin, "
            "pseudorandom generators and the hybrid argument, PRFs, "
            "semantic security, commitment schemes, secret sharing, "
            "reductions between primitives.",
            20,
            sources=(
                "Goldreich, Foundations of Cryptography, vol. 1-2",
                "Katz & Lindell, Introduction to Modern Cryptography",
                "Goldwasser & Micali 1984, Probabilistic encryption",
                "Diffie & Hellman 1976, New directions in cryptography",
            ),
        ),
        Topic(
            "learning",
            "Computational Learning Theory",
            "PAC learning, sample complexity, VC dimension and the "
            "Sauer-Shelah lemma, uniform convergence, Occam's razor, "
            "boosting, online learning and regret, mistake bounds.",
            20,
            sources=(
                "Shalev-Shwartz & Ben-David, Understanding Machine Learning",
                "Kearns & Vazirani, An Introduction to Computational Learning Theory",
                "Valiant 1984, A theory of the learnable",
                "Blumer, Ehrenfeucht, Haussler & Warmuth 1989, Learnability and the Vapnik-Chervonenkis dimension",
            ),
        ),
        Topic(
            "proof_complexity",
            "Proof Complexity",
            "Proof systems in the Cook-Reckhow sense, resolution and its "
            "completeness, resolution lower bounds via width, Frege and "
            "extended Frege, the relation to NP vs coNP, "
            "descriptive complexity and Fagin's theorem.",
            20,
            sources=(
                "Krajicek, Proof Complexity",
                "Cook & Reckhow 1979, The relative efficiency of propositional proof systems",
                "Haken 1985, The intractability of resolution",
                "Beame & Pitassi 1998, Propositional proof complexity: past, present and future",
            ),
        ),
        Topic(
            "distributed",
            "Distributed & Parallel Computation",
            "The LOCAL and CONGEST models, colouring and MIS, lower bounds via "
            "indistinguishability, consensus, the FLP impossibility result, "
            "Byzantine agreement, PRAM models, NC and parallel speedup.",
            15,
            sources=(
                "Lynch, Distributed Algorithms",
                "Attiya & Welch, Distributed Computing",
                "Fischer, Lynch & Paterson 1985, Impossibility of distributed consensus with one faulty process",
                "Lamport 1978, Time, clocks, and the ordering of events in a distributed system",
                "Peleg, Distributed Computing: A Locality-Sensitive Approach",
            ),
        ),
        Topic(
            "streaming",
            "Streaming & Sublinear Algorithms",
            "The streaming model, Morris counting, distinct elements, "
            "frequency moments, heavy hitters (Misra-Gries, CountSketch), "
            "property testing, the Johnson-Lindenstrauss lemma.",
            15,
            sources=(
                "Alon, Matias & Szegedy 1996, The space complexity of approximating the frequency moments",
                "Muthukrishnan, Data Streams: Algorithms and Applications",
                "Flajolet & Martin 1985, Probabilistic counting algorithms for data base applications",
                "Indyk 2006, Stable distributions, pseudorandom generators, embeddings and data stream computation",
            ),
        ),
        Topic(
            "communication",
            "Communication Complexity",
            "Deterministic protocols and rectangles, fooling sets, the rank bound, "
            "randomised and nondeterministic communication, disjointness, "
            "applications to streaming/circuit/data-structure lower bounds.",
            15,
            sources=(
                "Kushilevitz & Nisan, Communication Complexity",
                "Yao 1979, Some complexity questions related to distributive computing",
                "Rao & Yehudayoff, Communication Complexity and Applications",
            ),
        ),
        Topic(
            "online_algorithms",
            "Online Algorithms",
            "Competitive ratio, ski rental, paging and the k-server problem, "
            "adversary models, randomised online algorithms and the "
            "Yao principle, online matching.",
            15,
            sources=(
                "Borodin & El-Yaniv, Online Computation and Competitive Analysis",
                "Sleator & Tarjan 1985, Amortized efficiency of list update and paging rules",
                "Fiat & Woeginger (eds.), Online Algorithms: The State of the Art",
            ),
        ),
        Topic(
            "quantum",
            "Quantum Computation",
            "Qubits, unitary evolution and measurement, Deutsch-Jozsa, "
            "Simon's problem, Grover's algorithm and its optimality, "
            "the quantum Fourier transform, BQP and its basic relations.",
            15,
            sources=(
                "Nielsen & Chuang, Quantum Computation and Quantum Information",
                "Watrous, The Theory of Quantum Information",
                "Shor 1997, Polynomial-time algorithms for prime factorization and discrete logarithms",
                "Grover 1996, A fast quantum mechanical algorithm for database search",
                "Bennett, Bernstein, Brassard & Vazirani 1997, Strengths and weaknesses of quantum computing",
            ),
        ),
        Topic(
            "algebraic_complexity",
            "Algebraic & Lattice-Based Complexity",
            "Arithmetic circuits, VP and VNP, the permanent vs determinant question, "
            "polynomial identity testing, lattices and SVP/CVP, LLL, "
            "worst-case to average-case reductions.",
            15,
            sources=(
                "Burgisser, Clausen & Shokrollahi, Algebraic Complexity Theory",
                "Shpilka & Yehudayoff 2010, Arithmetic circuits: a survey of recent results and open questions",
                "Valiant 1979, Completeness classes in algebra",
                "Strassen 1969, Gaussian elimination is not optimal",
            ),
        ),
    ),
)

# ------------------------------------------------------------- optimization
OPTIMIZATION = Domain(
    "optimization",
    "Optimization & Operations Research",
    "The theory of optimizing over structured sets: when an optimum exists, when "
    "it is certified by a dual object, and how fast an iterative method reaches it.",
    "Mathlib has convexity (`Mathlib/Analysis/Convex/`: `Basic`, `Function`, "
    "`Hahn-Banach` separation, `KreinMilman`, `Jensen`), inner-product spaces, "
    "`Mathlib/Analysis/Calculus/` for derivatives and mean-value theorems, and "
    "`Mathlib/Combinatorics/` for matroids. Duality for finite LPs and "
    "convergence rates of iterative methods are largely missing.",
    (
        Topic(
            "convex_analysis",
            "Convex Analysis",
            "Convex sets and functions, separating and supporting hyperplanes, "
            "subgradients and the subdifferential, Fenchel conjugates and "
            "biconjugation, Fenchel-Rockafellar duality, strong convexity and "
            "smoothness and their duality, projections onto convex sets.",
            25,
            sources=(
                "Rockafellar, Convex Analysis",
                "Boyd & Vandenberghe, Convex Optimization",
                "Hiriart-Urruty & Lemarechal, Fundamentals of Convex Analysis",
            ),
        ),
        Topic(
            "lp_duality",
            "Linear Programming & Duality",
            "Farkas' lemma and the theorems of the alternative, weak and strong LP "
            "duality, complementary slackness, basic feasible solutions and vertices, "
            "correctness of a pivot rule, total unimodularity and integrality, "
            "LP formulations of flow and matching.",
            25,
            sources=(
                "Schrijver, Theory of Linear and Integer Programming",
                "Chvatal, Linear Programming",
                "Bertsimas & Tsitsiklis, Introduction to Linear Optimization",
                "Farkas 1902, Theorie der einfachen Ungleichungen",
            ),
        ),
        Topic(
            "first_order_methods",
            "First-Order Methods & Convergence Rates",
            "Gradient descent under L-smoothness and strong convexity, the O(1/k) "
            "and linear rates, projected and proximal gradient, mirror descent and "
            "Bregman divergences, Nesterov acceleration, stochastic gradient "
            "convergence in expectation, lower bounds for first-order methods.",
            25,
            sources=(
                "Nesterov, Lectures on Convex Optimization",
                "Beck, First-Order Methods in Optimization",
                "Nemirovski & Yudin, Problem Complexity and Method Efficiency in Optimization",
                "Beck & Teboulle 2009, A fast iterative shrinkage-thresholding algorithm",
            ),
        ),
        Topic(
            "submodular",
            "Submodular & Combinatorial Optimization",
            "Submodular and supermodular set functions, the Lovasz extension and its "
            "convexity, the greedy (1 - 1/e) guarantee under a cardinality "
            "constraint, matroids and the greedy algorithm, matroid intersection, "
            "polymatroids, symmetric submodular minimisation.",
            20,
            sources=(
                "Fujishige, Submodular Functions and Optimization",
                "Nemhauser, Wolsey & Fisher 1978, An analysis of approximations for maximizing submodular set functions",
                "Lovasz 1983, Submodular functions and convexity",
                "Schrijver, Combinatorial Optimization, ch. 44-49",
            ),
        ),
        Topic(
            "integer_programming",
            "Integer & Polyhedral Optimization",
            "Polyhedra, faces and vertices, the Minkowski-Weyl theorem, integer "
            "hulls, cutting planes and Chvatal-Gomory closure, branch-and-bound "
            "correctness, LP relaxations and integrality gaps, TDI systems.",
            20,
            sources=(
                "Schrijver, Theory of Linear and Integer Programming",
                "Nemhauser & Wolsey, Integer and Combinatorial Optimization",
                "Conforti, Cornuejols & Zambelli, Integer Programming",
                "Gomory 1958, Outline of an algorithm for integer solutions to linear programs",
            ),
        ),
    ),
)

# --------------------------------------------------- probability & statistics
PROBSTAT = Domain(
    "probability_statistics",
    "Probability & Mathematical Statistics",
    "Measure-theoretic probability and the theory of statistical inference: limit "
    "behaviour, concentration, what an estimator can achieve, and what no "
    "estimator can.",
    "Mathlib is strong here: `Mathlib/Probability/` (`ProbabilityMassFunction`, "
    "`Martingale`, `Independence`, `ConditionalExpectation`, `Variance`, "
    "`Moments`, `StrongLaw`, `CLT` material), `Mathlib/MeasureTheory/` for the "
    "foundations, and `Mathlib/Analysis/SpecialFunctions/` for the analytic "
    "machinery. Statistical decision theory and minimax lower bounds are absent.",
    (
        Topic(
            "measure_probability",
            "Measure-Theoretic Probability",
            "Probability spaces, random variables and pushforward measures, "
            "independence and product measures, expectation and its inequalities, "
            "conditional expectation as a projection, filtrations, martingales, "
            "optional stopping, Doob's inequalities and convergence theorems.",
            25,
            sources=(
                "Durrett, Probability: Theory and Examples",
                "Billingsley, Probability and Measure",
                "Kallenberg, Foundations of Modern Probability",
            ),
        ),
        Topic(
            "limit_theorems",
            "Limit Theorems",
            "Modes of convergence and their relations, Borel-Cantelli, the weak and "
            "strong laws of large numbers, characteristic functions and Levy "
            "continuity, the central limit theorem, Berry-Esseen, "
            "Cramer's large-deviation theorem and the rate function.",
            25,
            sources=(
                "Durrett, ch. 2-3",
                "Billingsley, Convergence of Probability Measures",
                "Petrov, Limit Theorems of Probability Theory",
            ),
        ),
        Topic(
            "concentration",
            "Concentration of Measure",
            "Markov and Chebyshev, sub-Gaussian and sub-exponential variables, "
            "Chernoff, Hoeffding, Bernstein, bounded differences (McDiarmid), "
            "Azuma-Hoeffding for martingales, the entropy method and "
            "log-Sobolev-style bounds, Talagrand's inequality.",
            25,
            sources=(
                "Boucheron, Lugosi & Massart, Concentration Inequalities",
                "Vershynin, High-Dimensional Probability",
                "Ledoux, The Concentration of Measure Phenomenon",
                "Hoeffding 1963, Probability inequalities for sums of bounded random variables",
            ),
        ),
        Topic(
            "estimation",
            "Estimation Theory",
            "Sufficiency and the factorisation theorem, exponential families, "
            "unbiasedness, the Cramer-Rao bound, Rao-Blackwell and Lehmann-Scheffe, "
            "consistency and asymptotic normality of the MLE, Fisher information, "
            "the Bayes estimator and admissibility.",
            20,
            sources=(
                "Lehmann & Casella, Theory of Point Estimation",
                "van der Vaart, Asymptotic Statistics",
                "Le Cam, Asymptotic Methods in Statistical Decision Theory",
            ),
        ),
        Topic(
            "hypothesis_testing",
            "Hypothesis Testing",
            "The Neyman-Pearson lemma, monotone likelihood ratio and UMP tests, "
            "the generalised likelihood ratio, Wald and score tests, "
            "asymptotic chi-squared behaviour, multiple testing, "
            "familywise error and false discovery rate control.",
            20,
            sources=(
                "Lehmann & Romano, Testing Statistical Hypotheses",
                "Neyman & Pearson 1933, On the problem of the most efficient tests of statistical hypotheses",
                "van der Vaart, ch. 15-16",
            ),
        ),
        Topic(
            "minimax",
            "Minimax Theory & Information-Theoretic Lower Bounds",
            "Statistical decision theory, risk and minimax risk, Le Cam's two-point "
            "method, Fano's inequality and its statistical form, Assouad's lemma, "
            "packing and metric entropy, minimax rates for estimation.",
            20,
            sources=(
                "Tsybakov, Introduction to Nonparametric Estimation",
                "Wainwright, High-Dimensional Statistics",
                "Yu 1997, Assouad, Fano, and Le Cam",
                "Ibragimov & Has'minskii, Statistical Estimation: Asymptotic Theory",
            ),
        ),
    ),
)

# ------------------------------------------------------------------- logic
LOGIC = Domain(
    "logic_foundations",
    "Mathematical Logic & Foundations",
    "The mathematics of formal systems themselves: what structures satisfy a "
    "theory, what a proof system can and cannot prove, and the set-theoretic "
    "ground everything else stands on.",
    "Mathlib has `Mathlib/ModelTheory/` (languages, structures, elementary maps, "
    "ultraproducts, satisfiability, quantifier elimination), "
    "`Mathlib/SetTheory/` (ZFC, ordinals, cardinals, games), and "
    "`Mathlib/Order/` for the order-theoretic machinery. Proof theory and the "
    "incompleteness theorems are not in Mathlib.",
    (
        Topic(
            "set_theory",
            "Set Theory",
            "The ZFC axioms, well-orders and transfinite recursion, ordinal and "
            "cardinal arithmetic, cofinality, the axiom of choice and its "
            "equivalents (Zorn, well-ordering, Tychonoff), the cumulative hierarchy, "
            "clubs and stationary sets.",
            20,
            sources=(
                "Jech, Set Theory",
                "Kunen, Set Theory: An Introduction to Independence Proofs",
                "Godel 1940, The Consistency of the Continuum Hypothesis",
            ),
        ),
        Topic(
            "model_theory",
            "Model Theory",
            "First-order languages and structures, elementary equivalence and "
            "embeddings, the compactness theorem, Lowenheim-Skolem, ultraproducts "
            "and Los's theorem, types and saturation, quantifier elimination, "
            "categoricity, o-minimality.",
            20,
            sources=(
                "Hodges, Model Theory",
                "Marker, Model Theory: An Introduction",
                "Chang & Keisler, Model Theory",
                "Tent & Ziegler, A Course in Model Theory",
            ),
        ),
        Topic(
            "proof_theory",
            "Proof Theory",
            "Natural deduction and sequent calculus, structural rules, cut "
            "elimination and its consequences, the subformula property, "
            "normalisation for typed lambda calculus, Curry-Howard, "
            "intuitionistic logic and Kripke semantics, ordinal analysis basics.",
            20,
            sources=(
                "Troelstra & Schwichtenberg, Basic Proof Theory",
                "Takeuti, Proof Theory",
                "Gentzen 1935, Untersuchungen uber das logische Schliessen",
                "Girard, Lafont & Taylor, Proofs and Types",
            ),
        ),
        Topic(
            "incompleteness",
            "Incompleteness & Definability",
            "Arithmetisation of syntax, representability of recursive functions, "
            "the diagonal lemma, Godel's first and second incompleteness theorems, "
            "Tarski's undefinability of truth, Lob's theorem and provability logic, "
            "Rosser's improvement.",
            15,
            sources=(
                "Godel 1931, Uber formal unentscheidbare Satze der Principia Mathematica",
                "Smullyan, Godel's Incompleteness Theorems",
                "Boolos, The Logic of Provability",
                "Hajek & Pudlak, Metamathematics of First-Order Arithmetic",
            ),
        ),
    ),
)

# ---------------------------------------------------- game theory & economics
GAME_ECON = Domain(
    "game_theory_economics",
    "Game Theory & Mathematical Economics",
    "Strategic interaction and the theory of collective decisions: when "
    "equilibria exist, what aggregation rules are possible, and what mechanisms "
    "can be made incentive-compatible.",
    "Mathlib has fixed-point theorems (`Mathlib/Topology/`, Brouwer via "
    "`Mathlib/Analysis/`), convexity and separation, `Mathlib/Order/` for "
    "preference and lattice structure, and combinatorial matching material. "
    "Game-theoretic solution concepts themselves are not formalized.",
    (
        Topic(
            "equilibria",
            "Equilibria in Games",
            "Normal-form games, dominance and iterated elimination, mixed "
            "strategies, existence of Nash equilibrium via Kakutani/Brouwer, "
            "the zero-sum minimax theorem and its LP duality proof, correlated "
            "equilibrium, potential games, evolutionary stability.",
            20,
            sources=(
                "Nash 1951, Non-cooperative games",
                "Osborne & Rubinstein, A Course in Game Theory",
                "Fudenberg & Tirole, Game Theory",
                "Nisan, Roughgarden, Tardos & Vazirani, Algorithmic Game Theory",
            ),
        ),
        Topic(
            "social_choice",
            "Social Choice Theory",
            "Preference aggregation, Arrow's impossibility theorem, May's theorem "
            "for majority rule, the Gibbard-Satterthwaite theorem, single-peaked "
            "preferences and the median voter theorem, the Condorcet paradox, "
            "judgment aggregation.",
            20,
            sources=(
                "Arrow 1951, Social Choice and Individual Values",
                "Gibbard 1973, Manipulation of voting schemes",
                "Satterthwaite 1975, Strategy-proofness and Arrow's conditions",
                "Moulin, Axioms of Cooperative Decision Making",
            ),
        ),
        Topic(
            "mechanism_design",
            "Mechanism Design & Auctions",
            "Incentive compatibility and individual rationality, the revelation "
            "principle, VCG mechanisms and their efficiency, Myerson's optimal "
            "auction and virtual values, revenue equivalence, "
            "budget balance impossibility (Myerson-Satterthwaite).",
            20,
            sources=(
                "Myerson 1981, Optimal auction design",
                "Vickrey 1961, Counterspeculation, auctions, and competitive sealed tenders",
                "Clarke 1971 and Groves 1973, the pivotal mechanism",
                "Borgers, An Introduction to the Theory of Mechanism Design",
            ),
        ),
        Topic(
            "fair_division",
            "Fair Division",
            "Allocating indivisible goods and chores: envy-freeness and its "
            "relaxations (EF1, EFX), proportionality (PROP, PROP1, PROPx), the "
            "maximin share and the AnyPrice share, pairwise and groupwise "
            "notions, unequal entitlements, and which notion implies which. "
            "Open targets: the implications Garg and Sharma (arXiv:2502.02815, "
            "Sec. 6) list as unresolved, e.g. whether MXS implies EEF1 for "
            "additive goods.",
            20,
            sources=(
                "Garg & Sharma 2025, Exploring Relations among Fairness Notions in "
                "Discrete Fair Division, arXiv:2502.02815",
                "Budish 2011, The combinatorial assignment problem",
                "Caragiannis, Kurokawa, Moulin, Procaccia, Shah & Wang 2019, The "
                "unreasonable fairness of maximum Nash welfare",
                "Babaioff, Ezra & Feige 2023, Fair-share allocations for agents with "
                "arbitrary entitlements",
                "Amanatidis, Aziz, Birmpas et al. 2023, Fair division of indivisible "
                "goods: recent progress and open questions",
            ),
        ),
        Topic(
            "matching_markets",
            "Matching & Market Design",
            "Stable matchings, Gale-Shapley correctness and optimality, the lattice "
            "structure of stable matchings, strategy-proofness for the proposing "
            "side, the rural hospitals theorem, top trading cycles and core "
            "stability in housing markets. Open target: the upper half of the "
            "Shield-Core conjecture (Ishida 2026, arXiv:2609.17418), that in the "
            "cyclic Hollow-Shell profile C_n no complete matching has more than "
            "floor((n-1)^2/4) blocking pairs; build toward it through the "
            "displacement form of blocking (Ishida, Prop. 5.1) and counting.",
            20,
            sources=(
                "Gale & Shapley 1962, College admissions and the stability of marriage",
                "Roth & Sotomayor, Two-Sided Matching",
                "Shapley & Shubik 1971, The assignment game I: the core",
                "Ishida 2026, A Quadratic Lower Bound for the Shield Number of the "
                "Stable Marriage Problem, arXiv:2609.17418",
            ),
        ),
        Topic(
            "general_equilibrium",
            "General Equilibrium & Cooperative Games",
            "Exchange economies, Walrasian equilibrium and its existence, the first "
            "and second welfare theorems, the core and its convergence, "
            "cooperative games, the Shapley value and its axiomatisation, "
            "convex games and the core of a submodular game, simple and weighted "
            "voting games, swing tables and semivalue power indices (Fried's "
            "swing-rigidity conjecture, arXiv:2607.07013, Conj. 10.2).",
            15,
            sources=(
                "Arrow & Debreu 1954, Existence of an equilibrium for a competitive economy",
                "Debreu, Theory of Value",
                "Mas-Colell, Whinston & Green, Microeconomic Theory, ch. 15-17",
                "Fried 2026, What Semivalues Cannot See: The Information Content of "
                "Anonymous Marginal Values, arXiv:2607.07013",
                "Chow 1961, On the characterization of threshold functions",
            ),
        ),
        Topic(
            "combinatorial_games",
            "Combinatorial Games",
            "Finite two-player games of perfect information solved by backward "
            "induction: game values (win/draw/loss) under optimal play, "
            "strategy-stealing and pairing strategies, endgame analysis, parity "
            "invariants. Open target: the Catch-Up conjecture (Isaksen-Ismail-"
            "Brams-Nealen 2015), that Catch-Up on {1..N} is a draw whenever "
            "1+...+N is even. Its definitions are imported verbatim from "
            "google-deepmind/formal-conjectures; build lemmas toward it -- the "
            "value as an existential over moves, a computable mirror that "
            "`decide` can evaluate for small N, parity of the final score "
            "difference, and endgames with few numbers left (Feng 2024).",
            # Sized for the ladder an open problem needs, not for a textbook
            # chapter: at 15 the coverage rule declared the topic done while
            # the conjecture was still being decomposed.
            60,
            sources=(
                "Isaksen, Ismail, Brams & Nealen 2015, Catch-Up: A Game in Which the Lead Alternates",
                "Feng 2024, Analysis of All the End Game Possibilities in Catch-up When There Are 3 or 4 Pieces Remaining",
                "google-deepmind/formal-conjectures, FormalConjectures/Paper/CatchUpConjecture.lean",
                "Berlekamp, Conway & Guy, Winning Ways for Your Mathematical Plays",
            ),
        ),
    ),
)


# ---------------------------------------------------------------- physics
PHYSICS = Domain(
    "physics",
    "Theoretical Physics",
    "The mathematical structure of physical theory: the variational principles "
    "that generate the equations of motion, the symmetries that constrain them, "
    "the conserved quantities that follow, and the operator and ensemble "
    "formalisms of quantum and statistical mechanics.",
    "Mathlib has most of the analysis this needs but almost none of the physics. "
    "Available: `Mathlib/Analysis/InnerProductSpace/` (adjoints, "
    "`IsSelfAdjoint`, the finite-dimensional spectral theorem in `Spectrum`, "
    "`Mathlib/Analysis/InnerProductSpace/Basic` for the Cauchy-Schwarz "
    "machinery an uncertainty relation rests on), `Mathlib/Analysis/Calculus/` "
    "(`fderiv`, mean value, `Mathlib/Analysis/Calculus/LagrangeMultipliers`), "
    "`Mathlib/Analysis/ODE/` (Gronwall, Picard-Lindelof), "
    "`Mathlib/Analysis/Fourier/` and `Mathlib/Analysis/Distribution/`, "
    "`Mathlib/MeasureTheory/` with the divergence theorem in "
    "`MeasureTheory/Integral/DivergenceTheorem`, `Mathlib/Probability/` plus "
    "`Analysis/SpecialFunctions/Log/NegMulLog` for entropy, "
    "`Mathlib/Dynamics/Ergodic/` (Birkhoff), `Mathlib/Geometry/Manifold/`, "
    "and `Mathlib/LinearAlgebra/` for quadratic and bilinear forms, matrix "
    "groups, `SymplecticGroup`, `CliffordAlgebra` and `TensorProduct`. Absent: "
    "Lagrangian and Hamiltonian mechanics, symplectic manifolds and Poisson "
    "brackets, Noether's theorem, the Lorentz group and Minkowski spacetime, "
    "Maxwell's equations, quantum states and observables as such, and the "
    "thermodynamic ensembles. Build those here, on top of the analysis above -- "
    "a state is a vector in an existing `InnerProductSpace`, an observable a "
    "`ContinuousLinearMap` with `IsSelfAdjoint`, never a fresh structure that "
    "re-founds Hilbert space badly.",
    (
        Topic(
            "classical_mechanics",
            "Lagrangian & Hamiltonian Mechanics",
            "Stationary action and the Euler-Lagrange equations, cyclic coordinates "
            "and conserved momenta, Noether's theorem for one-parameter symmetry "
            "groups, the Legendre transform and Hamilton's equations, Poisson "
            "brackets and their algebra, conservation of the Hamiltonian, "
            "Liouville's theorem on phase-space volume, canonical transformations, "
            "central-force motion and Kepler's laws, small oscillations and normal "
            "modes, the inertia tensor and rigid-body motion.",
            25,
            sources=(
                "Landau & Lifshitz, Mechanics",
                "Arnold, Mathematical Methods of Classical Mechanics",
                "Goldstein, Poole & Safko, Classical Mechanics",
                "Noether 1918, Invariante Variationsprobleme",
                "Abraham & Marsden, Foundations of Mechanics",
            ),
        ),
        Topic(
            "quantum_mechanics",
            "Quantum Mechanics",
            "States as unit vectors and observables as self-adjoint operators, the "
            "spectral theorem and the Born rule, expectation values, the canonical "
            "commutation relations, the Robertson-Schrodinger uncertainty relation, "
            "unitary time evolution and Stone's theorem, the Ehrenfest theorem, "
            "ladder operators and the harmonic oscillator spectrum, spin-1/2 and the "
            "Pauli algebra, composite systems via tensor products, density matrices "
            "and the partial trace, entanglement, no-cloning, the CHSH bound, the "
            "variational characterisation of the ground-state energy.",
            25,
            sources=(
                "von Neumann, Mathematical Foundations of Quantum Mechanics",
                "Hall, Quantum Theory for Mathematicians",
                "Reed & Simon, Methods of Modern Mathematical Physics I: Functional Analysis",
                "Bell 1964, On the Einstein Podolsky Rosen paradox",
                "Nielsen & Chuang, Quantum Computation and Quantum Information, ch. 2",
            ),
        ),
        Topic(
            "statistical_mechanics",
            "Statistical Mechanics & Thermodynamics",
            "The microcanonical, canonical and grand-canonical ensembles, the "
            "partition function and the free energy, the Boltzmann distribution as "
            "the maximum-entropy state at fixed mean energy, Gibbs' variational "
            "principle and the non-negativity of relative entropy, convexity of the "
            "free energy and thermodynamic identities, fluctuation-response "
            "identities (variance as a susceptibility), Liouville's theorem and the "
            "ergodic hypothesis, the H-theorem, the one-dimensional Ising model by "
            "transfer matrix and the absence of a phase transition in it.",
            20,
            sources=(
                "Ruelle, Statistical Mechanics: Rigorous Results",
                "Friedli & Velenik, Statistical Mechanics of Lattice Systems",
                "Landau & Lifshitz, Statistical Physics, Part 1",
                "Jaynes 1957, Information theory and statistical mechanics",
                "Ellis, Entropy, Large Deviations, and Statistical Mechanics",
            ),
        ),
        Topic(
            "special_relativity",
            "Special Relativity & Minkowski Geometry",
            "The Minkowski bilinear form and the classification of vectors into "
            "timelike, null and spacelike, invariance of the interval, the Lorentz "
            "group and boosts as hyperbolic rotations, composition of velocities, "
            "proper time and the reversed triangle inequality (the twin paradox), "
            "the causal order and its invariance, four-momentum, the mass shell and "
            "invariant mass, relativistic energy and its Newtonian limit, the "
            "Doppler shift, Thomas precession.",
            20,
            sources=(
                "Einstein 1905, Zur Elektrodynamik bewegter Korper",
                "Minkowski 1908, Raum und Zeit",
                "Naber, The Geometry of Minkowski Spacetime",
                "Misner, Thorne & Wheeler, Gravitation, ch. 1-6",
                "Wald, General Relativity, ch. 1-4",
            ),
        ),
        Topic(
            "classical_fields",
            "Classical Field Theory & Electromagnetism",
            "Maxwell's equations, charge conservation and the continuity equation, "
            "scalar and vector potentials and gauge invariance, the wave equation in "
            "vacuum and its finite propagation speed, the Poynting theorem and field "
            "energy, Lorentz covariance of the field equations, field Lagrangians "
            "and the Euler-Lagrange equations of a field, Noether currents for "
            "internal and spacetime symmetries, the Klein-Gordon equation and its "
            "conserved energy-momentum tensor.",
            20,
            sources=(
                "Jackson, Classical Electrodynamics",
                "Landau & Lifshitz, The Classical Theory of Fields",
                "Maxwell 1865, A dynamical theory of the electromagnetic field",
                "Frankel, The Geometry of Physics",
                "Peskin & Schroeder, An Introduction to Quantum Field Theory, ch. 2",
            ),
        ),
        Topic(
            "quantum_field_theory",
            "Quantum Field Theory & Particle Physics",
            "Free fields and their quantization, Wick's theorem and Feynman "
            "diagrams, Lorentz and gauge group representations, Weyl and Dirac "
            "spinors, the Standard Model's gauge group and particle content, "
            "anomaly cancellation, the Higgs potential, the CKM matrix and its "
            "unitarity, supersymmetric and string-inspired extensions.",
            20,
            sources=(
                "Peskin & Schroeder, An Introduction to Quantum Field Theory",
                "Weinberg, The Quantum Theory of Fields",
                "Srednicki, Quantum Field Theory",
                "Polchinski, String Theory",
            ),
        ),
        Topic(
            "condensed_matter",
            "Condensed Matter Physics",
            "Lattices and Bloch's theorem, tight-binding models, band structure, "
            "spin chains and the Ising and Heisenberg models, phases and order "
            "parameters, topological invariants of band insulators.",
            15,
            sources=(
                "Ashcroft & Mermin, Solid State Physics",
                "Altland & Simons, Condensed Matter Field Theory",
                "Sachdev, Quantum Phase Transitions",
            ),
        ),
        Topic(
            "fluid_dynamics",
            "Fluid Dynamics",
            "The continuity and Euler equations, incompressible and potential "
            "flow, Bernoulli's theorem, vorticity and Kelvin's circulation "
            "theorem, the Navier-Stokes equations and their scaling.",
            15,
            sources=(
                "Landau & Lifshitz, Fluid Mechanics",
                "Batchelor, An Introduction to Fluid Dynamics",
                "Chorin & Marsden, A Mathematical Introduction to Fluid Mechanics",
            ),
        ),
        Topic(
            "cosmology",
            "General Relativity & Cosmology",
            "The FLRW metric and the Friedmann equations, the scale factor and "
            "the Hubble parameter, the cosmological constant, horizons, "
            "Schwarzschild spacetime and geodesic motion.",
            15,
            sources=(
                "Carroll, Spacetime and Geometry",
                "Weinberg, Cosmology",
                "Wald, General Relativity",
            ),
        ),
    ),
)

# ------------------------------------------------------------ number theory
NUMBER_THEORY = Domain(
    "number_theory",
    "Number Theory",
    "Elementary questions about the integers -- divisibility, factorizations "
    "and permutations constrained by divisibility -- including small open "
    "problems from the recent literature.",
    "Mathlib has divisibility and gcd (`Mathlib/Algebra/GCDMonoid/`, "
    "`Nat.gcd`), primes and factorizations (`Nat.Prime`, `Nat.primeFactors`, "
    "`Nat.factorization`), `ZMod`, `Int.emod` and the Chinese remainder "
    "theorem, and `Equiv.Perm` for permutations.",
    (
        Topic(
            "elementary_number_theory",
            "Elementary Number Theory",
            "Divisibility, congruences, factorizations and Diophantine "
            "conditions. Open targets: (1) crystals have unique components "
            "(Abrate-Barbero-Cerruti-Murru 2016, arXiv:1601.03081; "
            "formal-conjectures `crystals_components_unique`) -- if an odd "
            "n = ab = cd with 2(a+1)(b+1) | (a+b)^2 + (ab+1)^2 and the same for "
            "c, d, then {a, b} = {c, d}; (2) a weakly consecutive sequence "
            "begins or ends with 1 (Garrison-Seiler-Knowles 2024, "
            "arXiv:2401.09497, Conjecture 5.2). Build toward them through the "
            "equivalent divisibility conditions and the residue-class structure "
            "of the positions of multiples.",
            # Sized for the ladders two open problems need.
            30,
            sources=(
                "Hardy & Wright, An Introduction to the Theory of Numbers",
                "Abrate, Barbero, Cerruti & Murru 2016, The Biharmonic Mean, "
                "arXiv:1601.03081",
                "Garrison, Seiler & Knowles 2024, Weakly Consecutive Sequences, "
                "arXiv:2401.09497",
            ),
        ),
    ),
)


DOMAINS: tuple[Domain, ...] = (
    TCS,
    OPTIMIZATION,
    PROBSTAT,
    LOGIC,
    GAME_ECON,
    PHYSICS,
    NUMBER_THEORY,
)
DOMAIN_BY_NAME = {d.name: d for d in DOMAINS}
DOMAIN_NAMES = [d.name for d in DOMAINS]


def all_topics() -> list[tuple[Domain, Topic]]:
    return [(d, t) for d in DOMAINS for t in d.topics]


def _assert_unique() -> None:
    seen: dict[str, str] = {}
    for d, t in all_topics():
        if t.name in seen:
            raise ValueError(
                f"topic name '{t.name}' is used by both '{seen[t.name]}' and "
                f"'{d.name}'; topic names are the primary key and must be unique"
            )
        seen[t.name] = d.name


_assert_unique()


def install(store) -> list[str]:
    """Register every domain's topics. `active_domains` decides what is worked on.

    Returns the names of stale topics that were pruned (topics that left the
    curriculum and have no nodes attached).
    """
    for domain, topic in all_topics():
        store.upsert_topic(
            topic.name,
            domain=domain.name,
            title=topic.title,
            description=topic.description,
            target=topic.target,
        )
    return store.prune_topics([t.name for _, t in all_topics()])


def topics_of(domains: list[str] | None) -> list[str]:
    if not domains:
        return [t.name for _, t in all_topics()]
    return [t.name for d, t in all_topics() if d.name in set(domains)]
