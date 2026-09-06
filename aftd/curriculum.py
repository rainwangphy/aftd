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

from dataclasses import dataclass, field


@dataclass(frozen=True)
class Topic:
    name: str
    title: str
    description: str
    target: int = 20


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
        ),
        Topic(
            "automata",
            "Automata & Formal Languages",
            "DFA/NFA/epsilon-NFA equivalence, regular expressions, closure properties, "
            "the pumping lemma, Myhill-Nerode, minimisation, two-way automata, "
            "context-free grammars, Chomsky normal form, pushdown automata, the CFL "
            "pumping lemma, Ogden's lemma, deterministic CFLs, the Chomsky hierarchy.",
            30,
        ),
        Topic(
            "complexity_basics",
            "Complexity Classes & Machine Models",
            "Time and space complexity, P, NP, coNP, PSPACE, EXP, L, NL, the class "
            "definitions via TMs and via verifiers, linear speedup, tape reduction, "
            "closure of classes under complement/union, padding arguments.",
            30,
        ),
        Topic(
            "hierarchy",
            "Diagonalisation & Hierarchy Theorems",
            "The time and space hierarchy theorems, the gap theorem, the speedup "
            "theorem, Ladner's theorem on NP-intermediate problems, relativisation "
            "and the Baker-Gill-Solovay theorem.",
            15,
        ),
        Topic(
            "np_completeness",
            "NP-Completeness & Reductions",
            "Karp reductions, Cook-Levin, SAT/3SAT/CLIQUE/VERTEX-COVER/SUBSET-SUM/"
            "HAMPATH and their reductions, completeness under composition of "
            "reductions, self-reducibility, NP-hardness of optimisation problems.",
            30,
        ),
        Topic(
            "space_complexity",
            "Space Complexity",
            "Savitch's theorem, PSPACE-completeness of TQBF, NL and NL-completeness "
            "of PATH, Immerman-Szelepcsenyi, L vs NL, configuration graphs, "
            "logspace reductions and their composability.",
            20,
        ),
        Topic(
            "circuits",
            "Circuit Complexity & Lower Bounds",
            "Boolean circuits and formulas, P/poly, Karp-Lipton, the counting "
            "argument for hard functions, AC0 and the parity lower bound, monotone "
            "circuits, decision trees, certificate/sensitivity/degree measures.",
            20,
        ),
        Topic(
            "randomness",
            "Randomised Computation",
            "BPP, RP, ZPP, one-sided vs two-sided error, amplification via Chernoff "
            "bounds, BPP in P/poly (Adleman), Sipser-Gacs, polynomial identity "
            "testing and Schwartz-Zippel, the probabilistic method, derandomisation "
            "via pairwise independence and expanders.",
            25,
        ),
        Topic(
            "interactive",
            "Interactive Proofs & PCP",
            "IP, Arthur-Merlin, public vs private coins, sumcheck, IP = PSPACE, "
            "the PCP theorem statement, hardness of approximation via gap-preserving "
            "reductions, MIP, zero knowledge.",
            15,
        ),
        Topic(
            "approximation",
            "Approximation & Inapproximability",
            "Approximation ratios, greedy set cover, LP relaxation and rounding, "
            "primal-dual, PTAS/FPTAS, APX-hardness, the unique games conjecture, "
            "the Goemans-Williamson bound.",
            20,
        ),
        Topic(
            "algorithms",
            "Algorithm Design & Analysis",
            "Correctness and running time of sorting/selection/divide-and-conquer, "
            "the master theorem, comparison-sorting lower bounds, greedy correctness "
            "via exchange arguments and matroids, dynamic programming optimality, "
            "amortised analysis, union-find, hashing.",
            30,
        ),
        Topic(
            "data_structures",
            "Data Structures",
            "Balanced search trees, heaps, the potential method, universal and "
            "perfect hashing, Bloom filters, van Emde Boas, succinct structures, "
            "cell-probe lower bounds.",
            15,
        ),
        Topic(
            "graphs",
            "Graph Theory & Graph Algorithms",
            "Connectivity, trees and spanning trees, matchings and Hall's theorem, "
            "Konig's theorem, max-flow min-cut, shortest paths and their correctness, "
            "planarity and Euler's formula, colouring, expander basics, "
            "matroid intersection.",
            30,
        ),
        Topic(
            "combinatorics",
            "Combinatorics for TCS",
            "Counting arguments, pigeonhole, inclusion-exclusion, Ramsey, "
            "the Lovasz local lemma, entropy and the entropy method, "
            "extremal set theory, the probabilistic method in combinatorics.",
            25,
        ),
        Topic(
            "information",
            "Information Theory & Coding",
            "Shannon entropy, mutual information, the chain rule, Kraft's inequality, "
            "source coding, channel capacity, Hamming and Singleton bounds, "
            "linear codes, Reed-Solomon, list decoding.",
            20,
        ),
        Topic(
            "cryptography",
            "Foundations of Cryptography",
            "One-way functions, hardcore predicates and Goldreich-Levin, "
            "pseudorandom generators and the hybrid argument, PRFs, "
            "semantic security, commitment schemes, secret sharing, "
            "reductions between primitives.",
            20,
        ),
        Topic(
            "learning",
            "Computational Learning Theory",
            "PAC learning, sample complexity, VC dimension and the "
            "Sauer-Shelah lemma, uniform convergence, Occam's razor, "
            "boosting, online learning and regret, mistake bounds.",
            20,
        ),
        Topic(
            "proof_complexity",
            "Proof Complexity",
            "Proof systems in the Cook-Reckhow sense, resolution and its "
            "completeness, resolution lower bounds via width, Frege and "
            "extended Frege, the relation to NP vs coNP, "
            "descriptive complexity and Fagin's theorem.",
            20,
        ),
        Topic(
            "distributed",
            "Distributed & Parallel Computation",
            "The LOCAL and CONGEST models, colouring and MIS, lower bounds via "
            "indistinguishability, consensus, the FLP impossibility result, "
            "Byzantine agreement, PRAM models, NC and parallel speedup.",
            15,
        ),
        Topic(
            "streaming",
            "Streaming & Sublinear Algorithms",
            "The streaming model, Morris counting, distinct elements, "
            "frequency moments, heavy hitters (Misra-Gries, CountSketch), "
            "property testing, the Johnson-Lindenstrauss lemma.",
            15,
        ),
        Topic(
            "communication",
            "Communication Complexity",
            "Deterministic protocols and rectangles, fooling sets, the rank bound, "
            "randomised and nondeterministic communication, disjointness, "
            "applications to streaming/circuit/data-structure lower bounds.",
            15,
        ),
        Topic(
            "online_algorithms",
            "Online Algorithms",
            "Competitive ratio, ski rental, paging and the k-server problem, "
            "adversary models, randomised online algorithms and the "
            "Yao principle, online matching.",
            15,
        ),
        Topic(
            "quantum",
            "Quantum Computation",
            "Qubits, unitary evolution and measurement, Deutsch-Jozsa, "
            "Simon's problem, Grover's algorithm and its optimality, "
            "the quantum Fourier transform, BQP and its basic relations.",
            15,
        ),
        Topic(
            "algebraic_complexity",
            "Algebraic & Lattice-Based Complexity",
            "Arithmetic circuits, VP and VNP, the permanent vs determinant question, "
            "polynomial identity testing, lattices and SVP/CVP, LLL, "
            "worst-case to average-case reductions.",
            15,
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
        ),
        Topic(
            "lp_duality",
            "Linear Programming & Duality",
            "Farkas' lemma and the theorems of the alternative, weak and strong LP "
            "duality, complementary slackness, basic feasible solutions and vertices, "
            "correctness of a pivot rule, total unimodularity and integrality, "
            "LP formulations of flow and matching.",
            25,
        ),
        Topic(
            "first_order_methods",
            "First-Order Methods & Convergence Rates",
            "Gradient descent under L-smoothness and strong convexity, the O(1/k) "
            "and linear rates, projected and proximal gradient, mirror descent and "
            "Bregman divergences, Nesterov acceleration, stochastic gradient "
            "convergence in expectation, lower bounds for first-order methods.",
            25,
        ),
        Topic(
            "submodular",
            "Submodular & Combinatorial Optimization",
            "Submodular and supermodular set functions, the Lovasz extension and its "
            "convexity, the greedy (1 - 1/e) guarantee under a cardinality "
            "constraint, matroids and the greedy algorithm, matroid intersection, "
            "polymatroids, symmetric submodular minimisation.",
            20,
        ),
        Topic(
            "integer_programming",
            "Integer & Polyhedral Optimization",
            "Polyhedra, faces and vertices, the Minkowski-Weyl theorem, integer "
            "hulls, cutting planes and Chvatal-Gomory closure, branch-and-bound "
            "correctness, LP relaxations and integrality gaps, TDI systems.",
            20,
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
        ),
        Topic(
            "limit_theorems",
            "Limit Theorems",
            "Modes of convergence and their relations, Borel-Cantelli, the weak and "
            "strong laws of large numbers, characteristic functions and Levy "
            "continuity, the central limit theorem, Berry-Esseen, "
            "Cramer's large-deviation theorem and the rate function.",
            25,
        ),
        Topic(
            "concentration",
            "Concentration of Measure",
            "Markov and Chebyshev, sub-Gaussian and sub-exponential variables, "
            "Chernoff, Hoeffding, Bernstein, bounded differences (McDiarmid), "
            "Azuma-Hoeffding for martingales, the entropy method and "
            "log-Sobolev-style bounds, Talagrand's inequality.",
            25,
        ),
        Topic(
            "estimation",
            "Estimation Theory",
            "Sufficiency and the factorisation theorem, exponential families, "
            "unbiasedness, the Cramer-Rao bound, Rao-Blackwell and Lehmann-Scheffe, "
            "consistency and asymptotic normality of the MLE, Fisher information, "
            "the Bayes estimator and admissibility.",
            20,
        ),
        Topic(
            "hypothesis_testing",
            "Hypothesis Testing",
            "The Neyman-Pearson lemma, monotone likelihood ratio and UMP tests, "
            "the generalised likelihood ratio, Wald and score tests, "
            "asymptotic chi-squared behaviour, multiple testing, "
            "familywise error and false discovery rate control.",
            20,
        ),
        Topic(
            "minimax",
            "Minimax Theory & Information-Theoretic Lower Bounds",
            "Statistical decision theory, risk and minimax risk, Le Cam's two-point "
            "method, Fano's inequality and its statistical form, Assouad's lemma, "
            "packing and metric entropy, minimax rates for estimation.",
            20,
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
        ),
        Topic(
            "model_theory",
            "Model Theory",
            "First-order languages and structures, elementary equivalence and "
            "embeddings, the compactness theorem, Lowenheim-Skolem, ultraproducts "
            "and Los's theorem, types and saturation, quantifier elimination, "
            "categoricity, o-minimality.",
            20,
        ),
        Topic(
            "proof_theory",
            "Proof Theory",
            "Natural deduction and sequent calculus, structural rules, cut "
            "elimination and its consequences, the subformula property, "
            "normalisation for typed lambda calculus, Curry-Howard, "
            "intuitionistic logic and Kripke semantics, ordinal analysis basics.",
            20,
        ),
        Topic(
            "incompleteness",
            "Incompleteness & Definability",
            "Arithmetisation of syntax, representability of recursive functions, "
            "the diagonal lemma, Godel's first and second incompleteness theorems, "
            "Tarski's undefinability of truth, Lob's theorem and provability logic, "
            "Rosser's improvement.",
            15,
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
        ),
        Topic(
            "social_choice",
            "Social Choice Theory",
            "Preference aggregation, Arrow's impossibility theorem, May's theorem "
            "for majority rule, the Gibbard-Satterthwaite theorem, single-peaked "
            "preferences and the median voter theorem, the Condorcet paradox, "
            "judgment aggregation.",
            20,
        ),
        Topic(
            "mechanism_design",
            "Mechanism Design & Auctions",
            "Incentive compatibility and individual rationality, the revelation "
            "principle, VCG mechanisms and their efficiency, Myerson's optimal "
            "auction and virtual values, revenue equivalence, "
            "budget balance impossibility (Myerson-Satterthwaite).",
            20,
        ),
        Topic(
            "matching_markets",
            "Matching & Market Design",
            "Stable matchings, Gale-Shapley correctness and optimality, the lattice "
            "structure of stable matchings, strategy-proofness for the proposing "
            "side, the rural hospitals theorem, top trading cycles and core "
            "stability in housing markets.",
            20,
        ),
        Topic(
            "general_equilibrium",
            "General Equilibrium & Cooperative Games",
            "Exchange economies, Walrasian equilibrium and its existence, the first "
            "and second welfare theorems, the core and its convergence, "
            "cooperative games, the Shapley value and its axiomatisation, "
            "convex games and the core of a submodular game.",
            15,
        ),
    ),
)


DOMAINS: tuple[Domain, ...] = (TCS, OPTIMIZATION, PROBSTAT, LOGIC, GAME_ECON)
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
