import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2DistinctLanguage
import AFTD.Kb.Tcs.NPHard
import AFTD.Kb.Tcs.Nae3satFormulaCode
import AFTD.Kb.Tcs.Nae3satBoolLanguage
import AFTD.Kb.Tcs.Ks2SparseTableauCompiler
import AFTD.Kb.Tcs.BoundedWordNaturalCode
import AFTD.Kb.Tcs.Ks2TableSatIff
import AFTD.Kb.Tcs.Ks2SourceCodeTm2
import AFTD.Kb.Tcs.Ks2TileColoring
import AFTD.Kb.Tcs.Ks2DistinctOuterLanguage
import AFTD.Kb.Tcs.Ks2HardOfTableau
import AFTD.Kb.Tcs.Ks2LocalOfNp

/-!
# op2182_ks2_distinct_np_hard

Topic: np_completeness   Node: 411ac59adc61

Provenance: original. Related work: OP-2182, posed in arXiv:2611.27740, Section 4: whether the hardness bound of Theorem 1.2 (KS_2(c) NP-hard for c arbitrarily close to 1, proved there with repeated vectors; the gap form of Theorem 3.1 gives every c in (0,1)) holds when the input has no multiple copies of the same vector. Earlier work reaches c = 1/(2 sqrt 2) without repeats. Encoding choice (the paper fixes none): an input vector is given by a pair (t, w), t a rational and w a list of pairs of rationals, and stands for sqrt(t) times the vector with Gaussian-rational coordinates a_j + b_j i; this covers the paper's reduction, whose vectors are sqrt(alpha_r / q_v) times sign vectors.

OP-2182: for every real c with 0 < c < 1, the decision version KS_2(c) of the algorithmic Kadison-Singer problem restricted to inputs with pairwise distinct vectors is NP-hard. Precisely: for every real c with 0 < c and c < 1, the language ks2_distinct_language c (binary codes of valid inputs (α, v_1..v_m) in ℂ^d with pairwise distinct vectors having a signing of operator norm at most c sqrt(α)) is NPHard, i.e. every language in NP Karp-reduces to it.
-/

theorem op2182_ks2_distinct_np_hard :
    ∀ c : ℝ, 0 < c → c < 1 → NPHard (ks2_distinct_language c) := by
  intro c hc hc1
  apply ks2_hard_of_tableau
  intro Γ inst m q hq eq p T P H
  obtain ⟨f,comp,sem⟩ := ks2_sparse_tableau_compiler c hc hc1 Γ m q hq eq p T P H
  exact ⟨f,comp,fun x => (sem x).1⟩
