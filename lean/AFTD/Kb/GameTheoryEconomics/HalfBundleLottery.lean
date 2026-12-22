import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_lottery

Topic: fair_division   Node: d2cb09a0f2f9

Provenance: original. Related work: OP-4146, proposed here. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on success relative to the AnyPrice share.

For n agents and m items, a half-bundle lottery at real rate c for values v and prescribed bundle masses p consists of a finite outcome type Ω with a probability mass q, requests B and allocations A in every outcome. Each agent gets a subset of its request and different agents get disjoint subsets. For every agent i and bundle S, the mass where i requests S is p(i,S), and the mass where i requests S and twice the value of its allocation is at least v(i,S) is at least c times p(i,S).
-/

def half_bundle_lottery {n m : ℕ} (v p : Fin n → Finset (Fin m) → ℝ) (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (B A : Ω → Fin n → Finset (Fin m)),
    q ∈ Lottery ℝ Ω ∧
    (∀ ω i, A ω i ⊆ B ω i) ∧
    (∀ ω i j, i ≠ j → Disjoint (A ω i) (A ω j)) ∧
    ∀ i S, (∑ ω, if B ω i = S then q ω else 0) = p i S ∧
      c * p i S ≤ ∑ ω, if B ω i = S ∧ v i S ≤ 2 * v i (A ω i) then q ω else 0
