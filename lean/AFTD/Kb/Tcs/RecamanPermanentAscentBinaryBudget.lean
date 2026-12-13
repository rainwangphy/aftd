import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps

/-!
# recaman_permanent_ascent_binary_budget

Topic: combinatorics   Node: 6f9a9a79d745

Provenance: helper lemma. OP-2872, arXiv:2612.03291v1 §7. AFTD permanent-ascent decomposition.

In every finite unit-step walk, consider consecutive permanent ascending edges c and d. On each edge all preceding vertices lie at or below its source and all subsequent vertices lie at or above its target. Let n and m count descents before c and d leaving their respective source heights. Let W and D count witnessed rises and descents strictly after c and through d inclusive. The boundary condition asserts (m+1) times 2 to the power W is at most (n+1) times 2 to the power D.
-/

namespace RecamanCutProduct
open Classical

def permanent {N : Nat} (u : Fin (N+1) → Int) (c : Fin N) : Prop :=
  u c.succ = u c.castSucc+1 ∧ (∀ i ≤ c.castSucc, u i ≤ u c.castSucc) ∧
    ∀ i, c.succ ≤ i → u c.succ ≤ u i

noncomputable def through {N : Nat} (set : Finset (Fin N)) (c : Fin N) : Nat :=
  (set.filter (fun t => t ≤ c)).card
noncomputable def roof {N : Nat} (u : Fin (N+1) → Int) (c : Fin N) : Nat :=
  ((finite_walk_down_steps u).filter (fun t => t < c ∧ u t.castSucc=u c.castSucc)).card

def rule {N : Nat} (u : Fin (N+1) → Int) (c d : Fin N) : Prop :=
  (roof u d+1)*2^(through (finite_walk_witnessed_up_steps u) d-through (finite_walk_witnessed_up_steps u) c) ≤
  (roof u c+1)*2^(through (finite_walk_down_steps u) d-through (finite_walk_down_steps u) c)
end RecamanCutProduct

def recaman_permanent_ascent_binary_budget : Prop := ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u → ∀ (c d : Fin N),
    RecamanCutProduct.permanent u c → RecamanCutProduct.permanent u d → c < d →
    (∀ k, c < k → k < d → ¬RecamanCutProduct.permanent u k) → RecamanCutProduct.rule u c d
