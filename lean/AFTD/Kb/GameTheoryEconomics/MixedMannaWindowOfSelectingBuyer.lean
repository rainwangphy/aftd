import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfBundlePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType

/-!
# mixed_manna_window_of_selecting_buyer

Topic: fair_division   Node: d369dd55916f

Provenance: helper lemma. OP-13, IN-3183. Three-agent mixed manna price-window route. Compare arXiv:1807.10684. Experiments 86067, 86078, 86084, 86087, 86090.

Use the three-agent price square and pattern of mixed_manna_price_window, excluding the four classes of mixed_manna_price_window_of_remaining. Suppose every such residual profile admits the following choice of a buyer k and a complete allocation. Prices q are the higher of the two other bids on each item, and any item outside k's bundle goes to one of those maximizers. The allocation is EF1 in the actual utilities and meets the three corner floors. If g and c have the same owner, q(g) may increase by R ≥ 0 while q(c) decreases by R. At the resulting prices every agent's weakly preferred bundles cost at least its own bill, strictly more for strict preference. Then every original square with the prescribed pattern has a Pareto-efficient EF1 allocation above the floors.
-/

namespace MannaBuyer
open MixedManna MannaWindow Finset
variable {m : ℕ}

def residual (v : MannaCases.V m) (g c : Fin m) (A : Corners m) : Prop :=
  MannaCycle.same v ∧ cell v g c A ∧ 0 < v 2 g ∧ v 2 c < 0 ∧ pattern v A ∧
    ¬ MannaCases.good v g A ∧ ¬ MannaCases.chore v c A ∧
    ¬ MannaCases.aggregate v g c ∧ ¬ MannaCases.threshold v g c A

noncomputable def quote (q : Fin m → ℝ) (g c : Fin m) (R : ℝ) (t : Fin m) :=
  q t + (if t = g then R else 0) - (if t = c then R else 0)

def works (v : MannaCases.V m) (g c : Fin m) (A : Corners m) (k : Fin 3) : Prop :=
  ∃ (B : Fin m → Fin 3) (q : Fin m → ℝ) (R : ℝ),
    (∀ t, (∀ i, i ≠ k → v i t ≤ q t) ∧ ∃ i, i ≠ k ∧ v i t = q t) ∧
    (∀ t, B t ≠ k → v (B t) t = q t) ∧
    0 ≤ R ∧ (B g ≠ B c → R = 0) ∧
    value v (A false false) 0 0 ≤ value v B 0 0 ∧
    value v (A true true) 1 1 ≤ value v B 1 1 ∧
    value v (A true false) 2 2 ≤ value v B 2 2 ∧ fair v B ∧
    ∀ i (S : Finset (Fin m)),
      (value v B i i ≤ ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle B i, quote q g c R t) ≤ ∑ t ∈ S, quote q g c R t) ∧
      (value v B i i < ∑ t ∈ S, v i t →
        (∑ t ∈ allocation_bundle B i, quote q g c R t) < ∑ t ∈ S, quote q g c R t)

def selection : Prop :=
  ∀ (m : ℕ) (v : MannaCases.V m) (g c : Fin m) (A : Corners m),
    residual v g c A → ∃ k, works v g c A k

theorem rescue_of_works (v : MannaCases.V m) (g c : Fin m) (A : Corners m) (k : Fin 3)
    (w : works v g c A k) : rescue v A := by
  obtain ⟨B,q,R,_,_,_,_,h0,h1,h2,hf,demand⟩ := w
  refine ⟨B,hf,?_,h0,h1,h2⟩
  rintro ⟨C,weak,i,strict⟩
  have lt : (∑ j, ∑ t ∈ allocation_bundle B j, quote q g c R t) <
      ∑ j, ∑ t ∈ allocation_bundle C j, quote q g c R t :=
    sum_lt_sum (fun j _ => (demand j _).1 (weak j))
      ⟨i,mem_univ _,(demand i _).2 strict⟩
  rw [MannaBundlePrices.bill,MannaBundlePrices.bill] at lt
  exact lt_irrefl _ lt
end MannaBuyer

theorem mixed_manna_window_of_selecting_buyer (sel : MannaBuyer.selection) :
    ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaCycle.same v → MannaWindow.cell v g c A → 0 < v 2 g → v 2 c < 0 →
      MannaWindow.pattern v A → MannaWindow.rescue v A := by
  apply mixed_manna_price_window_of_remaining
  intro m v g c A hs hc pg qc pat a b u w
  obtain ⟨k,hk⟩ := sel m v g c A ⟨hs,hc,pg,qc,pat,a,b,u,w⟩
  exact MannaBuyer.rescue_of_works v g c A k hk
