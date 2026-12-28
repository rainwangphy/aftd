import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowLargeGood
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowLargeChore
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_price_window_of_remaining

Topic: fair_division   Node: f8c13eac8a7a

Provenance: helper lemma. OP-13, arXiv:1807.10684. Exact reduction of mixed_manna_price_window to the residual case from IN-3133.

Use the three-agent square and failure pattern of mixed_manna_price_window. Let x,y,h be the 00 own utilities, P = v₂(g), Q = −v₂(c), and X,Y the 00 bundles of agents 0,1. Exclude profiles meeting any of the following four tests. (1) For some d at 2 in 00, v₂(d) ≤ P, x ≤ y ≤ x+v₀(d), and y ≤ h−v₂(d) ≤ y+v₀(d). In each row the positive sum outside g,d and one item of that row's choice is ≤ y. (2) For some d at 2 in 00, v₂(d) ≤ 0 and v₁(d) ≥ −Q. Put a = (x,y+v₁(d),h−v₂(d)) and L = v₂(d)−v₁(d). A common D satisfies aᵢ+L ≤ D ≤ aᵢ−v₂(d) in every row and the signed sum of negative parts outside c,d and one item of the row's choice is ≥ D. (3) Let Rᵢ be the absolute sum of bids outside g,c, meaning the sum of their magnitudes. Require R₁ < −v₁(c). If v₀(g)+v₀(c) ≤ 0 require R₀ ≤ −v₀(c) and R₂ < P, otherwise R₂ < Q. (4) For i = 0,1 bound every bundle containing c by Hᵢ in row i. Require Hᵢ ≤ vᵢ(X) or 2Hᵢ+3Lᵢ ≤ vᵢ(X)+vᵢ(Y), where Lᵢ bounds absolute bids in X and Y. Every bundle with c but without g is worth strictly less than h to agent 2. If every such profile admits a complete EF1 Pareto-efficient allocation meeting the three corner floors, then every profile of the full price window does.
-/

namespace MannaCases
open Finset MixedManna MannaWindow
variable {m : ℕ}
abbrev V (m : ℕ) := Fin 3 → Fin m → ℝ

def good (v : V m) (g : Fin m) (A : Corners m) : Prop :=
  let x := value v (A false false) 0 0
  let y := value v (A false false) 1 1
  let h := value v (A false false) 2 2
  ∃ d, A false false d = 2 ∧ v 2 d ≤ v 2 g ∧ x ≤ y ∧ y ≤ x + v 0 d ∧
    y ≤ h - v 2 d ∧ h - v 2 d ≤ y + v 0 d ∧
    ∀ i, ∃ e, (∑ t ∈ ((univ.erase g).erase d).erase e, max 0 (v i t)) ≤ y

def chore (v : V m) (c : Fin m) (A : Corners m) : Prop :=
  let x := value v (A false false) 0 0
  let y := value v (A false false) 1 1
  let h := value v (A false false) 2 2
  ∃ d D, A false false d = 2 ∧ v 2 d ≤ 0 ∧ v 2 c ≤ v 1 d ∧
    x + (v 2 d - v 1 d) ≤ D ∧ y + v 2 d ≤ D ∧ h - v 1 d ≤ D ∧
    (D + v 2 d ≤ x ∧ D + v 2 d ≤ y + v 1 d ∧ D + v 2 d ≤ h - v 2 d) ∧
    ∀ i, ∃ e, D ≤ ∑ t ∈ ((univ.erase c).erase d).erase e, min 0 (v i t)

def aggregate (v : V m) (g c : Fin m) : Prop :=
  (v 0 g + v 0 c ≤ 0 → MannaWalk.spread v g c 0 ≤ -v 0 c) ∧
  MannaWalk.spread v g c 1 < -v 1 c ∧
  MannaWalk.spread v g c 2 < if v 0 g + v 0 c ≤ 0 then v 2 g else -v 2 c

def threshold (v : V m) (g c : Fin m) (A : Corners m) : Prop :=
  ∃ H K, MannaThreshold.enough v (A false false) 0 H ∧
    MannaThreshold.enough v (A false false) 1 K ∧
    (∀ S : Finset (Fin m), c ∈ S → (∑ t ∈ S, v 0 t) ≤ H) ∧
    (∀ S : Finset (Fin m), c ∈ S → (∑ t ∈ S, v 1 t) ≤ K) ∧
    (∀ S : Finset (Fin m), c ∈ S → g ∉ S → (∑ t ∈ S, v 2 t) < value v (A false false) 2 2)

def remaining : Prop :=
  ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m),
    MannaCycle.same v → cell v g c A → 0 < v 2 g → v 2 c < 0 → pattern v A →
    ¬ good v g A → ¬ chore v c A → ¬ aggregate v g c → ¬ threshold v g c A → rescue v A
end MannaCases

theorem mixed_manna_price_window_of_remaining (rem : MannaCases.remaining) :
    ∀ (m : ℕ) (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
      MannaCycle.same v → MannaWindow.cell v g c A → 0 < v 2 g → v 2 c < 0 →
      MannaWindow.pattern v A → MannaWindow.rescue v A := by
  intro m v g c A hs hc pg qc pat
  by_cases a : MannaCases.good v g A
  · obtain ⟨d,hd,p,xy,gain,keep,bal,tail⟩ := a
    exact mixed_manna_price_window_large_good m v g c d A hc hd qc.le p _ _ _ rfl rfl rfl
      xy gain keep bal tail
  by_cases b : MannaCases.chore v c A
  · obtain ⟨d,D,hd,debt,stay,cap0,cap1,cap2,low,tail⟩ := b
    exact mixed_manna_price_window_large_chore m v g c d A hc hd pg.le _ _ _ D rfl rfl rfl
      debt stay cap0 cap1 cap2 low tail
  by_cases u : MannaCases.aggregate v g c
  · exact mixed_manna_price_window_small_residual m v g c A hc qc pat.1 u.1 u.2.1 u.2.2
  by_cases w : MannaCases.threshold v g c A
  · obtain ⟨H,K,l,r,h,k,y⟩ := w
    exact mixed_manna_price_window_small_items m v g c A hs hc pat.1 H K l r h k y
  exact rem m v g c A hs hc pg qc pat a b u w
