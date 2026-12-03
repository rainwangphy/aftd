import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cut_vertex_terminal_strong_signature_arithmetic

Topic: graphs   Node: 772186433c9e

Provenance: helper lemma. Arithmetic for terminal-block moves toward arXiv:2612.00029, Conjecture 1.

A stronger terminal-block target-only bound s≤g(p−g)+1 propagates through an exterior rooted graph, under the product bound d≤c*a.
-/

theorem cut_vertex_terminal_strong_signature_arithmetic
    (a c d p g s : ℤ) (ha : 0 ≤ a) (hc : 1 ≤ c)
    (hg : 0 ≤ g) (hpg : g ≤ p) (hs : s ≤ g*(p-g)+1)
    (hda : d ≤ c*a) :
    let h := a+c*(p+g)
    let q := c*g
    let z := s+g*d
    2*q ≤ h ∧ z ≤ q*(h-2*q)+1 := by
  dsimp only
  have hc0 : 0 ≤ c := by omega
  have hp0 : 0 ≤ p-g := by omega
  have hdiff : 0 ≤ c*a-d := by omega
  have hgdiff : 0 ≤ g*(c*a-d) := mul_nonneg hg hdiff
  have hcp : 0 ≤ c*(p-g) := mul_nonneg hc0 hp0
  have hc2 : 0 ≤ c*c-1 := by nlinarith
  have hquad : 0 ≤ (c*c-1)*g*(p-g) := by positivity
  constructor <;> nlinarith
