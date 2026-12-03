import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cut_vertex_terminal_refined_signature_arithmetic

Topic: graphs   Node: 157eb2723727

Provenance: helper lemma. Arithmetic kernel for the terminal-block and complete-bipartite reduction toward arXiv:2612.00029, Conjecture 1.

If integers a,c,d,p,g,s satisfy a,d,g nonnegative, c≥1, g≤p, s≤p, and d≤c*a, then with h=a+c(p+g), q=cg, and z=s+gd, both 2q≤h and z≤q(h−2q)+h−q.
-/

theorem cut_vertex_terminal_refined_signature_arithmetic
    (a c d p g s : ℤ) (ha : 0 ≤ a) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (hpg : g ≤ p) (hs : s ≤ p) (hda : d ≤ c*a) :
    let h := a+c*(p+g)
    let q := c*g
    let z := s+g*d
    2*q ≤ h ∧ z ≤ q*(h-2*q)+h-q := by
  dsimp only
  have hc0 : 0 ≤ c := by omega
  have hp0 : 0 ≤ p := by omega
  have hpg0 : 0 ≤ p-g := by omega
  have hdiff : 0 ≤ c*a-d := by omega
  have hgdiff : 0 ≤ g*(c*a-d) := mul_nonneg hg hdiff
  have hcp : 0 ≤ (c-1)*p := mul_nonneg (by omega) hp0
  have hquad : 0 ≤ c*c*g*(p-g) := by positivity
  have hrem : 0 ≤ p-s := by omega
  have hcg : 0 ≤ c*(p-g) := mul_nonneg hc0 hpg0
  constructor <;> nlinarith
