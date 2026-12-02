import AFTD.Prelude

/-!
# two_direct_tight_three_center_path_profiles_have_colorings

Topic: graphs   Node: 9a2dfa132654

Provenance: helper lemma.

For every tight three-center adjacent-edge support profile satisfying the terminal pair bounds, explicit leaf colors give a valid singleton-center cut.
-/

open scoped Classical

def op2092ThreeCost (v red : Fin 3) (n k : ℕ) : ℕ := if v = red then n - k else k
def op2092ThreeCross (v w red : Fin 3) : ℕ := if (v = red ↔ w = red) then 0 else 1

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem two_direct_tight_three_center_path_profiles_have_colorings :
  ∀ a b c d : Fin 5,
    a.val + b.val + c.val + 2*d.val = 5 → a.val + d.val ≤ 2 → c.val + d.val ≤ 2 → b.val + d.val ≤ 4 →
    ∃ (red : Fin 3) (x y z w : Fin 5),
      x.val ≤ a.val ∧ y.val ≤ b.val ∧ z.val ≤ c.val ∧ w.val ≤ d.val ∧
      op2092ThreeCost 0 red a.val x.val + op2092ThreeCost 0 red b.val y.val + op2092ThreeCost 0 red d.val w.val + op2092ThreeCross 0 1 red ≤ 2 ∧
      op2092ThreeCost 1 red a.val x.val + op2092ThreeCost 1 red c.val z.val + op2092ThreeCost 1 red d.val w.val + op2092ThreeCross 1 0 red + op2092ThreeCross 1 2 red ≤ 2 ∧
      op2092ThreeCost 2 red b.val y.val + op2092ThreeCost 2 red c.val z.val + op2092ThreeCost 2 red d.val w.val + op2092ThreeCross 2 1 red ≤ 2 := by
  decide
