import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.StraightLine
import AFTD.Kb.Tcs.PointsInGeneralPosition

/-!
# planar_necklace_attainable

Topic: fair_division   Node: a6221c5f79aa

Provenance: helper lemma. step towards planar_necklace_two_lines_exact_three_agent_quota_region

Quotas (u, v) are universally attainable with at most two straight lines for r reds and b blues if every disjoint pair of finite point sets R, B in the plane with |R| = r, |B| = b in general position admits at most two lines avoiding all points of R ∪ B and an owner map from the four sign patterns to the three agents such that each agent receives at least u red points and at least v blue points.
-/

/-- Quotas (u, v) are universally attainable for r reds and b blues by at most two point-avoiding lines plus a sign-pattern owner map. -/
def planar_necklace_attainable : ℕ → ℕ → ℕ → ℕ → Prop := fun (r b u v : ℕ) =>
  ∀ (R B : Finset (ℝ × ℝ)) (hdisj : Disjoint R B) (hr_card : R.card = r) (hb_card : B.card = b)
    (hgp : points_in_general_position (R ∪ B : Set (ℝ × ℝ))),
    ∃ (m : ℕ) (_ : m ≤ 2) (L : Fin m → StraightLine) (owner : (Fin m → Bool) → Fin 3),
      (∀ p ∈ R ∪ B, ∀ j : Fin m, (L j).cut p ≠ 0) ∧
      ∀ i : Fin 3,
        u ≤ (R.filter (fun p => owner (fun j => 0 < (L j).cut p) = i)).card ∧
        v ≤ (B.filter (fun p => owner (fun j => 0 < (L j).cut p) = i)).card
