import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankNestedObstruction

/-!
# condorcet_rank_shifted_nested_obstruction

Topic: social_choice   Node: 00bfb879964d

Provenance: helper lemma. OP-4157, IN-2610. A smaller strict-promotion obstruction for the adaptive rank construction considered for the four-seat election question in https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/nested_anchors.md and experiments 75025 and 75031.

Consider forty bins and the clipped response with promotion by one bin, independent residual fill and redraw at .501. From uniform X generate A against X and three independent uniforms. The test of X with three independent copies of A given X passes .501. Share X and A together, and respond to those two and two independent uniforms. Then twice respond to four independent copies given the shared maximum. Each of these construction steps also passes .501. Yet the maximum of X,A and two copies of the last output is below 26 with probability less than .15. Adding the fraction of bins at least 26 still gives less than half, an upper bound on the success of any uniform final rank even allowing ties.
-/

open Finset NestRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace NestShift
def parentRow := response 40 0 (W 40) (A 40)
def trial (x i : ℕ) := if x ≤ i then cube (parentRow x i) else zero
def dist (i : ℕ) := sm (fun x => mul (W 40 x) (parentRow x i)) (i+1)
def weights := diff dist
def layer1 := amplify 40 0 weights (H 40)
def layer2 := amplify 40 0 weights layer1
def last := response 40 0 weights layer2
def testBall := sm (fun x => mul (weights x) (sq (last x 25))) 26

lemma arithmetic :
    good 40 0 (mass 40 (W 40) (A 40)) ∧
    good 40 0 (mass 40 (W 40) trial) ∧
    good 40 0 (mass 40 weights (H 40)) ∧
    good 40 0 (mass 40 weights layer1) ∧
    good 40 0 (mass 40 weights layer2) ∧
    2*40*(testBall.c+testBall.e)+40*D < 2*26*D := by decide +kernel
end NestShift

open NestShift

theorem condorcet_rank_shifted_nested_obstruction :
    let w := fun _ : ℕ => 1/(40:ℝ)
    let start := fun x i : ℕ => if x ≤ i then NestRank.fresh 40 i ^ 3 else 0
    let four := fun (T : ℕ → ℕ → ℝ) x i => T x i ^ 4
    let a := NestRank.gate 40 0 w start
    let e := NestRank.gate 40 0 w (fun x i => if x ≤ i then a.1 x i ^ 3 else 0)
    let f := fun i => ∑ x ∈ Finset.range (i+1), w x * a.1 x i
    let v := NestRank.delta f
    let h := NestRank.gate 40 0 v (fun x i => if x ≤ i then NestRank.fresh 40 i ^ 2 else 0)
    let b := NestRank.gate 40 0 v (four h.1)
    let c := NestRank.gate 40 0 v (four b.1)
    let p : ℝ := 501/1000
    p < a.2 ∧ p < e.2 ∧ p < h.2 ∧ p < b.2 ∧ p < c.2 ∧
      (∑ x ∈ Finset.range 26, v x * c.1 x 25 ^ 2) + (1-(26:ℝ)/40) < 1/2 := by
  intro w start four a e f v h b c p
  have hn : 0 < 40 := by decide
  have hd : 40 ∣ D := by decide +kernel
  have hl : 0 ≤ (1:ℕ) := by decide
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := arithmetic
  have hw : within 40 (W 40) w := fun _ _ => unit_ok 40 hn hd
  have ha : tracks 40 (A 40) start := by
    intro x _ i _
    unfold A start
    split
    · exact cubed (fresh_ok 40 hn hd i)
    exact ok_zero
  have e1 : p < a.2 ∧ tracks 40 NestShift.parentRow a.1 := step 40 0 hn hd hl hw ha h1
  have he : tracks 40 trial (fun x i => if x ≤ i then a.1 x i ^ 3 else 0) := by
    intro x hx i hi
    simp only [trial]
    split
    · exact cubed (e1.2 x hx i hi)
    exact ok_zero
  have e2 : p < e.2 := (step 40 0 hn hd hl hw he h2).1
  have hf : within 40 NestShift.dist f := by
    intro i hi
    exact sumOK _ (fun x => w x * a.1 x i) (i+1) fun x hx =>
      times (hw x (hx.trans_le hi)) (e1.2 x (hx.trans_le hi) i hi)
  have hv : within 40 weights v := fun i hi => diff_ok 40 hf i hi
  have hj : tracks 40 (H 40) (fun x i => if x ≤ i then fresh 40 i ^ 2 else 0) := by
    intro x _ i _
    simp only [H]
    split
    · exact square (fresh_ok 40 hn hd i)
    exact ok_zero
  have e3 : p < h.2 ∧ tracks 40 (response 40 0 weights (H 40)) h.1 :=
    step 40 0 hn hd hl hv hj h3
  have e4 : p < b.2 ∧ tracks 40 (response 40 0 weights layer1) b.1 :=
    step 40 0 hn hd hl hv (fourth 40 e3.2) h4
  have e5 : p < c.2 ∧ tracks 40 NestShift.last c.1 :=
    step 40 0 hn hd hl hv (fourth 40 e4.2) h5
  refine ⟨e1.1,e2,e3.1,e4.1,e5.1,?_⟩
  exact NestRank.bound 40 26 hn h6 (sumOK _ (fun x => v x * c.1 x 25^2) 26 fun x hx =>
    times (hv x (hx.trans_le (by decide : 26 ≤ 40))) (square (e5.2 x
      (hx.trans_le (by decide : 26 ≤ 40)) 25 (by decide))))
