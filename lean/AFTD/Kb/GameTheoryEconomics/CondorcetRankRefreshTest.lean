import AFTD.Prelude

/-!
# condorcet_rank_refresh_test

Topic: social_choice   Node: d2ce2f285c07

Provenance: helper lemma. OP-4157, IN-2587. An adaptive alternative to the fixed fold for the four-seat election problem in https://hexagonmath.org/pdf/2611.00898v1. The shared-input obstruction and shifted rank model are described in state/campaigns/condorcet_four_tools/rank_transmission.md.

A necessary test of the proposed uniform 501/1000 promotion bound on all sufficiently fine grids. Rows are conditional CDFs given a shared uniform rank X. Promote the maximum by one bin with probability clipped to the available output mass and fill the remaining bins from their residual law. Spend the excess above the target on independent uniform redraws. In order, apply this to X and three independent uniform ranks, three rounds of four conditionally independent copies, then X and three final copies. Ask if every raw promotion rate reaches the target for all sufficiently large grid sizes.
-/

def condorcet_rank_refresh_test : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N+2 ≤ n →
    let u : ℝ := 1/(n:ℝ)
    let t : ℝ := 501/1000
    let fresh := fun i : ℕ => ((i:ℝ)+1)*u
    let gate := fun (F : ℕ → ℕ → ℝ) =>
      let mass := fun x i : ℕ => F x i - if i=0 then 0 else F x (i-1)
      let d := fun i => u * ∑ x ∈ Finset.range n, mass x i
      let q := fun i => if i+1<n then u / max u (d i) else 0
      let copy := fun x i => ∑ j ∈ Finset.range i, mass x j * q j
      let used := fun i => ∑ j ∈ Finset.range i, d j * q j
      let p := used n
      let s := ∑ j ∈ Finset.range n, d j * (1 - fresh j)
      let r := if t < p then (p-t)/(p-s) else 0
      let output := fun x i : ℕ =>
        r*fresh i+(1-r)*(copy x i + (1-copy x n)*(fresh i - used i)/(1-p))
      (output,p)
    let withRoot := fun (Y : ℕ → ℕ → ℝ) x i => if x ≤ i then (Y x i)^3 else 0
    let four := fun (Y : ℕ → ℕ → ℝ) x i => (Y x i)^4
    let A := gate (withRoot fun _ => fresh)
    let B := gate (four A.1)
    let C := gate (four B.1)
    let D := gate (four C.1)
    let E := gate (withRoot D.1)
    t ≤ A.2 ∧ t ≤ B.2 ∧ t ≤ C.2 ∧ t ≤ D.2 ∧ t ≤ E.2
