import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateRules
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCutoff
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor

/-!
# condorcet_clock_private_drift_of_prices

Topic: social_choice   Node: 3c7058a6fd10

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

If tangent prices exist for every time parameter in [1/5,1), the private drift inequality holds at every observation of four admissible clock histories, including the initial one.
-/

set_option maxHeartbeats 2500000

theorem condorcet_clock_private_drift_of_prices
    (early : ∀ q : ℝ, 1/5 ≤ q → q < 1 → ClockTangent.prices q)
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let B := (1-ClockReserve.target)^4
    let p := max ((ClockReserve.target-249/1000*B)/W) ((ClockReserve.target-B)/(W-B))
    let L := ClockReserve.fast h x z k
    let w := p*L
    let y := 1-w-ClockReserve.allowed w
    let J := 4*((1-w)^2+(1-w)*y+y^2)-56/25
    let K := (1-w)^2+2*(1-w)*y+3*y^2
    let P := fun i => x i 1*x i 2*x i 3
    let Q := fun i => z i 1*z i 2*z i 3
    let E := P k-Q k
    let input := fun i : Fin 4 =>
      ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    let T := fun i => P i-ClockPrivate.I (input 1) (input 2) (input 3) i
    let I := ClockPrivate.total h k (input 1) (input 2) (input 3)
    let M := ∑ j ∈ Finset.range k, h*z j 0*(T j-Q j)
    let r := (x k 0-z k 0)/x k 0
    0 ≤ K*(ClockReserve.allowed w/p-E)+J*(L-I-M/x k 0) +
      r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k) := by
  have h1 : h < 1 := by linarith
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · apply condorcet_clock_private_cutoff h pos small n 0 kn x z start bounds inactive nextTick
    all_goals norm_num [ClockReserve.fast]
  have z₀ : 0 < 1-(1-h)^k :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr h1.le) (by linarith) hk.ne')
  have z₁ : 1-(1-h)^k < 1 := sub_lt_self _ (pow_pos (sub_pos.mpr h1) _)
  obtain ⟨q,l,u,eq⟩ := ClockEcho.present _ z₀.le z₁.le
  have ql : 0 < q := by
    rcases l.eq_or_lt with rfl|p
    · unfold ClockEcho.dg at eq
      linarith
    exact p
  have dp : 0 < ClockEcho.dg q := by unfold ClockEcho.dg; positivity
  have qt : q < 1 := by linarith only [eq,mul_pos z₀ dp]
  have e : ClockEcho.elapsed q = 1-(1-h)^k := (div_eq_iff dp.ne').mpr eq.symm
  rcases le_total q (1/5) with lo|hi
  · exact condorcet_clock_five_reduction condorcet_clock_late_rules h pos small n k kn q ql lo e x z start bounds inactive nextTick
  · exact condorcet_clock_tangent_reduction q hi qt (early q hi qt) h pos small n k kn e x z start bounds inactive nextTick
