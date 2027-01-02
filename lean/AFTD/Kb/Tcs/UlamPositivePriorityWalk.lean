import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTieAndCellComparison
import AFTD.Kb.Tcs.UlamBoundedPriorityRepair
import AFTD.Kb.Tcs.UlamSparsePriorityPreparation
import AFTD.Kb.Tcs.UlamMarkedScoreBound
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_positive_priority_walk

Topic: combinatorics   Node: 0a194b88f881

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices in OP-4544, arXiv:2403.02276 Conjecture 1. See state/campaigns/ulam_anticode_conjecture/unified-3959.md, resampling.md and the two applications in priority.md.

Given a positive average product of means c and first gap parameter k≥1 choose ζ>0. For every second gap parameter l≥1 there is κ>0. For any retention 0≤s<1 one can then fix the cutoff and walk time of ulam_bounded_priority_repair before prescribing the local load tolerance as a function of the upper threshold. For every ensemble satisfying the resulting low-influence condition there is a common band with the stated load and movement bounds. Its unsmoothed walk output has joint pairing at least κ against every unit interval test in a two-stage coupling of ulam_tie_and_cell_comparison if the product of means averages at least c and two comparisons hold. On the smoothed walk the noisy pairing is at most the conditional means pairing plus ζ, and the true joint pairing is at most the unsmoothed joint pairing plus κ.
-/

set_option maxHeartbeats 1600000
namespace UTwin
open Finset UPulse UFilter
open scoped BigOperators
noncomputable section

variable {ι A Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype Ω] [Nonempty Ω]

/-- Quantitative comparison required of the paired priority model.
The walk uses only the ordinary input and the section index. -/
def Success (k l : ℕ) (c ζ κ s : ℝ) (F G : Ω → (ι → A) → ℝ) : Prop :=
  let H := fun o => smooth s (G o)
  ∀ {Z D E : Type} [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
    [Fintype Z] [Nonempty Z] (C : Coupling ι A Ω Z D E) (g : Ω → Z → (ι → E) → ℝ),
    Correct C → Fits C H g k l → (∀ o z y, 0 ≤ g o z y ∧ g o z y ≤ 1) →
    c ≤ means F g → noisyPair C H g ≤ tiePair C H g + ζ →
    joint C H g ≤ joint C G g + κ → κ ≤ joint C G g

def Ready [DecidableEq A] (r N k l : ℕ) (c ζ κ s δ M : ℝ)
    (want : ℝ → ℝ) (F : Ω → (ι → A) → ℝ) : Prop :=
  ∃ (d e t b : ℝ) (n : ℕ), δ ≤ e ∧ 0 ≤ d ∧ d < e ∧ 0 < t ∧ t ≤ want e ∧
    0 ≤ b ∧ 2*b*(active ι r).card ≤ 1 ∧ (n:ℝ)*b = N ∧
    let B := active ι r
    let a := fun o => mark r (F o) d e
    let G := fun o => walk B (a o) b (F o) n
    (∀ o, Local B (a o) ∧ Load B (a o) r (t^2) ∧
      e * (∑ T ∈ B, 𝔼 x, a o T x) ≤ 2^r ∧ moved B (a o) b n ≤ M) ∧
    Success k l c ζ κ s F G

lemma ready (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ l : ℕ, 0 < l →
      ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℝ, 0 ≤ s → s < 1 →
      ∃ r N : ℕ, ∀ want : ℝ → ℝ, (∀ e, 0 < e → 0 < want e) →
      ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ∀ {ι A Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
        [DecidableEq A] [Fintype Ω] [Nonempty Ω] (F : Ω → (ι → A) → ℝ),
        (∀ o x, 0 ≤ F o x ∧ F o x ≤ 1) → (∀ o i, infLow r (F o) i ≤ δ) →
        Ready r N k l c ζ κ s δ M want F := by
  let ζ := c^(k+2)/4
  have zp : 0 < ζ := by unfold ζ; positivity
  refine ⟨ζ,zp,?_⟩
  intro l hl
  let κ := (2*ζ)^(l+2)/3
  have kp : 0 < κ := by unfold κ; positivity
  refine ⟨κ,kp,?_⟩
  intro s hs hs'
  obtain ⟨ε,ep,compare⟩ := ulam_tie_and_cell_comparison k l hk hl zp kp
  obtain ⟨r,N,h⟩ := ulam_bounded_priority_repair hs hs' ep
  refine ⟨r,N,?_⟩
  intro want hp
  obtain ⟨δ,M,dp,mp,hf⟩ := h want hp
  refine ⟨δ,M,dp,mp,?_⟩
  intro ι A Ω _ _ _ _ _ _ _ F hr hi
  obtain ⟨d,e,t,b,n,de,d0,lt,tp,tw,b0,bq,time,_,prop,m,hm,md,small⟩ := hf F hr hi
  let B := active ι r
  let a := fun o => mark r (F o) d e
  let G := fun o => walk B (a o) b (F o) n
  let H := fun o => smooth s (G o)
  refine ⟨d,e,t,b,n,de,d0,lt,tp,tw,b0,bq,time,?_,?_⟩
  · intro o
    obtain ⟨loc,load,z,q,_⟩ := prop o
    exact ⟨loc,load,z,q⟩
  intro Z D E _ _ _ _ _ _ C g hcpl fit hg mean err₀ err₁
  have hmean (o) : (𝔼 x, H o x) = 𝔼 x, F o x := (prop o).2.2.2.2.1
  have hunit : ∀ o x, 0 ≤ H o x ∧ H o x ≤ 1 := fun o => (prop o).2.2.2.2.2
  obtain ⟨a₀,a₁⟩ := compare C H g m hcpl fit hunit hg hm md small
  have h₀ : c ≤ means H g := by simpa only [means,hmean] using mean
  have h₁ : 2*ζ ≤ tiePair C H g := by
    have p := pow_le_pow_left₀ hc.le h₀ (k+2)
    have zz : 4*ζ = c^(k+2) := by unfold ζ; ring
    change noisyPair C H g ≤ tiePair C H g + ζ at err₀
    linarith only [p,a₀,zz,err₀]
  have q := pow_le_pow_left₀ (by positivity) h₁ (l+2)
  have zz : 3*κ = (2*ζ)^(l+2) := by unfold κ; ring
  change joint C H g ≤ joint C G g + κ at err₁
  change κ ≤ joint C G g
  linarith only [q,a₁,zz,err₁]

end
end UTwin

theorem ulam_positive_priority_walk (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ l : ℕ, 0 < l →
      ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℝ, 0 ≤ s → s < 1 →
      ∃ r N : ℕ, ∀ want : ℝ → ℝ, (∀ e, 0 < e → 0 < want e) →
      ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ∀ {ι A Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
        [DecidableEq A] [Fintype Ω] [Nonempty Ω] (F : Ω → (ι → A) → ℝ),
        (∀ o x, 0 ≤ F o x ∧ F o x ≤ 1) → (∀ o i, UPulse.infLow r (F o) i ≤ δ) →
        UTwin.Ready r N k l c ζ κ s δ M want F := by
  exact UTwin.ready k hk hc
