import AFTD.Prelude
import AFTD.Kb.Tcs.UlamErasedCellModel
import AFTD.Kb.Tcs.UlamTwoWindowSmoothing
import AFTD.Kb.Tcs.UlamPositivePriorityWalk
import AFTD.Kb.Tcs.UlamBoundedPriorityRepair
import AFTD.Kb.Tcs.UlamLocalResamplingWalk
import AFTD.Kb.Tcs.UlamLocalResamplingGenerator
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamTieAndCellComparison
import AFTD.Kb.Tcs.UlamMarkedScoreBound
import AFTD.Kb.Tcs.UlamTwoWindowPairing
import AFTD.Kb.Tcs.UlamConditionalInputBudget
import AFTD.Kb.Tcs.UlamTwoWindowProjection
import AFTD.Kb.Tcs.UlamSharedPhaseErasure
import AFTD.Kb.Tcs.UlamPriorityDerivativeFourth

/-!
# ulam_shared_phase_walk

Topic: combinatorics   Node: 7939f2a4433a

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/guide-3959.md, erase-3959.md and energy-3959.md.

For k>0 and c>0 there is a required window count, then for each l>0 a lower bound κ>0. Given a positive minimum mass of two windows and a conditional gap parameter ρ≥0 with (l+2)ρ≤l+1, there are a characteristic cutoff, degree r and walk time N. For any positive load tolerance as a function of the mark threshold there are δ,M>0. Every ensemble of [0,1] input tests with low-degree influences through r at most δ admits a common mark band and stationary resampling walks of expected movement at most M with the stipulated load. They work for all finite shared-phase models UPanel.Valid with the specified parameters and sufficient windows over the fixed field above cutoff. If the ensemble mean of the product of the input and output means is at least c, the mean joint pairing of the walked input with the output is at least κ.
-/

set_option maxHeartbeats 2400000

namespace UPanel
open Finset UFans UFilter UTwin UPulse
open scoped BigOperators
noncomputable section
variable {ι A Z D E J Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Field Z] [Fintype Z] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
  [Fintype J] [Fintype Ω] [Nonempty Ω]

def Smoothed (K : ℕ) (s ρ p₀ κ : ℝ) : Prop :=
  ∀ {ι A Z D E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [Field Z] [Fintype Z] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
    (e : Z → A ≃ Z × D) {L R : A → ℝ} {p : ℝ}, p₀ ≤ p →
    UShift.Windows (fun θ a => (e θ a).1) L R p →
    (∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k) →
    ∀ Q : Z → ι → A → E → A → E → Prop, (∀ θ, UCell.GapAt (e θ) (Q θ) ρ) →
    ∀ (f : (ι → A) → ℝ) (g : Z → (ι → A) → (ι → E) → ℝ),
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ θ x u, 0 ≤ g θ x u ∧ g θ x u ≤ 1) →
    (∀ θ, ULatent.Exposed (Q θ) ∅ (g θ)) →
    (𝔼 θ, 𝔼 x, 𝔼 u, UPulse.smooth s f x * g θ x u) ≤
      (𝔼 θ, 𝔼 x, 𝔼 u, f x * g θ x u) + κ

variable {k l K : ℕ} {p₀ ρ κ ζ s c : ℝ}

lemma lower (F : Ω → Panel ι A Z D E) (h : ∀ o, Valid (F o) J p₀ ρ k)
    (f v : Ω → (ι → A) → ℝ)
    (hv : ∀ o x, 0 ≤ v o x ∧ v o x ≤ 1)
    (hp : 0 ≤ s) (hs : s < 1) (hz : 0 < ζ) (size : 1 ≤ Fintype.card J * ζ^2)
    (rp : 0 ≤ ρ) (rb : ((l:ℝ)+2)*ρ ≤ l+1)
    (sm : Smoothed K s ρ p₀ κ)
    (dist : ∀ j m : ℕ, j < K^2 → m < K^2 → j ≠ m → (j:Z) ≠ m)
    (mean : c ≤ 𝔼 o, (𝔼 x, f o x) * outMean (F o))
    (ok : Success k l c ζ κ s (copy (Z := Z) f) (copy v)) :
    κ ≤ (𝔼 o, jointMean (F o) (v o)) := by
  let w (o : Ω) := UPulse.smooth s (v o)
  have hw : ∀ o x, 0 ≤ w o x ∧ w o x ≤ 1 :=
    fun o => UPulse.smooth_range hp hs.le (hv o)
  obtain ⟨cp,fit,unit,_,law,erase⟩ := ulam_erased_cell_model hz size F h rp rb w hw
  have med : c ≤ means (copy f) (observed F) := by rw [means_eq]; exact mean
  have damp :
      joint (channel F) (copy w) (observed F) ≤ joint (channel F) (copy v) (observed F) + κ := by
    rw [law,joint_eq, ← Fintype.expect_const (ι := Ω) κ, ← expect_add_distrib]
    refine expect_le_expect fun o _ => ?_
    obtain ⟨p,g,x,⟨L,R,u,hu,win⟩,_⟩ := h o
    exact sm (F o).e hu win dist (F o).Q g (v o) (F o).g (hv o) p x
  rw [← joint_eq]
  exact ok (channel F) (observed F) cp fit unit med erase damp

def Works [DecidableEq A] (Z : Type) [Field Z] [Fintype Z]
    (r N j₀ k : ℕ) (c p₀ ρ κ δ M : ℝ) (want : ℝ → ℝ)
    (f : Ω → (ι → A) → ℝ) : Prop :=
  ∃ (d e t b : ℝ) (n : ℕ), δ ≤ e ∧ 0 ≤ d ∧ d < e ∧ 0 < t ∧ t ≤ want e ∧
    0 ≤ b ∧ 2*b*(active ι r).card ≤ 1 ∧ (n:ℝ)*b = N ∧
    let B := active ι r
    let a := fun o => mark r (f o) d e
    let G := fun o => walk B (a o) b (f o) n
    (∀ o, Local B (a o) ∧ Load B (a o) r (t^2) ∧
      e * (∑ T ∈ B, 𝔼 x, a o T x) ≤ 2^r ∧ moved B (a o) b n ≤ M) ∧
    ∀ {D E J : Type} [Fintype D] [Nonempty D] [Fintype E] [Nonempty E] [Fintype J],
    j₀ ≤ Fintype.card J → ∀ F : Ω → Panel ι A Z D E,
      (∀ o, Valid (F o) J p₀ ρ k) →
      c ≤ (𝔼 o, (𝔼 x, f o x) * outMean (F o)) →
      κ ≤ (𝔼 o, jointMean (F o) (G o))

end
end UPanel
open scoped BigOperators
open Finset UFilter UPulse

theorem ulam_shared_phase_walk (k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∃ j₀ : ℕ, ∀ l : ℕ, 0 < l →
    ∃ κ : ℝ, 0 < κ ∧ ∀ p₀ ρ : ℝ, 0 < p₀ → 0 ≤ ρ → ((l:ℝ)+2)*ρ ≤ l+1 →
    ∃ K r N : ℕ, 0 < K ∧
    ∀ want : ℝ → ℝ, (∀ e, 0 < e → 0 < want e) →
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ {ι A Z Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      [DecidableEq A] [Field Z] [Fintype Z] [Fintype Ω] [Nonempty Ω],
      (∀ j m : ℕ, j < K^2 → m < K^2 → j ≠ m → (j:Z) ≠ m) →
      ∀ f : Ω → (ι → A) → ℝ, (∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) →
      (∀ o i, UPulse.infLow r (f o) i ≤ δ) →
      UPanel.Works Z r N j₀ k c p₀ ρ κ δ M want f := by
  obtain ⟨ζ,zp,steps⟩ := ulam_positive_priority_walk k hk hc
  obtain ⟨j₀,jp⟩ := exists_nat_gt (1/ζ^2)
  refine ⟨j₀,?_⟩
  intro l hl
  obtain ⟨κ,kp,go⟩ := steps l hl
  refine ⟨κ,kp,?_⟩
  intro p₀ ρ pp rp rb
  have hr : ρ < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (l:ℝ)+2)
    linarith
  have hr' : ρ^2 < 1 := by nlinarith
  obtain ⟨K,s,hK,hp,hs,sm⟩ := ulam_two_window_smoothing pp hr' kp
  obtain ⟨r,N,select⟩ := go s hp hs
  refine ⟨K,r,N,hK,?_⟩
  intro want hw
  obtain ⟨δ,M,dp,mp,prep⟩ := select want hw
  refine ⟨δ,M,dp,mp,?_⟩
  intro ι A Z Ω _ _ _ _ _ _ _ _ _ dist f hf hi
  obtain ⟨d,e,t,b,n,de,d0,lt,tp,tw,b0,bq,time,prop,success⟩ :=
    prep (UPanel.copy (Z := Z) f) (fun o => hf o.1) (fun o => hi o.1)
  let B := UFilter.active ι r
  let a := fun o => UFilter.mark r (f o) d e
  let G := fun o => UFilter.walk B (a o) b (f o) n
  refine ⟨d,e,t,b,n,de,d0,lt,tp,tw,b0,bq,time,fun o => prop (o,0),?_⟩
  intro D E J _ _ _ _ _ hj F h mean
  have size : 1 ≤ Fintype.card J * ζ^2 := by
    refine (div_le_iff₀ (by positivity)).mp (jp.le.trans ?_)
    exact Nat.cast_le.mpr hj
  have hv : ∀ o x, 0 ≤ G o x ∧ G o x ≤ 1 :=
    fun o => UFilter.walk_range (prop (o,0)).1 b0 bq (hf o) n
  exact UPanel.lower F h f G hv hp hs zp size rp rb sm dist mean success
