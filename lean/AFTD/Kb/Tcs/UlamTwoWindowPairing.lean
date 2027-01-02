import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoWindowEnergy
import AFTD.Kb.Tcs.UlamConditionalInputBudget
import AFTD.Kb.Tcs.UlamTwoWindowProjection
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_two_window_pairing

Topic: combinatorics   Node: 8f657f4376d9

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices in OP-4544, arXiv:2403.02276 Conjecture 1. See state/campaigns/ulam_anticode_conjecture/energy-3959.md and unified-3959.md.

For a two-window tie system as in ulam_two_window_energy and an output observation on each input and auxiliary letter, assume conditional single-site correlation at most |ρ|<1 within each tie. Form any nonnegative sum Vθ of tests seeing all the outputs and at most N additional full records per summand, with the summands and the exceptional sites allowed to depend on θ. For f with degrees below (j+1)h zero, under the same field size and parameter inequalities as the energy bound, the absolute averaged pairing times 2|r|(1−ρ²) is at most 4(1−ρ²) times the squared norm of f plus (1−ρ²+2(1+N)) times the averaged squared norm of Vθ.
-/

set_option maxHeartbeats 1400000
namespace UCell
open Finset UPulse ULatent
open scoped BigOperators
noncomputable section
variable {ι A Z D E B : Type} [Fintype ι] [DecidableEq ι]
  [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
  [Fintype B] [Fintype Z] [Nonempty Z]

def GapAt (e : A ≃ Z × D) (R : ι → A → E → A → E → Prop) (ρ : ℝ) : Prop :=
  ∀ z : Z, Gap (fun _ (a b : D × E) => a.1 = b.1)
    (fun i a b => R i (e.symm (z,a.1)) a.2 (e.symm (z,b.1)) b.2) ρ

lemma var_gap {X : Type} [Fintype X] [Nonempty X] {L R : ι → X → X → Prop}
    {ρ : ℝ} (gap : Gap L R ρ) (i : ι) (u v : X → ℝ)
    (hu : ∀ a b, L i a b → u a = u b) (hv : ∀ a b, R i a b → v a = v b) :
    (1-ρ^2) * (𝔼 x, (u x - 𝔼 y, u y)^2) ≤ 𝔼 x, (u x - v x)^2 := by
  let f := fun x => u x - 𝔼 y, u y
  let g := fun x => v x - 𝔼 y, v y
  have z (a : X → ℝ) : (𝔼 x, (a x - 𝔼 y, a y)) = 0 := by
    rw [expect_sub_distrib,Fintype.expect_const,sub_self]
  have corr := gap i f g (by intro a b h; unfold f; rw [hu _ _ h])
    (by intro a b h; unfold g; rw [hv _ _ h]) (z _) (z _)
  have ff : 0 ≤ 𝔼 x, f x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have gg : 0 ≤ 𝔼 x, g x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have h : 2*(𝔼 x, f x*g x) ≤ ρ^2*(𝔼 x, f x^2) + (𝔼 x, g x^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [corr,sq_nonneg (ρ^2*(𝔼 x, f x^2) - (𝔼 x, g x^2))]
  have h' : (1-ρ^2)*(𝔼 x, f x^2) ≤ 𝔼 x, (f x-g x)^2 := by
    have eq (a b : ℝ) : (a-b)^2 = a^2 - 2*(a*b) + b^2 := by ring
    simp only [eq (f _) (g _), expect_add_distrib,expect_sub_distrib,← mul_expect]
    linarith only [h]
  refine h'.trans ?_
  let c := (𝔼 y, u y) - 𝔼 y, v y
  have eq (x) : (f x-g x)^2 = (u x - v x)^2 - 2*c*(u x - v x) + c^2 := by
    unfold f g c
    ring
  simp only [eq,expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const]
  unfold c
  nlinarith only [sq_nonneg ((𝔼 y, u y) - 𝔼 y, v y)]

lemma separates_fiber (e : A ≃ Z × D) {R : ι → A → E → A → E → Prop} {ρ : ℝ}
    (gap : GapAt e R ρ) : Separates (fun _ u => (1-ρ^2)*fiberVar e u) R := by
  intro i f g hg
  rw [Fintype.expect_equiv e (fun a => 𝔼 d, (f a - g a d)^2)
    (fun x => 𝔼 d, (f (e.symm x) - g (e.symm x) d)^2) (by intro a; simp),UFans.eprod]
  unfold fiberVar
  dsimp only
  rw [mul_expect]
  refine expect_le_expect fun z _ => ?_
  have b := var_gap (gap z) i (fun a => f (e.symm (z,a.1))) (fun a => g (e.symm (z,a.1)) a.2)
    (fun a b h => by rw [show a.1 = b.1 from h]) (fun _ _ => hg _ _ _ _)
  simpa only [UFans.eprod,Fintype.expect_const] using b


variable [Field Z]

lemma paired (e : Z → A ≃ Z × D) {L R : A → ℝ} {p H r ρ : ℝ} {j h K N : ℕ}
    (w : UShift.Windows (fun θ a => (e θ a).1) L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    (hj : r^2 ≤ (j:ℝ)+1) (hK : ((j:ℝ)+1)*r^2 ≤ K)
    (Q : Z → ι → A → E → A → E → Prop) (gap : ∀ θ, GapAt (e θ) (Q θ) ρ)
    (rho : ρ^2 < 1)
    (T : Z → B → Finset ι) (G : Z → B → (ι → A) → (ι → E) → ℝ)
    (nt : ∀ θ b, (T θ b).card ≤ N) (pos : ∀ θ b x d, 0 ≤ G θ b x d)
    (exp : ∀ θ b, Exposed (Q θ) (T θ b) (G θ b))
    {f : (ι → A) → ℝ} (cf : ∀ S : Finset ι, S.card < (j+1)*h → ∀ x, UFans.Coord f S x = 0) :
    let V := fun θ x d => ∑ b, G θ b x d
    |2*r*(𝔼 θ, 𝔼 x, 𝔼 d, f x * V θ x d)| * (1-ρ^2) ≤
      4*(1-ρ^2)*(𝔼 x, f x ^ 2) + (1-ρ^2+2*(1+(N:ℝ)))*(𝔼 θ, 𝔼 x, 𝔼 d, V θ x d ^ 2) := by
  intro V
  let P := fun θ => base (V θ)
  have h₁ := energy_charge e w hk distinct ph nh large hj hK cf P
  have h₂ := energy_charge e w hk distinct ph nh large (r := -r) (by rwa [neg_sq])
    (by rwa [neg_sq]) cf P
  have dot : (𝔼 θ, 𝔼 x, 𝔼 d, f x * V θ x d) = (𝔼 θ, 𝔼 x, f x * P θ x) := by
    simp only [P,base,mul_expect]
  have ap : 0 < 1-ρ^2 := sub_pos.mpr rho
  have ab : |2*r*(𝔼 θ, 𝔼 x, f x * P θ x)| ≤
      4*(𝔼 x, f x ^ 2) + (𝔼 θ, 𝔼 x, P θ x ^ 2) + (𝔼 θ, energy (e θ) (P θ)) :=
    abs_le.mpr ⟨by linarith only [h₂],h₁⟩
  have total (θ : Z) : (1-ρ^2) * energy (e θ) (P θ) ≤
      2*(1+(N:ℝ))*(𝔼 x, 𝔼 d, V θ x d ^ 2) := by
    simpa only [ULatent.budget, ← mul_expect, ← mul_sum,energy] using
      ulam_conditional_input_budget (separates_fiber _ (gap θ)) (T θ) (G θ) (nt θ) (pos θ) (exp θ)
  have loss := expect_le_expect (s := univ) fun θ _ => total θ
  rw [← mul_expect, ← mul_expect] at loss
  have nm : (𝔼 θ, 𝔼 x, P θ x ^ 2) ≤ 𝔼 θ, 𝔼 x, 𝔼 d, V θ x d ^ 2 :=
    expect_le_expect fun θ _ => expect_le_expect fun x _ => UFans.jensen (V θ x)
  rw [dot]
  linarith only [mul_le_mul_of_nonneg_right ab ap.le,loss,mul_le_mul_of_nonneg_right nm ap.le]

end
end UCell

open scoped BigOperators

theorem ulam_two_window_pairing {ι A Z D E B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Field Z] [Fintype Z] [Fintype D] [Nonempty D]
    [Fintype E] [Nonempty E] [Fintype B] (e : Z → A ≃ Z × D) {L R : A → ℝ} {p H r ρ : ℝ} {j h K N : ℕ}
    (w : UShift.Windows (fun θ a => (e θ a).1) L R p) (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    (ph : 0 < H) (nh : (h:ℝ) ≤ H^2) (large : (K:ℝ)^3 * H ≤ p * h)
    (hj : r^2 ≤ (j:ℝ)+1) (hK : ((j:ℝ)+1)*r^2 ≤ K)
    (Q : Z → ι → A → E → A → E → Prop) (gap : ∀ θ, UCell.GapAt (e θ) (Q θ) ρ)
    (rho : ρ^2 < 1)
    (T : Z → B → Finset ι) (G : Z → B → (ι → A) → (ι → E) → ℝ)
    (nt : ∀ θ b, (T θ b).card ≤ N) (pos : ∀ θ b x d, 0 ≤ G θ b x d)
    (exp : ∀ θ b, ULatent.Exposed (Q θ) (T θ b) (G θ b))
    {f : (ι → A) → ℝ} (cf : ∀ S : Finset ι, S.card < (j+1)*h → ∀ x, UFans.Coord f S x = 0) :
    let V := fun θ x d => ∑ b, G θ b x d
    |2*r*(𝔼 θ, 𝔼 x, 𝔼 d, f x * V θ x d)| * (1-ρ^2) ≤
      4*(1-ρ^2)*(𝔼 x, f x ^ 2) + (1-ρ^2+2*(1+(N:ℝ)))*(𝔼 θ, 𝔼 x, 𝔼 d, V θ x d ^ 2) := by
  exact UCell.paired e w hk distinct ph nh large hj hK Q gap rho T G nt pos exp cf
