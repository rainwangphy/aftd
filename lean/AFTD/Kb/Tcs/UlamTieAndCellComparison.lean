import AFTD.Prelude
import AFTD.Kb.Tcs.UlamVertexCostPair
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamTraceFourth

/-!
# ulam_tie_and_cell_comparison

Topic: combinatorics   Node: 4719b3ff104a

Provenance: helper lemma. IN-3959, for ulam_three_regular_slices in OP-4544, arXiv:2403.02276 Conjecture 1. See state/campaigns/ulam_anticode_conjecture/unified-3959.md and priority.md. Uses the one-sided comparison in ulam_vertex_cost_pair.

Consider a finite ensemble of pairs of unit interval tests on uniform products. A first coupling observes an input and a noisy tie, with single-coordinate correlation at most 1−1/(k+2). The second coupling fixes a true tie and observes the input and output conditionally with bound 1−1/(l+2). The input marginals agree after averaging, the tie marginals agree, and hidden coordinate updates affect only the corresponding input coordinate. Let a unit interval cost bound each input change from averaging a coordinate out. Given positive errors ε,η and positive integers k,l, sufficiently small ensemble mean cost ensures two bounds. The average product of means to power k+2 is at most the noisy pairing plus ε. The average product of the conditional means to power l+2 is at most the true joint pairing plus η.
-/

set_option maxHeartbeats 1400000
namespace UTwin
open Finset UPulse Filter Topology
open scoped BigOperators
noncomputable section

/-- Two observations of the same product with a uniform single-site correlation bound. -/
def Admissible {ι D : Type} [Fintype D] [Nonempty D] [DecidableEq ι]
    (k : ℕ) (f g : (ι → D) → ℝ) : Prop :=
  ∃ (L R : ι → D → D → Prop) (ρ : ℝ), Gap L R ρ ∧ 0 ≤ ρ ∧
    ((k:ℝ)+2)*ρ ≤ k+1 ∧ Live L f ∧ Live R g

lemma power_mean {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ)
    (ha : ∀ x, 0 ≤ a x) (n : ℕ) : (𝔼 x, a x)^n ≤ 𝔼 x, (a x)^n := by
  have h := (convexOn_pow n).map_centerMass_le (t := univ) (p := a)
    (w := fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
    (by simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]; positivity)
    (fun x _ => ha x)
  simpa only [centerMass, sum_const,card_univ,nsmul_eq_mul,mul_one,one_smul,one_mul,
    Function.comp_apply,smul_eq_mul, Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using h

lemma small_t {B ε : ℝ} (bp : 0 < B) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ B * (1 - Real.log t) * (t+t) ≤ ε := by
  have l := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  simp only [Real.rpow_one] at l
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have cv : Tendsto (fun t => 2*B*(t-Real.log t*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.sub l).const_mul (2*B)
  obtain ⟨t,ht,ht',ht''⟩ := (eventually_mem_nhdsWithin.and
    ((h.eventually (gt_mem_nhds zero_lt_one)).and (cv.eventually (gt_mem_nhds he)))).exists
  change 2*B*(t-Real.log t*t) < ε at ht''
  exact ⟨t,ht,le_of_lt ht',by linarith only [ht'']⟩

lemma ensemble (k : ℕ) (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι Ω D : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
      [Fintype D] [Nonempty D] (f g m : Ω → (ι → D) → ℝ),
      (∀ o, Admissible k (f o) (g o)) →
      (∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) → (∀ o x, 0 ≤ g o x ∧ g o x ≤ 1) →
      (∀ o x, 0 ≤ m o x ∧ m o x ≤ 1) →
      (∀ o x i a, |f o x - f o (Function.update x i a)| ≤ m o x + m o (Function.update x i a)) →
      (𝔼 o, 𝔼 x, m o x) ≤ δ →
      (𝔼 o, (𝔼 x, f o x) * (𝔼 x, g o x)) ^ (k+2) ≤ (𝔼 o, 𝔼 x, f o x * g o x) + ε := by
  obtain ⟨B,bp,bound⟩ := ulam_vertex_cost_pair k hk
  obtain ⟨t,tp,tq,te⟩ := small_t bp he
  refine ⟨t,tp,?_⟩
  intro ι Ω D _ _ _ _ _ _ f g m gap hf hg hm hd hδ
  refine (power_mean _ (fun o => mul_nonneg (expect_nonneg fun x _ => (hf o x).1)
    (expect_nonneg fun x _ => (hg o x).1)) (k+2)).trans ?_
  have h (o : Ω) : ((𝔼 x, f o x) * (𝔼 x, g o x))^(k+2) ≤
      (𝔼 x, f o x * g o x) + B*(1-Real.log t)*(t+𝔼 x, m o x) := by
    obtain ⟨L,R,ρ,hh,hp,hq,lf,rg⟩ := gap o
    exact bound hh hp hq lf rg (hf o) (hg o) (hm o) (hd o) tp tq
  refine (expect_le_expect fun o _ => h o).trans ?_
  rw [expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  have hh : 0 ≤ 1-Real.log t := by linarith [Real.log_le_sub_one_of_pos tp]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ)
    (mul_nonneg bp.le hh)).trans te)


variable {ι A D E Ω Z : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype D] [Nonempty D] [Fintype E] [Nonempty E] [Fintype Ω] [Nonempty Ω]
  [Fintype Z] [Nonempty Z]

def Site (P : (ι → D) → ι → A) : Prop :=
  ∀ x i a, ∃ b, P (Function.update x i a) = Function.update (P x) i b

lemma pull (P : (ι → D) → ι → A) (h : Site P) (f m : (ι → A) → ℝ)
    (cost : ∀ x i, |f x - 𝔼 a, f (Function.update x i a)| ≤ m x)
    (x : ι → D) (i : ι) (a : D) :
    |f (P x) - f (P (Function.update x i a))| ≤ m (P x) + m (P (Function.update x i a)) := by
  obtain ⟨b,hb⟩ := h x i a
  rw [hb]
  have hy := cost (Function.update (P x) i b) i
  simp only [Function.update_idem] at hy
  rw [abs_sub_comm] at hy
  exact (abs_sub_le _ _ _).trans (add_le_add (cost _ _) hy)

/-- First observe a noisy version of a common variable. Next fix its true value
and use the conditional channel. All laws use finite uniform records. -/
structure Coupling (ι A Ω Z D E : Type) where
  sample : Ω → (ι → D) → ι → A
  noisy : Ω → (ι → D) → Z
  exactInput : Ω → Z → (ι → E) → ι → A

variable (C : Coupling ι A Ω Z D E)

def Correct : Prop :=
  (∀ o, Site (C.sample o)) ∧ (∀ o z, Site (C.exactInput o z)) ∧
  (∀ o (a : (ι → A) → ℝ), (𝔼 x, a (C.sample o x)) = 𝔼 y, a y) ∧
  (∀ o (a : Z → ℝ), (𝔼 x, a (C.noisy o x)) = 𝔼 z, a z) ∧
  ∀ o (a : (ι → A) → ℝ), (𝔼 z, 𝔼 y, a (C.exactInput o z y)) = 𝔼 x, a x

variable (f : Ω → (ι → A) → ℝ) (g : Ω → Z → (ι → E) → ℝ)

def means : ℝ := 𝔼 o, (𝔼 x, f o x) * (𝔼 z, 𝔼 y, g o z y)

def noisyPair : ℝ :=
  𝔼 o, 𝔼 x, f o (C.sample o x) * (𝔼 y, g o (C.noisy o x) y)

def tiePair : ℝ :=
  𝔼 o, 𝔼 z, (𝔼 y, f o (C.exactInput o z y)) * (𝔼 y, g o z y)

def joint : ℝ :=
  𝔼 o, 𝔼 z, 𝔼 y, f o (C.exactInput o z y) * g o z y

def Fits (k l : ℕ) : Prop :=
  (∀ o, Admissible k (fun x => f o (C.sample o x))
    (fun x => 𝔼 y, g o (C.noisy o x) y)) ∧
  (∀ o z, Admissible l (fun y => f o (C.exactInput o z y)) (g o z))


lemma integrate (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    {ε η : ℝ} (he : 0 < ε) (ha : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι A Ω Z D E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      [Fintype D] [Nonempty D] [Fintype E] [Nonempty E] [Fintype Ω] [Nonempty Ω]
      [Fintype Z] [Nonempty Z] (C : Coupling ι A Ω Z D E)
      (f : Ω → (ι → A) → ℝ) (g : Ω → Z → (ι → E) → ℝ) (m : Ω → (ι → A) → ℝ),
      Correct C → Fits C f g k l →
      (∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) → (∀ o z y, 0 ≤ g o z y ∧ g o z y ≤ 1) →
      (∀ o x, 0 ≤ m o x ∧ m o x ≤ 1) →
      (∀ o x i, |f o x - 𝔼 a, f o (Function.update x i a)| ≤ m o x) →
      (𝔼 o, 𝔼 x, m o x) ≤ δ →
      means f g ^ (k+2) ≤ noisyPair C f g + ε ∧ tiePair C f g ^ (l+2) ≤ joint C f g + η := by
  obtain ⟨s,sp,first⟩ := ensemble k hk he
  obtain ⟨t,tp,second⟩ := ensemble l hl ha
  refine ⟨min s t,lt_min sp tp,?_⟩
  intro ι A Ω Z D E _ _ _ _ _ _ _ _ _ _ _ _ C f g m hc fit hf hg hm cost budget
  obtain ⟨local₁,local₂,marg₁,marg₂,marg₃⟩ := hc
  constructor
  · have bound (o z) : 0 ≤ (𝔼 y, g o z y) ∧ (𝔼 y, g o z y) ≤ 1 :=
      ⟨expect_nonneg fun y _ => (hg o z y).1,expect_le univ_nonempty fun y _ => (hg o z y).2⟩
    have e := first (fun o x => f o (C.sample o x)) (fun o x => 𝔼 y, g o (C.noisy o x) y)
      (fun o x => m o (C.sample o x)) fit.1 (fun o x => hf o _) (fun o x => bound o _)
      (fun o x => hm o _) (fun o => pull _ (local₁ o) _ _ (cost o))
      (by simpa only [marg₁] using budget.trans (min_le_left s t))
    have eq (o) := marg₂ o (fun z => 𝔼 y, g o z y)
    simpa only [means,noisyPair,eq,marg₁] using e
  have h (r : Ω × Z) := local₂ r.1 r.2
  have e := second (fun (r : Ω × Z) y => f r.1 (C.exactInput r.1 r.2 y))
    (fun r => g r.1 r.2) (fun r y => m r.1 (C.exactInput r.1 r.2 y))
    (fun r : Ω × Z => fit.2 r.1 r.2) (fun r y => hf r.1 _) (fun r => hg r.1 r.2)
    (fun r y => hm r.1 _) (fun r => pull _ (h r) _ _ (cost r.1))
    (by simpa only [UFans.eprod,marg₃] using budget.trans (min_le_right s t))
  simpa only [tiePair,joint,UFans.eprod] using e

end
end UTwin
open scoped BigOperators

theorem ulam_tie_and_cell_comparison (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    {ε η : ℝ} (he : 0 < ε) (ha : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {ι A Ω Z D E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
      [Fintype D] [Nonempty D] [Fintype E] [Nonempty E] [Fintype Ω] [Nonempty Ω]
      [Fintype Z] [Nonempty Z] (C : UTwin.Coupling ι A Ω Z D E)
      (f : Ω → (ι → A) → ℝ) (g : Ω → Z → (ι → E) → ℝ) (m : Ω → (ι → A) → ℝ),
      UTwin.Correct C → UTwin.Fits C f g k l →
      (∀ o x, 0 ≤ f o x ∧ f o x ≤ 1) → (∀ o z y, 0 ≤ g o z y ∧ g o z y ≤ 1) →
      (∀ o x, 0 ≤ m o x ∧ m o x ≤ 1) →
      (∀ o x i, |f o x - 𝔼 a, f o (Function.update x i a)| ≤ m o x) →
      (𝔼 o, 𝔼 x, m o x) ≤ δ →
      UTwin.means f g ^ (k+2) ≤ UTwin.noisyPair C f g + ε ∧ UTwin.tiePair C f g ^ (l+2) ≤ UTwin.joint C f g + η := by
  exact UTwin.integrate k l hk hl he ha
