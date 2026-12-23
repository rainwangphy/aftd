import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankBalancingStability

/-!
# condorcet_rank_refresh_residual

Topic: social_choice   Node: 906523d645e0

Provenance: helper lemma. OP-4157, IN-2587. An error bound for verifying rank response laws via approximate density and atom profiles. Relevant to the four-seat construction in state/campaigns/condorcet_four_tools/rank_transmission.md and the election question in https://hexagonmath.org/pdf/2611.00898v1.

A bound on the error of one rank response with an adaptive independent redraw. Two input laws with common row sums differ by at most δ in entrywise absolute sum. The two scalar win probabilities used to set the redraw rate each change by at most δ and have a gap of at least one fourth on the approximate input. For a proposed output with correct row sums, allow arbitrary row multipliers for the remaining column deficits. With residual ε in the rate equation and η in this proposed output, its error relative to the exact scaled and refilled output is at most 12δ+8ε+2η.
-/

open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 2500
noncomputable section
namespace RankResidual

variable {X I : Type} [Fintype X] [Fintype I]

def err (P Q : X → I → ℝ) := ∑ x, ∑ i, |P x i-Q x i|
def mix (J P : X → I → ℝ) (r : ℝ) := fun x i => r*J x i + (1-r)*P x i
def fill (C : X → I → ℝ) (b : I → ℝ) (β : X → ℝ) := fun x i => C x i + β x*b i

lemma tri (A B C : X → I → ℝ) : err A C ≤ err A B + err B C := by
  unfold err
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le _ _ _

lemma rows (Y J C : X → I → ℝ) (b : I → ℝ) (β γ : X → ℝ) (s : ℝ)
    (pos : ∀ i, 0 ≤ b i)
    (same : ∀ x, (∑ i, Y x i)=∑ i, mix J (fill C b γ) s x i) :
    err Y (mix J (fill C b γ) s) ≤ 2*err Y (mix J (fill C b β) s) := by
  let F := fun θ => mix J (fill C b θ) s
  have h : err (F β) (F γ) ≤ err Y (F β) := by
    refine sum_le_sum fun x _ => ?_
    have E (i) : F β x i-F γ x i = ((1-s)*(β x-γ x))*b i := by unfold F mix fill; ring
    have T : (∑ i, |F β x i-F γ x i|)=|(∑ i, F β x i)-(∑ i, F γ x i)| := by
      rw [←sum_sub_distrib]
      simp only [E,abs_mul,abs_of_nonneg (pos _),←mul_sum]
      rw [abs_of_nonneg (sum_nonneg (fun i _ => pos i))]
    rw [T,abs_sub_comm,←show (∑ i, Y x i)=∑ i, F γ x i from same x,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  exact (tri Y (F β) (F γ)).trans (by change _ ≤ 2*err Y (F β); linarith)

lemma rate {r s p q v w t δ ε : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1)
    (gap : 1/4 ≤ q-w) (eq : r*(p-v) = p-t) (ret : |s*(q-w)-(q-t)| ≤ ε)
    (copy : |p-q| ≤ δ) (coin : |v-w| ≤ δ) :
    |r-s| ≤ 4*(δ+ε) := by
  have bound : |(r-s)*(q-w)| ≤ δ+ε := by
    have l := mul_le_mul_of_nonneg_left copy (sub_nonneg.mpr hi)
    have h := mul_le_mul_of_nonneg_left coin lo
    rw [show (r-s)*(q-w) = ((1-r)*(p-q)+r*(v-w))-(s*(q-w)-(q-t)) by linarith]
    apply (abs_sub _ _).trans
    have a := abs_add_le ((1-r)*(p-q)) (r*(v-w))
    rw [abs_mul,abs_mul r,abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonneg lo] at a
    linarith
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ q-w)] at bound
  linarith [mul_le_mul_of_nonneg_left gap (abs_nonneg (r-s))]

lemma coin (J C : X → I → ℝ) (r s : ℝ)
    (pos : ∀ x i, 0 ≤ J x i) (ok : ∀ x i, 0 ≤ C x i)
    (eq : (∑ x, ∑ i, J x i)=1) (other : (∑ x, ∑ i, C x i)=1) :
    err (mix J C s) (mix J C r) ≤ 2*|r-s| := by
  have h (x i) : |mix J C s x i-mix J C r x i| ≤ |r-s| *(J x i+C x i) := by
    rw [show mix J C s x i-mix J C r x i=(r-s)*(C x i-J x i) by unfold mix;ring,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have a := abs_sub (C x i) (J x i)
    rw [abs_of_nonneg (pos x i),abs_of_nonneg (ok x i),add_comm] at a
    exact a
  refine (sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) fun i _ => h x i)).trans ?_
  simp only [←mul_sum,sum_add_distrib,eq,other]
  linarith

lemma mixerr (J A B : X → I → ℝ) (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    err (mix J A r) (mix J B r) ≤ err A B := by
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
  rw [show mix J A r x i-mix J B r x i = (1-r)*(A x i-B x i) by unfold mix;ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hi)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
end RankResidual
end

theorem condorcet_rank_refresh_residual
    {X I : Type} [Fintype X] [Fintype I] (w : X → ℝ) (u : I → ℝ)
    (P Q Y : X → I → ℝ) (β : X → ℝ) (p q v z r s t δ ε η : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hw : ∑ x, w x=1) (hsum : ∑ i, u i=1)
    (hp : ∀ x i, 0 ≤ P x i) (hq : ∀ x i, 0 ≤ Q x i)
    (ep : ∀ x, ∑ i, P x i=w x) (eq : ∀ x, ∑ i, Q x i=w x)
    (ey : ∀ x, ∑ i, Y x i=w x)
    (lr : 0 ≤ r) (hr : r ≤ 1) (gap : 1/4 ≤ q-z)
    (exactRate : r*(p-v) = p-t) (rateErr : |s*(q-z)-(q-t)| ≤ ε)
    (copyErr : |p-q| ≤ δ) (freshErr : |v-z| ≤ δ) :
    let clip := fun (A : X → I → ℝ) x i =>
      (if (∑ y, A y i) ≤ u i then 1 else u i/(∑ y, A y i))*A x i
    let col := fun A i => u i - ∑ x, clip A x i
    let remn := fun A => ∑ i, col A i
    let out := fun A x i => clip A x i + (w x - ∑ j, clip A x j)*col A i/remn A
    let trial := fun x i => s*(w x*u i)+(1-s)*(clip Q x i+β x*col Q i)
    let R := fun x i => r*(w x*u i)+(1-r)*out P x i
    0 < remn P → 0 < remn Q →
    (∑ x, ∑ i, |P x i-Q x i|) ≤ δ →
    (∑ x, ∑ i, |Y x i-trial x i|) ≤ η →
    (∑ x, ∑ i, |Y x i-R x i|) ≤ 12*δ+8*ε+2*η := by
  intro clip col remn out trial R lp lq dam res
  let J := fun x i => w x*u i
  let γ := fun x => (w x - ∑ j, clip Q x j)/remn Q
  have c (x i) : 0 ≤ clip Q x i ∧ clip Q x i ≤ Q x i := by
    dsimp [clip]
    split
    · rw [one_mul];exact ⟨hq x i,le_rfl⟩
    next l =>
      have h := (hu i).trans_lt (lt_of_not_ge l)
      exact ⟨mul_nonneg (div_nonneg (hu i) h.le) (hq x i),
        mul_le_of_le_one_left (hq x i) ((div_le_one h).mpr (le_of_not_ge l))⟩
  have d (i) : 0 ≤ col Q i := by
    dsimp [col,clip]
    rw [←mul_sum]
    split
    next l => rw [one_mul];exact sub_nonneg.mpr l
    next l =>
      have h := (hu i).trans_lt (lt_of_not_ge l)
      rw [div_mul_cancel₀ _ h.ne',sub_self]
  have o : out Q=RankResidual.fill (clip Q) (col Q) γ := by
    funext x i
    unfold out RankResidual.fill γ
    rw [div_mul_eq_mul_div]
  have good (x i) : 0 ≤ out Q x i := by
    have a : 0 ≤ w x-∑ j, clip Q x j := sub_nonneg.mpr
      ((sum_le_sum (fun j _ => (c x j).2)).trans_eq (eq x))
    exact add_nonneg (c x i).1 (div_nonneg (mul_nonneg a (d i)) lq.le)
  have g (x) : ∑ i, out Q x i=w x := by
    unfold out
    rw [sum_add_distrib,←sum_div,←mul_sum]
    change _ + (w x-∑ j, clip Q x j)*remn Q/remn Q = w x
    rw [mul_div_cancel_right₀ _ lq.ne']
    ring
  have a (x) : ∑ i, J x i=w x := by unfold J;rw [←mul_sum,hsum,mul_one]
  have nz (x i) : 0 ≤ J x i := mul_nonneg
    ((sum_nonneg (s:=univ) (fun i _ => hq x i)).trans_eq (eq x)) (hu i)
  have v1 : RankResidual.err Y (RankResidual.mix J (out Q) s) ≤ 2*η := by
    rw [o]
    apply (RankResidual.rows Y J _ _ β γ s d ?_).trans (mul_le_mul_of_nonneg_left res (by norm_num))
    intro x
    rw [←o,ey]
    unfold RankResidual.mix
    simp only [J,sum_add_distrib,←mul_sum,g,hsum,mul_one]
    ring
  have f : RankResidual.err (out P) (out Q) ≤ 4*δ :=
    (condorcet_rank_balancing_stability w u P Q hu (hw.trans hsum.symm) hp hq ep eq lp lq).trans
      (mul_le_mul_of_nonneg_left dam (by norm_num))
  have R1 := RankResidual.rate lr hr gap exactRate rateErr copyErr freshErr
  have R2 := RankResidual.coin J (out Q) r s nz good
    (by simp only [a,hw]) (by simp only [g,hw])
  have R3 := RankResidual.mixerr J (out P) (out Q) r lr hr
  have h1 := RankResidual.tri Y (RankResidual.mix J (out Q) s) (RankResidual.mix J (out Q) r)
  have h2 := RankResidual.tri Y (RankResidual.mix J (out Q) r) (RankResidual.mix J (out P) r)
  have h3 : RankResidual.err (RankResidual.mix J (out Q) r) (RankResidual.mix J (out P) r) =
      RankResidual.err (RankResidual.mix J (out P) r) (RankResidual.mix J (out Q) r) := by
    unfold RankResidual.err
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => abs_sub_comm _ _
  rw [h3] at h2
  change RankResidual.err Y (RankResidual.mix J (out P) r) ≤ _
  linarith only [v1,f,R1,R2,R3,h1,h2]
