import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankBandSmoothing
import AFTD.Kb.GameTheoryEconomics.CondorcetRankPrivateBands

/-!
# not_condorcet_rank_private_closure

Topic: social_choice   Node: f935d8960556

Provenance: original. Related work: OP-4157, IN-2670. Private-rank approach to condorcet_dimension_le_four. The opposition question is motivated by https://hexagonmath.org/pdf/2611.00898v1 and the upper bound https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/private_closure.md.

There do not exist a real δ and a table J of type ℕ → ℕ → ℝ satisfying RankBandMix.Input δ J such that for every table K of type ℕ → ℕ → ℝ satisfying RankBandMix.JointInput K the inequality 3/25 + δ ≤ RankBandMix.joint (RankBandMix.result J K) holds. In this five-band test RankBandMix.Input encodes the allowed slack interval, marginal constraints and win condition, RankBandMix.JointInput encodes stochastic mixing with the prescribed output law, and RankBandMix.joint averages products on the given tuples.
-/

open Finset RankBandMix
namespace RankBandMix
set_option maxHeartbeats 2000000

lemma cuts {δ : ℝ} {J : ℕ → ℕ → ℝ} (h : Input δ J) :
    (∀ k≤5, (∑ i ∈ range k, mass i*(J i 4/mass i)) ≤
      ∑ i ∈ range k, mass i*target δ i) ∧
    (∑ i ∈ range 5, mass i*(J i 4/mass i))=∑ i ∈ range 5, mass i*target δ i := by
  obtain ⟨p,q,a,r,c,w⟩ := h
  have r0 := r 0 (by decide)
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  have r3 := r 3 (by decide)
  have c1 := c 1 (by decide)
  have c2 := c 2 (by decide)
  have c3 := c 3 (by decide)
  have c4 := c 4 (by decide)
  norm_num [sum_range_succ,slots,mass,rowWin] at r0 r1 r2 r3 c1 c2 c3 c4 w
  have lim (i j) (hi : i<5) (hj : j<5) := a i hi j hj
  have low : J 0 4≤(3/4:ℝ)^4-3/4+1/2+δ := by
    linarith only [w,r0,c1,c2,c3,lim 0 1 (by decide) (by decide),lim 0 2 (by decide) (by decide),
      lim 0 3 (by decide) (by decide),lim 2 1 (by decide) (by decide),lim 3 1 (by decide) (by decide),
      lim 4 1 (by decide) (by decide),lim 3 2 (by decide) (by decide),lim 4 2 (by decide) (by decide),
      lim 4 3 (by decide) (by decide)]
  have two : J 0 4+J 1 4≤(41/50:ℝ)^4-41/50+1/2+δ := by
    linarith only [w,r0,r1,c2,c3,lim 1 0 (by decide) (by decide),lim 0 2 (by decide) (by decide),
      lim 1 2 (by decide) (by decide),lim 0 3 (by decide) (by decide),lim 1 3 (by decide) (by decide),
      lim 3 2 (by decide) (by decide),lim 4 2 (by decide) (by decide),lim 4 3 (by decide) (by decide)]
  have three : J 0 4+J 1 4+J 2 4≤(179/200:ℝ)^4-179/200+1/2+δ := by
    linarith only [w,r0,r1,r2,c3,lim 1 0 (by decide) (by decide),lim 2 0 (by decide) (by decide),
      lim 2 1 (by decide) (by decide),lim 0 3 (by decide) (by decide),lim 1 3 (by decide) (by decide),
      lim 2 3 (by decide) (by decide),lim 4 3 (by decide) (by decide)]
  have four : J 0 4+J 1 4+J 2 4+J 3 4≤1/2+δ := by
    linarith only [w,r0,r1,r2,r3,lim 1 0 (by decide) (by decide),lim 2 0 (by decide) (by decide),
      lim 2 1 (by decide) (by decide),lim 3 0 (by decide) (by decide),lim 3 1 (by decide) (by decide),
      lim 3 2 (by decide) (by decide)]
  constructor
  · intro k hk
    interval_cases k <;> norm_num [sum_range_succ,target,mass,slots] <;>
      linarith only [low,two,three,four,c4]
  norm_num [sum_range_succ,target,mass,slots]
  linarith only [c4]
end RankBandMix

theorem not_condorcet_rank_private_closure :
    ¬ ∃ (δ : ℝ) (J : ℕ → ℕ → ℝ), RankBandMix.Input δ J ∧
      ∀ K, RankBandMix.JointInput K → 3/25+δ ≤ RankBandMix.joint (RankBandMix.result J K) := by
  rintro ⟨δ,J,h,ok⟩
  obtain ⟨c,d⟩ := RankBandMix.cuts h
  obtain ⟨mono,loss⟩ := condorcet_rank_private_bands.2 δ h.1 h.2.1
  obtain ⟨K,pos,one,tot,e⟩ := condorcet_rank_band_smoothing 5 RankBandMix.mass
    (fun j => J j 4/RankBandMix.mass j) (RankBandMix.target δ) RankBandMix.mass_pos mono c d
  have z : RankBandMix.JointInput K :=
    ⟨pos,one,fun j hj => (condorcet_rank_private_bands.1 _).trans (tot j hj)⟩
  have a := ok K z
  change ∀ i<5, RankBandMix.result J K i = RankBandMix.target δ i at e
  have b : RankBandMix.joint (RankBandMix.result J K)=RankBandMix.joint (RankBandMix.target δ) := by
    unfold RankBandMix.joint RankBandMix.orbits
    simp only [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)]
  rw [b] at a
  linarith only [a,loss]
