import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeHorizonObstruction
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_sample_mixture

Topic: online_algorithms   Node: c3e0bfbcbd19

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

If no finite positive horizon distribution gives a strict obstruction at R, then for any finite list of positive horizons and any ε>0, some finite probability mixture of schedules has expected cost at most R times offline cost plus ε at each listed horizon.
-/

namespace SkiTransfer

open Finset

lemma positive_distributor {N : ℕ} (v : (ℕ → ℝ) → Fin N → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (h : ¬ ∃ z ∈ convexHull ℝ (Set.range v), ∀ i, z i < ε) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ t : ℕ → ℝ, 0 < ∑ i, w i * v t i := by
  let U : Set (Fin N → ℝ) := {z | ∀ i, z i < ε}
  have ho : IsOpen U := by
    have eq : U = ⋂ i, {z | z i < ε} := by ext; simp [U]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have cv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Iio ε) (hx i) (hy i) ha hb hab
  have dis : Disjoint U (convexHull ℝ (Set.range v)) :=
    Set.disjoint_left.mpr fun z hz he => h ⟨z, he, hz⟩
  obtain ⟨f, u, low, high⟩ :=
    geometric_hahn_banach_open cv ho (convex_convexHull ℝ _) dis
  have hu : 0 < u := by simpa only [map_zero] using low 0 (fun _ => hε)
  let e (i j : Fin N) : ℝ := if i = j then 1 else 0
  let g (i : Fin N) := f (e i)
  have hg (i : Fin N) : 0 ≤ g i := by
    by_contra! neg
    have hh : u / g i ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu.le neg.le
    have hz : (u / g i) • e i ∈ U := by
      intro j
      simp only [Pi.smul_apply, e, smul_eq_mul]
      split <;> simp [hε, hh.trans_lt hε]
    have out := low _ hz
    rw [map_smul, smul_eq_mul, show f (e i) = g i from rfl,
      div_mul_cancel₀ _ neg.ne] at out
    exact (lt_irrefl _ out)
  have hv (t : ℕ → ℝ) : 0 < ∑ i, g i * v t i := by
    calc
      0 < f (v t) := hu.trans_le (high _ (subset_convexHull ℝ _ ⟨t, rfl⟩))
      _ = f (∑ i, v t i • e i) := congrArg f (pi_eq_sum_univ (v t))
      _ = _ := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
  have hp : 0 < ∑ i, g i := by
    by_contra! hn
    have zh (i : Fin N) : g i = 0 := le_antisymm
      ((single_le_sum (f := g) (fun j _ => hg j) (mem_univ i)).trans hn) (hg i)
    simpa [zh] using hv 0
  refine ⟨fun i => g i / ∑ j, g j, fun i => div_nonneg (hg _) hp.le, ?_, ?_⟩
  · rw [← sum_div, div_self hp.ne']
  intro t
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_pos (hv _) hp

end SkiTransfer

theorem multislope_sample_mixture {m N : ℕ} {d l : ℕ → ℝ} {R ε : ℝ}
    (h : ¬ multislope_horizon_obstruction m d l R) (hε : 0 < ε)
    (T : Fin N → ℝ) (ht : ∀ i, 0 < T i) :
    ∃ (K : ℕ) (p : Fin K → ℝ) (t : Fin K → ℕ → ℝ),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ ∀ i,
        (∑ a, p a * multislope_schedule_cost m d l (t a) (T i)) ≤
          R * multislope_offline_cost m d l (T i) + ε := by
  open Finset in
    let v (t : ℕ → ℝ) (i : Fin N) := multislope_schedule_cost m d l t (T i) -
      R * multislope_offline_cost m d l (T i)
    have hex : ∃ z ∈ convexHull ℝ (Set.range v), ∀ i, z i < ε := by
      by_contra bad
      obtain ⟨w, hw, hs, hp⟩ := SkiTransfer.positive_distributor v hε bad
      apply h
      refine ⟨N, w, T, fun i => ⟨hw i, ht i⟩, hs, fun t => ?_⟩
      have pos := hp t
      simp only [v, mul_sub, sum_sub_distrib, sub_pos] at pos
      rw [mul_sum]
      exact lt_of_eq_of_lt (sum_congr rfl (fun i _ => mul_left_comm _ _ _)) pos
    obtain ⟨z, hz, hz'⟩ := hex
    obtain ⟨ι, inst, w, y, hw, hs, hy, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
    choose t ht' using hy
    let e := (Fintype.equivFin ι).symm
    refine ⟨_, fun a => w (e a), fun a => t (e a), fun _ => hw _, ?_, ?_⟩
    · exact (e.sum_comp w).trans hs
    intro i
    rw [e.sum_comp (fun a => w a * multislope_schedule_cost m d l (t a) (T i))]
    have hh := hz' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← ht', v,
      mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul] at hh
    linarith only [hh]
