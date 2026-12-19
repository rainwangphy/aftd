import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePoissonCenteredCountMomentRecurrence
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartStrictAntitone
import AFTD.Kb.Tcs.PriorBlindPoissonLossesNonempty
import AFTD.Kb.Tcs.CenteredPoissonRecurrenceNormalMomentLimit
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# prior_blind_poisson_standardized_moment_targets

Topic: online_algorithms   Node: 75021fb783ed

Provenance: helper lemma. Helper for OP-3053, using AFTD's exact Poisson reduction for OP-3532 and standard normal quadrature (DLMF §3.5(v)).

There is a common sequence of standardized moment targets tending degree by degree to the standard normal moments. For each natural order at least two and positive integer capacity, a finite real weighted count rule matches all the required Poisson binomial moments exactly if and only if its standardized powers match these targets up to the same order.
-/

open Finset Filter Polynomial
open scoped Topology
set_option maxHeartbeats 1800000

namespace PB2292
noncomputable def central (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | d+2 => (k:ℝ) * ∑ j ∈ range (d+1),
      if _h : j < d+1 then ((d+1).choose j : ℝ) * central k j else 0
termination_by d => d
decreasing_by omega

theorem central_step (k d : ℕ) : central k (d+2) =
    (k:ℝ) * ∑ j ∈ range (d+1), ((d+1).choose j:ℝ)*central k j := by
  rw [central]
  congr 1
  exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)

theorem central_eval {I : Type} [Fintype I] (t k : ℕ) (a : I → ℕ) (w : I → ℝ)
    (mom : ∀ j : Fin t, ∑ i, w i * ((a i).choose j.val:ℝ) = (k:ℝ)^j.val/j.val.factorial)
    (d : ℕ) (hd : d < t) :
    (∑ i, w i*((a i:ℝ)-k)^d) = central k d := by
  have mass : ∑ i, w i = 1 := by simpa using mom ⟨0, by omega⟩
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | _ | d
    · simpa [central] using mass
    · have mean : ∑ i, w i*(a i:ℝ) = k := by simpa using mom ⟨1, by omega⟩
      change (∑ i, w i*((a i:ℝ)-k)^1) = central k 1
      simp only [pow_one,mul_sub,sum_sub_distrib,← sum_mul,mass,mean,central,one_mul,sub_self]
    · rw [finite_poisson_centered_count_moment_recurrence d (k:ℝ) a w
            (fun j hj => mom ⟨j,by omega⟩),central_step]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [ih j (by omega) (by omega)]

theorem transfer {I J : Type} [Fintype I] [Fintype J] {t k : ℕ}
    (a : I → ℕ) (w : I → ℝ) (b : J → ℕ) (v : J → ℝ)
    (eq : ∀ d < t, (∑ i,w i*((a i:ℝ)-k)^d) = ∑ i,v i*((b i:ℝ)-k)^d)
    (j d : ℕ) (h : d+j < t) :
    (∑ i,w i*((a i:ℝ)-k)^d*(descPochhammer ℝ j).eval (a i:ℝ)) =
      ∑ i,v i*((b i:ℝ)-k)^d*(descPochhammer ℝ j).eval (b i:ℝ) := by
  induction j generalizing d with
  | zero => simpa using eq d (by omega)
  | succ j ih =>
    have step (x y : ℝ) :
        y*(x-k)^d*(descPochhammer ℝ (j+1)).eval x =
        y*(x-k)^(d+1)*(descPochhammer ℝ j).eval x +
         ((k:ℝ)-j)*(y*(x-k)^d*(descPochhammer ℝ j).eval x) := by
      rw [descPochhammer_succ_eval,pow_succ]
      ring
    simp only [step,sum_add_distrib,← mul_sum]
    rw [ih (d+1) (by omega),ih d (by omega)]

end PB2292

theorem prior_blind_poisson_standardized_moment_targets :
    ∃ M : ℕ → ℕ → ℝ, (∀ d, Tendsto (fun k => M k d) atTop (𝓝 (in1545_mom d))) ∧
      ∀ (t k : ℕ), 2 ≤ t → 1 ≤ k → ∀ {I : Type} [Fintype I] (a : I → ℕ) (w : I → ℝ),
        (∀ j : Fin t, ∑ i, w i * ((a i).choose j.val:ℝ) = (k:ℝ)^j.val/j.val.factorial) ↔
        (∀ j : Fin t, ∑ i, w i * (((a i:ℝ)-k) / Real.sqrt (k:ℝ))^j.val = M k j.val) := by
  refine ⟨fun k d => PB2292.central k d / Real.sqrt (k:ℝ)^d, ?_, ?_⟩
  · exact centered_poisson_recurrence_normal_moment_limit PB2292.central
      (fun k => by rw [PB2292.central]) (fun k => by rw [PB2292.central]) PB2292.central_step
      in1545_mom rfl rfl (by intro d; rw [in1545_mom,Nat.cast_add,Nat.cast_one])
  intro t k ht hk I inst a w
  have hs : 0 < Real.sqrt (k:ℝ) := by positivity
  simp only [div_pow,← mul_div_assoc,← sum_div,div_left_inj' (pow_ne_zero _ hs.ne')]
  constructor
  · exact fun hm j => PB2292.central_eval t k a w hm j j.isLt
  intro hm
  obtain ⟨_,n,b,v,_,hv,_⟩ := prior_blind_poisson_losses_nonempty t k ht hk
  have eq (d) (hd : d < t) : (∑ i,w i*((a i:ℝ)-k)^d) = ∑ i,v i*((b i:ℝ)-k)^d :=
    (hm ⟨d,hd⟩).trans (PB2292.central_eval t k b v hv d hd).symm
  intro j
  rw [← hv j]
  have h := PB2292.transfer a w b v eq j 0 (by have := j.isLt; omega)
  simp only [pow_zero,mul_one] at h
  simp only [Nat.cast_choose_eq_descPochhammer_div,← mul_div_assoc,← sum_div,h]
