import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne

/-!
# op4040_cubic_chord_bound

Topic: combinatorics   Node: ebf0b9337bd9

Provenance: helper lemma. OP-4040, session IN-2573. Contact quadrature for the design LP of arXiv:2612.00830, toward the unequal-radius extension of the question in arXiv:2612.17520. Chord calculations in 73791 and 73792. See the strategy in op4040_third_sign_large_order.

Let d≥2 with d≠3 and m≥p≥4. Let F(t) be the spherical zonal series in dimension d with coefficients f through degree m. Assume f(0)=1, f(k)≤0 for p<k≤m, and F≥0 on [−1,1]. Write P = 2p+d−4, M = 2m+d−4, a = 1/2 − (d−2)(d−4)/(2PM), g = (d−2)pm/(PM) and B = 1/4 − (d−2)(d−4)/(4P(P+2)). Take any finite indexed family of nodes zᵢ in [−1,1] with weights wᵢ≥0 summing to one. Each node equals 1 or is a zero of F. Writing Z_k for spherical_zonal_term d k, suppose the weighted means of Z_k are nonnegative for 1≤k≤m, and vanish in that range if k≤p or f(k)≠0. For every real b≤B the weighted mean at these nodes of (t²+t+a−b) times −(1−t) times the sum of k f(k) Z_k(t) from k=0 to m is at most g + ((a−g)/d−b) f(1) + 6 f(3)/(d(d+2)), where f(1) and f(3) denote coefficients.
-/

open Finset ZonalShift
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
namespace CubicChord
noncomputable def gap (a g : ℝ) (d k : ℕ) := a*k-g-dropRate d k

lemma chord (d p m : ℕ) (hd : 2 ≤ d) (hn : d ≠ 3) (hp : 4 ≤ p) (hm : p ≤ m)
    (a g b : ℝ)
    (ha : a = 1/2 - ((d:ℝ)-2)*(d-4)/(2*(2*p+d-4)*(2*m+d-4)))
    (hg : g = ((d:ℝ)-2)*p*m/((2*p+d-4)*(2*m+d-4)))
    (hb : b ≤ 1/4 - ((d:ℝ)-2)*(d-4)/(4*(2*p+d-4)*(2*p+d-2))) :
    (∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ gap a g d k ∧ (k=p ∨ k=m → gap a g d k=0)) ∧
    ∀ k : ℕ, p+2 ≤ k → b*k ≤ dropRate d k*up d (k-2) := by
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have pr : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  have mr : (p:ℝ) ≤ m := by exact_mod_cast hm
  have P : 0 < 2*(p:ℝ)+d-4 := by linarith
  have M : 0 < 2*(m:ℝ)+d-4 := by linarith
  have sign : 0 ≤ ((d:ℝ)-2)*(d-4) := by
    rcases eq_or_lt_of_le hd with h|h
    · subst d; norm_num
    have r : 4 ≤ (d:ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
    exact mul_nonneg (by linarith) (by linarith)
  constructor
  · intro k hpk hkm
    have kr : (p:ℝ) ≤ k := by exact_mod_cast hpk
    have km : (k:ℝ) ≤ m := by exact_mod_cast hkm
    have K : 0 < 2*(k:ℝ)+d-4 := by linarith
    have eq : gap a g d k =
        (((d:ℝ)-2)*(d-4))*((k:ℝ)-p)*((m:ℝ)-k) /
        ((2*(p:ℝ)+d-4)*(2*(m:ℝ)+d-4)*(2*(k:ℝ)+d-4)) := by
      unfold gap dropRate
      rw [if_pos (by omega : 2 ≤ k),ha,hg]
      field_simp
      ring
    rw [eq]
    exact ⟨div_nonneg (mul_nonneg (mul_nonneg sign (by linarith)) (by linarith))
      (by positivity), fun e => by rcases e with rfl|rfl <;> simp⟩
  intro k hk
  have kr : (p:ℝ)+2 ≤ k := by exact_mod_cast hk
  have K : 0 < 2*(k:ℝ)+d-4 := by linarith
  have T : 0 < 2*(k:ℝ)+d-6 := by linarith
  have Q : 0 < 2*(p:ℝ)+d-2 := by linarith
  have bound : b ≤ 1/4 - ((d:ℝ)-2)*(d-4)/(4*(2*k+d-6)*(2*k+d-4)) := by
    refine hb.trans (sub_le_sub_left (div_le_div_of_nonneg_left sign (by positivity) ?_) _)
    exact mul_le_mul (by linarith) (by linarith) Q.le (by linarith)
  apply (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg k)).trans
  apply le_of_eq
  rw [dropRate,if_pos (by omega : 2 ≤ k),up,if_neg (by omega : k-2≠0),
    Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat,
    show 2*((k:ℝ)-2)+d-2 = 2*(k:ℝ)+d-6 by ring]
  field_simp
  ring
end CubicChord

open Finset ZonalShift
namespace CubicChord
set_option maxHeartbeats 2100000

noncomputable def expr (d : ℕ) (a g b : ℝ) (k : ℕ) (U : ℕ → ℝ) : ℝ :=
  dropRate d k*(1-up d (k-2))*U (k-3) +
    (dropRate d k*up d (k-2)-b*k)*U (k-1) +
    gap a g d k*(up d k*U (k+1)+(1-up d k)*U (k-1)) -
    ((a-b)*k-g)*U k

lemma mode (d : ℕ) (hd : 2 ≤ d) (a g b : ℝ) (k : ℕ) (t : ℝ) :
    expr d a g b k (fun l => spherical_zonal_term d l t) =
      (t^2-b)*(k:ℝ)*spherical_zonal_term d (k-1) t +
        (((a-1)*t-(a-b))*k+g*(1-t))*spherical_zonal_term d k t := by
  unfold expr gap
  rw [← mulZ d k hd]
  rcases lt_or_ge k 2 with h|h
  · rw [dropRate,if_neg (not_le.mpr h)]
    have hj := jump d k hd t
    rw [dropRate,if_neg (not_le.mpr h)] at hj
    linear_combination t * hj
  have e := mulZ d (k-2) hd t
  rw [show k-2+1=k-1 by omega,show k-2-1=k-3 by omega] at e
  linear_combination t * jump d k hd t - dropRate d k * e

noncomputable def weight (d m : ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  -(1-t)*(∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k t)

lemma atNode (d m : ℕ) (hd : 2 ≤ d) (a g b : ℝ) (f : ℕ → ℝ)
    (hF : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ spherical_zonal_series d m f t)
    (t : ℝ) (ht : |t| ≤ 1) (h : t = 1 ∨ spherical_zonal_series d m f t = 0) :
    (∑ k ∈ range (m+1), f k * expr d a g b k (fun l => spherical_zonal_term d l t)) =
      (t^2+t+a-b)*weight d m f t := by
  unfold weight
  simp_rw [mode d hd]
  rcases h with rfl|h
  · simp [(spherical_zonal_term_one d _ hd).1]
    exact sum_eq_zero fun k _ => by ring
  have v := vanish d m hd f hF t ht h
  rw [spherical_zonal_series_eq_sum_term] at h
  apply sub_eq_zero.mp
  calc
    _ = (t^2-b)*((∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d (k-1) t)
        -t*∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k t) +
        (g*(1-t))*(∑ k ∈ range (m+1), f k*spherical_zonal_term d k t) := by
      simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [v,h]; ring
end CubicChord

open Finset ZonalShift
namespace CubicChord
set_option maxHeartbeats 2700000
lemma upper (d p m : ℕ) (hd : 2 ≤ d) (hp : 4 ≤ p) (hm : p ≤ m)
    (a g b : ℝ) (f U : ℕ → ℝ)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0) (hf : f 0 = 1)
    (u0 : U 0 = 1)
    (hu : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ U k ∧ (k ≤ p ∨ f k ≠ 0 → U k = 0))
    (hc : ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ gap a g d k ∧ (k=p ∨ k=m → gap a g d k=0))
    (hb : ∀ k : ℕ, p+2 ≤ k → b*k ≤ dropRate d k*up d (k-2)) :
    (∑ k ∈ range (m+1), f k * expr d a g b k U) ≤
      g + ((a-g)/d-b)*f 1 + (6/((d:ℝ)*(d+2)))*f 3 := by
  have low (k) (k1 : 1 ≤ k) (kp : k ≤ p) : U k = 0 :=
    (hu _ k1 (kp.trans hm)).2 (Or.inl kp)
  have hi : (∑ k ∈ range (m+1), f k * expr d a g b k U) ≤
      ∑ k ∈ range 4, f k * expr d a g b k U := by
    rw [← sum_sdiff (range_mono (show 4 ≤ m+1 by omega))]
    apply add_le_of_nonpos_left
    apply sum_nonpos
    intro k h
    simp only [mem_sdiff,mem_range] at h
    have km : k ≤ m := by omega
    rcases lt_or_ge k p with kp|pk
    · simp only [expr,low (k+1) (by omega) kp,low k (by omega) kp.le,
        low (k-1) (by omega) (by omega),low (k-3) (by omega) (by omega)]
      simp
    by_cases e : f k = 0
    · simp [e]
    obtain ⟨hs,he⟩ := hc k pk km
    unfold expr
    rw [(hu k (by omega) km).2 (.inr e),mul_zero,sub_zero]
    rcases eq_or_lt_of_le pk with rfl|pk
    · simp [low (p-3) (by omega) (by omega),low (p-1) (by omega) (by omega),he (.inl rfl)]
    apply mul_nonpos_of_nonpos_of_nonneg (ht k pk km)
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (mul_nonneg (signRate d k hd)
        (sub_nonneg.mpr (ups d _ hd).2)) (hu (k-3) (by omega) (by omega)).1
    · by_cases e : k-1 ≤ p
      · rw [low _ (by omega) e,mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (hb k (by omega))) (hu _ (by omega) (by omega)).1
    · rcases eq_or_lt_of_le km with rfl|km
      · rw [he (.inr rfl),zero_mul]
      exact mul_nonneg hs (add_nonneg (mul_nonneg (ups d k hd).1.le (hu _ (by omega) km).1)
        (mul_nonneg (sub_nonneg.mpr (ups d k hd).2) (hu _ (by omega) (by omega)).1))
  refine hi.trans (le_of_eq ?_)
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  simp only [sum_range_succ,sum_range_zero,expr,gap,dropRate,up]
  norm_num [hf,u0,low 1 (by omega) (by omega),low 2 (by omega) (by omega),
    low 3 (by omega) (by omega),low 4 (by omega) (by omega)]
  ring_nf
  field_simp
  ring
end CubicChord

open Finset in
theorem op4040_cubic_chord_bound (d p m : ℕ) (hd : 2 ≤ d) (hn : d ≠ 3)
    (hp : 4 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ |z i| ≤ 1 ∧ (z i = 1 ∨ spherical_zonal_series d m f (z i) = 0))
    (hw1 : ∑ i ∈ s, w i = 1)
    (hu : ∀ k, 1 ≤ k → k ≤ m →
      let u := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
      0 ≤ u ∧ (k ≤ p ∨ f k ≠ 0 → u = 0))
    (a g b : ℝ)
    (ha : a = 1/2 - ((d:ℝ)-2)*(d-4)/(2*(2*p+d-4)*(2*m+d-4)))
    (hg : g = ((d:ℝ)-2)*p*m/((2*p+d-4)*(2*m+d-4)))
    (hb : b ≤ 1/4 - ((d:ℝ)-2)*(d-4)/(4*(2*p+d-4)*(2*p+d-2))) :
    (∑ i ∈ s, w i * (((z i)^2 + z i + a - b) * (-(1-z i) *
      (∑ k ∈ range (m+1), f k * (k:ℝ) * spherical_zonal_term d k (z i))))) ≤
    g + ((a-g)/d-b)*f 1 + (6/((d:ℝ)*(d+2)))*f 3 := by
  classical
  obtain ⟨h,hb'⟩ := CubicChord.chord d p m hd hn hp hm a g b ha hg hb
  let U (k : ℕ) := ∑ i ∈ s, w i * spherical_zonal_term d k (z i)
  have u0 : U 0 = 1 := by simp [U,(spherical_zonal_term_one d 0 hd).2,hw1]
  refine le_trans (le_of_eq ?_) (CubicChord.upper d p m hd hp hm a g b f U ht hf u0 hu h hb')
  calc
    _ = ∑ i ∈ s, w i * (∑ k ∈ range (m+1), f k * CubicChord.expr d a g b k
        (fun l => spherical_zonal_term d l (z i))) := by
      refine sum_congr rfl fun i hi => congrArg (w i * ·) ?_
      exact (CubicChord.atNode d m hd a g b f hF _ (hw i hi).2.1 (hw i hi).2.2).symm
    _ = _ := by
      simp only [CubicChord.expr,U,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
