import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Physics.CradleLocalPhaseTracking
import AFTD.Kb.Physics.CradleCarrierRowChoice
import AFTD.Kb.Physics.CradleArcsineSlopeControl

/-!
# cradle_tight_local_phase_tracking

Topic: classical_mechanics   Node: 0e0e1847d5c6

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For coefficients in [1/400,1] and a phase f with derivative g on [u,v] within [0,1/2], assume |g(z)−g(y)|≤W|z²−y²|. If |g(y)|+4(w+1)≤Pᵢ′(y) for w≥1, some h≥1 with h+w≤i and sign s give increment error |f(x)−f(y)−s(Pₕ(x)−Pₕ(y))|≤(4+(W+8i)2v|x−y|)|x−y| throughout the interval.
-/

open Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 4400
namespace CradleTightTrack
theorem choice {i w : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < i, 1/200 ≤ a j ∧ a j ≤ 4)
    (v : ℝ) (pw : 1 ≤ w)
    (hv : |v|+4*((w:ℝ)+1) ≤ ∑ j ∈ Finset.range i, a j) :
    ∃ h : ℕ, 1 ≤ h ∧ h+w ≤ i ∧ |(∑ j ∈ Finset.range h, a j)-(|v|)| ≤ 4 := by
  open Finset in
  have h_sum_le : ∑ j ∈ range i, a j ≤ 4 * (i : ℝ) := by
    calc ∑ j ∈ range i, a j ≤ ∑ _j ∈ range i, (4 : ℝ) :=
          sum_le_sum fun j hj => (ha j (mem_range.mp hj)).2
      _ = 4 * (i : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  have h_w_le_i : (w : ℝ) + 1 ≤ (i : ℝ) := by
    have : 4 * ((w : ℝ) + 1) ≤ 4 * (i : ℝ) := by
      calc 4 * ((w : ℝ) + 1) ≤ |v| + 4 * ((w : ℝ) + 1) := by linarith [abs_nonneg v]
        _ ≤ ∑ j ∈ range i, a j := hv
        _ ≤ 4 * (i : ℝ) := h_sum_le
    linarith
  have h_wi : w + 1 ≤ i := by exact_mod_cast h_w_le_i
  have hi : 1 ≤ i := by omega
  have h_le_Si : |v| ≤ ∑ j ∈ range i, a j := by
    have : 0 ≤ 4 * ((w : ℝ) + 1) := by linarith
    linarith
  classical
  let p := fun k : ℕ => 1 ≤ k ∧ |v| ≤ ∑ j ∈ range k, a j
  have hex : ∃ k, p k := ⟨i, hi, h_le_Si⟩
  let h := Nat.find hex
  have hp : p h := Nat.find_spec hex
  have h_le_i : h ≤ i := Nat.find_le (by exact ⟨hi, h_le_Si⟩)
  refine ⟨h, hp.1, ?_, ?_⟩
  · by_cases h1 : h = 1
    · omega
    · have h_ge_2 : 2 ≤ h := by omega
      let m := h - 1
      have hm_lt : m < h := by omega
      have hm1 : 1 ≤ m := by omega
      have hnp : ¬ p m := Nat.find_min hex hm_lt
      have hm_v : ∑ j ∈ range m, a j < |v| := by
        have : ¬ (|v| ≤ ∑ j ∈ range m, a j) := fun h_le => hnp ⟨hm1, h_le⟩
        linarith
      have hmi : m ≤ i := by omega
      have h_sum_split : ∑ j ∈ range i, a j ≤ (∑ j ∈ range m, a j) + 4 * ((i - m : ℕ) : ℝ) := by
        have heq : i = m + (i - m) := (Nat.add_sub_of_le hmi).symm
        nth_rw 1 [heq]
        rw [sum_range_add]
        have : ∑ x ∈ range (i - m), a (m + x) ≤ 4 * ((i - m : ℕ) : ℝ) := by
          calc ∑ x ∈ range (i - m), a (m + x) ≤ ∑ _x ∈ range (i - m), (4 : ℝ) := by
                apply sum_le_sum
                intro x hx
                have : m + x < i := by
                  have : x < i - m := mem_range.mp hx
                  omega
                exact (ha (m + x) this).2
            _ = 4 * ((i - m : ℕ) : ℝ) := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
        linarith
      have : 4 * ((w : ℝ) + 1) < 4 * ((i - m : ℕ) : ℝ) := by linarith
      have : (w : ℝ) + 1 < ((i - m : ℕ) : ℝ) := by linarith
      have : w + 1 < i - m := by exact_mod_cast this
      omega
  · by_cases h1 : h = 1
    · rw [h1]
      rw [sum_range_one]
      have : 0 ≤ |v| := abs_nonneg v
      have h0 : 0 < i := by omega
      have ha0 : a 0 ≤ 4 := (ha 0 h0).2
      have hp2 : |v| ≤ a 0 := by
        have := hp.2
        rwa [h1, sum_range_one] at this
      rw [abs_le]
      constructor <;> linarith
    · have h_ge_2 : 2 ≤ h := by omega
      let m := h - 1
      have hm_lt : m < h := by omega
      have hm1 : 1 ≤ m := by omega
      have h_succ : h = m + 1 := by omega
      have hnp : ¬ p m := Nat.find_min hex hm_lt
      have hm_v : ∑ j ∈ range m, a j < |v| := by
        have : ¬ (|v| ≤ ∑ j ∈ range m, a j) := fun h_le => hnp ⟨hm1, h_le⟩
        linarith
      have hm_i : m < i := by omega
      have ha_m : a m ≤ 4 := (ha m hm_i).2
      have h1 : 0 ≤ (∑ j ∈ range (m + 1), a j) - |v| := by
        have : |v| ≤ ∑ j ∈ range (m + 1), a j := by
          rw [← h_succ]
          exact hp.2
        linarith
      have h2 : (∑ j ∈ range (m + 1), a j) - |v| ≤ 4 := by
        calc (∑ j ∈ range (m + 1), a j) - |v|
          _ = (∑ j ∈ range m, a j) + a m - |v| := by rw [sum_range_succ]
          _ ≤ (∑ j ∈ range m, a j) + a m - (∑ j ∈ range m, a j) := by linarith
          _ = a m := by ring
          _ ≤ 4 := ha_m
      rw [h_succ]
      rw [abs_le]
      constructor <;> linarith
lemma factor_bounds {a y : ℝ} (pa : 1/400 ≤ a) (sa : a ≤ 1)
    (py : 0 ≤ y) (sy : y ≤ 1/2) :
    1/200 ≤ 2*a*CradleSlope.factor a y ∧ 2*a*CradleSlope.factor a y ≤ 4 := by
  obtain ⟨lo,hi⟩ := CradleTightSlope.excess pa sa py sy
  have l : 1 ≤ CradleSlope.factor a y := by nlinarith
  have u : CradleSlope.factor a y ≤ 2 := by nlinarith
  constructor <;> nlinarith

end CradleTightTrack

theorem cradle_tight_local_phase_tracking {i w : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < i, 1/400 ≤ a j ∧ a j ≤ 1)
    (pw : 1 ≤ w) {u v W : ℝ} (pu : 0 ≤ u) (sv : v ≤ 1/2) (pW : 0 ≤ W)
    (f g : ℝ → ℝ) (df : ∀ z ∈ Set.Icc u v, HasDerivAt f (g z) z)
    (dg : ∀ z ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, |g z-g y| ≤ W*|z^2-y^2|)
    (y : ℝ) (hy : y ∈ Set.Icc u v)
    (slack : |g y|+4*((w:ℝ)+1) ≤
      ∑ j ∈ Finset.range i, 2*a j*(1/Real.sqrt (1-(a j*y)^2))) :
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    ∃ (h : ℕ) (s : ℝ), 1 ≤ h ∧ h+w ≤ i ∧ |s|=1 ∧
      ∀ x ∈ Set.Icc u v, |f x-f y-s*(P h x-P h y)| ≤
        (4+(W+8*i)*(2*v*|x-y|))*|x-y| := by
  intro P
  let D := CradleSlope.slope a
  have py := pu.trans hy.1
  have sy := hy.2.trans sv
  have pv := py.trans hy.2
  obtain ⟨h,ph,sh,err⟩ := CradleTightTrack.choice (i:=i) (fun j => 2*a j*CradleSlope.factor (a j) y)
    (fun j hj => CradleTightTrack.factor_bounds (ha j hj).1 (ha j hj).2 py sy) (g y) pw slack
  have hi : h ≤ i := by omega
  change |D h y-(|g y|)| ≤ 4 at err
  obtain ⟨s,hs,sg⟩ : ∃ s : ℝ, |s|=1 ∧ g y=s*|g y| := by
    rcases le_total 0 (g y) with e|e
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg e]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos e];ring⟩
  refine ⟨h,s,ph,sh,hs,?_⟩
  have hh := cradle_tight_arcsine_slopes a ha h hi
  have sub (z) (hz : z ∈ Set.Icc u v) := hh.2.2 z (pu.trans hz.1) (hz.2.trans sv)
  have drv (z) (hz : z ∈ Set.Icc u v) :
      HasDerivAt (fun t => f t-s*P h t) (g z-s*D h z) z :=
    (df z hz).sub ((sub z hz).1.const_mul s)
  intro x hx
  obtain ⟨z,hz,hd,he⟩ := CradleTrack.mv hx.1 hx.2 drv y hy
  have dev : |z^2-y^2| ≤ 2*v*|x-y| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith [hz.1] : 0 ≤ z+y)]
    exact mul_le_mul (by linarith [hz.2,hy.2]) hd (abs_nonneg _) (by positivity)
  have mass : D h 0 ≤ 2*i := hh.2.1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi : (h:ℝ) ≤ i) (by norm_num))
  have c : |D h z-D h y| ≤ 8*i*(2*v*|x-y|) := by
    apply ((sub z hz).2.2.2 y py sy).trans
    have mul := mul_le_mul mass (mul_le_mul_of_nonneg_left dev (by norm_num : (0:ℝ) ≤ 4))
      (by positivity) (by positivity)
    exact mul.trans (by linarith)
  have a0 : |(|g y|)-D h y| ≤ 4 := by rwa [abs_sub_comm]
  have b : |g z-s*D h z| ≤ 4+(W+8*i)*(2*v*|x-y|) := by
    have b1 := (dg z hz y hy).trans (mul_le_mul_of_nonneg_left dev pW)
    have b2 : |g y-s*D h y| ≤ 4 := by
      calc
        _ = |s*(|g y|-D h y)| := by rw [mul_sub,← sg]
        _ ≤ 4 := by rw [abs_mul,hs,one_mul];exact a0
    have b3 : |s*D h y-s*D h z| ≤ 8*i*(2*v*|x-y|) := by
      rw [← mul_sub,abs_mul,hs,one_mul,abs_sub_comm]; exact c
    linarith only [b1,b2,b3,abs_sub_le (g z) (g y) (s*D h z),
      abs_sub_le (g y) (s*D h y) (s*D h z)]
  change f x-s*P h x-(f y-s*P h y)=(g z-s*D h z)*(x-y) at he
  rw [show f x-f y-s*(P h x-P h y)=(g z-s*D h z)*(x-y) by linarith only [he],abs_mul]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
