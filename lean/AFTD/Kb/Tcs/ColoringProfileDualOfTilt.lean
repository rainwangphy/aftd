import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileChordMonotone
import AFTD.Kb.Tcs.ColoringProfileActivityCeiling
import AFTD.Kb.Tcs.ColoringProfileTiltSpend
import AFTD.Kb.Tcs.ColoringProfileDualOfAlgebraic
import AFTD.Kb.Tcs.ColoringProfileDualRadial
import AFTD.Kb.Tcs.ColoringProfileIntegerResidual
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.M

/-!
# coloring_profile_dual_of_tilt

Topic: information   Node: 32102b0f34c1

Provenance: helper lemma. Eliminating total residual activity from the sufficient price test for coloring_profile_shared_budget, toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

At positive activity z with cz<1, the two-interval tilt test implies the integer dual test. For each core size and incidence count a cut partitions the possible positive residual counts. Each nonempty interval has a common secant bound D, residual budget B and linear charges r,w,d,L. Each proper support size uses its incidence ceiling U and either the product cap or the rational discount inequality for all v between zero and U.
-/

def coloring_profile_tilt_test (t c : ℕ) (z : ℝ) : Prop :=
  ∀ k m : ℕ, k < c → 2 ≤ m → m ≤ t*(c-k) →
    let s := 1-((c : ℝ)-k)*z
    let M := (m : ℝ)*z
    ∃ cut : ℕ, cut ≤ m/2 ∧
    ∀ lo hi : ℕ, (lo = 1 ∧ hi = cut ∨ lo = cut+1 ∧ hi = m/2) → lo ≤ hi →
    ∃ (j : ℕ) (D B r w d L : ℝ), 0 < j ∧ (c-k ≤ j ∨ hi ≤ j) ∧
      0 < D ∧ D^j*s^m ≤ (s^t)^j*(s+j*z)^m ∧
      B ≤ 1 - (k : ℝ)*z/D ∧ 0 ≤ r ∧ 0 ≤ w ∧ 0 ≤ L ∧
      r*t+w*((t : ℝ)*(t-1 : ℝ))+d*M < B ∧
      ∀ b : ℕ, 2 ≤ b → b < t → b+2*(lo-1) ≤ m → m ≤ b+(t-1)*(hi-1) →
        let U := min (hi*z) ((M-((b : ℝ)-2)*z)/2)
        ∀ a y : ℝ, z ≤ y → y ≤ a → a ≤ j*z → a ≤ U → (b = 2 → ∃ i : ℕ, y = i*z) →
          let H := (b : ℝ)*a-((b : ℝ)-1)*y
          let G := r*(b/a)+w*((b : ℝ)*(b-1 : ℝ)/y)+L*B+d*b
          let T := max D ((ColoringInteger.W s z a)^b)
          (1+L*U ≤ G*T) ∨ (∀ v : ℝ, 0 ≤ v → v ≤ U →
            let C := 1+L*min U (v+H)
            C ≤ G*T ∨ C*ColoringRational.upper v ≤ G*(s+a)^b)

namespace ColoringTilt

lemma point {b : ℕ} {s z a y E D L G U X : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hD : 0 < D) (hDE : D ≤ E) (hL : 0 ≤ L)
    (hb : 2 ≤ b) (hya : y ≤ a) (hX : 0 ≤ X) (hXU : X ≤ U) :
    let H := (b : ℝ)*a-((b : ℝ)-1)*y
    let T := max D ((ColoringInteger.W s z a)^b)
    ((1+L*U ≤ G*T) ∨ (∀ v : ℝ, 0 ≤ v → v ≤ U →
      let C := 1+L*min U (v+H)
      C ≤ G*T ∨ C*ColoringRational.upper v ≤ G*(s+a)^b)) →
      min (ColoringHarmonic.phi (X-b*a+((b : ℝ)-1)*y)/(s+a)^b)
        (min (1/(ColoringInteger.W s z a)^b) (1/E)) ≤ G/(1+L*X) := by
  intro H T h
  have hU := hX.trans hXU
  have h1 : 0 < 1+L*X := by positivity
  have hw := pow_pos (ColoringInteger.pos hs z ha) b
  have hT : 0 < T := hD.trans_le (le_max_left _ _)
  have cap (hc : 1+L*X ≤ G*T) :
      min (1/(ColoringInteger.W s z a)^b) (1/E) ≤ G/(1+L*X) := by
    refine le_trans (b := 1/T) ?_ ((div_le_div_iff₀ hT h1).mpr (by simpa using hc))
    rcases le_total D ((ColoringInteger.W s z a)^b) with he|he
    · rw [show T = _ from max_eq_right he]
      exact min_le_left _ _
    rw [show T = _ from max_eq_left he]
    exact (min_le_right _ _).trans (one_div_le_one_div_of_le hD hDE)
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hH : 0 ≤ H := by
    unfold H
    nlinarith only [mul_nonneg (show 0 ≤ (b : ℝ)-1 by linarith) (sub_nonneg.mpr hya),ha]
  let v := max (X-H) 0
  have hv : 0 ≤ v := le_max_right _ _
  have hvu : v ≤ U := max_le (by linarith only [hXU,hH]) hU
  have hm : X ≤ min U (v+H) := le_min hXU (by linarith only [show X-H ≤ v from le_max_left _ _])
  rcases h with h|h
  · exact (min_le_right _ _).trans (cap ((add_le_add_right (mul_le_mul_of_nonneg_left hXU hL) 1).trans h))
  have hle := add_le_add_right (mul_le_mul_of_nonneg_left hm hL) 1
  rcases h v hv hvu with hc|hc
  · exact (min_le_right _ _).trans (cap (hle.trans hc))
  refine (min_le_left _ _).trans ((div_le_div_iff₀ (by positivity) h1).mpr ?_)
  rw [mul_comm,show X-b*a+((b : ℝ)-1)*y = X-H by unfold H; ring]
  have hp : ColoringHarmonic.phi (X-H) ≤ ColoringRational.upper v := by
    apply (coloring_profile_rational_discount _).trans
    simp [ColoringRational.upper,v]
  exact (mul_le_mul hle hp (ColoringRadial.phi_nonneg _) (h1.le.trans hle)).trans hc

end ColoringTilt

theorem coloring_profile_dual_of_tilt {t c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
    (htest : coloring_profile_tilt_test t c z) :
    coloring_profile_integer_dual_test t c z := by
  intro k n m hk hn hm hm' hm'' s X M u E
  have hM : 0 ≤ M := by unfold M; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hs : 0 < s := by
    unfold s
    nlinarith only [hcz,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]
  have hu : 0 < u := by
    unfold u
    have hck : (k : ℝ) < c := by exact_mod_cast hk
    have hX' : 0 < X := by unfold X; positivity
    exact lt_min (by have := sub_pos.mpr hck; positivity) hX'
  obtain ⟨cut,hcut,hbr⟩ := htest k m hk (by omega) hm''
  obtain ⟨lo,hi,hlo,hhi,hrange⟩ : ∃ lo hi : ℕ, lo ≤ n ∧ n ≤ hi ∧
      (lo = 1 ∧ hi = cut ∨ lo = cut+1 ∧ hi = m/2) := by
    by_cases hh : n ≤ cut
    · exact ⟨1,cut,hn,hh,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨cut+1,m/2,by omega,by omega,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨j,D,B,r,w,d,L,hj,hbound,hD,hpow,hB,hr,hw,hL,hbudget,ht⟩ :=
    hbr lo hi hrange (hlo.trans hhi)
  have huj : u ≤ (j : ℝ)*z := by
    rcases hbound with h|h
    · apply le_trans (min_le_left _ _)
      apply mul_le_mul_of_nonneg_right _ hz.le
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast h
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n ≤ j by omega) : (n : ℝ) ≤ j) hz.le)
  have hDE : D ≤ E :=
    (ColoringRational.chord_comparison hs hz hj hD hpow).trans
      (coloring_profile_chord_monotone t hs hu huj hM)
  have hE := hD.trans_le hDE
  have h1 : 0 < 1+L*X := by positivity
  refine ⟨r/(1+L*X),w/(1+L*X),L*B/(1+L*X),d/(1+L*X),
    div_nonneg hr h1.le,div_nonneg hw h1.le,?_,?_⟩
  · have hpay := coloring_profile_tilt_spend hL hX hbudget
    have hle : (k : ℝ)*z/E ≤ (k : ℝ)*z/D :=
      div_le_div_of_nonneg_left (by positivity) hD hDE
    change B ≤ 1 - (k : ℝ)*z/D at hB
    change r*t+w*((t : ℝ)*(t-1 : ℝ))+d*M < B at hbudget
    unfold M at *
    linarith only [hpay,hle,hB]
  intro b hb hbt hbn htn a y hzy hya hab hint
  have hXU : X ≤ min (hi*z) ((M-((b : ℝ)-2)*z)/2) :=
    le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhi) hz.le)
      (coloring_profile_activity_ceiling hn hz hbn)
  have haU := hab.trans ((min_le_right _ _).trans hXU)
  have htest' := ht b hb hbt (by omega)
    (htn.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hhi 1)) _))
    a y hzy hya (hab.trans huj) haU hint
  refine (ColoringTilt.point hs (hz.trans_le (hzy.trans hya)) hD hDE hL hb hya hX hXU htest').trans ?_
  exact le_of_eq (by ring)
