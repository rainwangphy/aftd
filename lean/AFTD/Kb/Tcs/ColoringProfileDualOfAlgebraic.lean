import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIntegerResidual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct
import AFTD.Kb.Tcs.M

/-!
# coloring_profile_dual_of_algebraic

Topic: information   Node: 4399a146d41b

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For naturals t,c and real z>0 with cz<1, the algebraic test coloring_profile_algebraic_test t c z implies the row and pair test coloring_profile_integer_dual_test t c z.
-/

def coloring_profile_algebraic_test (t c : ℕ) (z : ℝ) : Prop :=
  ∀ k n m : ℕ, k < c → 1 ≤ n → 2*n ≤ m → m ≤ (t-1)*n → m ≤ t*(c-k) →
    let s := 1-((c : ℝ)-k)*z
    let X := (n : ℝ)*z
    let M := (m : ℝ)*z
    let v := min (c-k) n
    let u := (v : ℝ)*z
    ∃ (N : ℕ) (D r w l d : ℝ), 1 ≤ N ∧ 0 < D ∧
      D^v*s^m ≤ (s^t)^v*(s+u)^m ∧ 0 ≤ r ∧ 0 ≤ w ∧
      (k : ℝ)*z/D + r*t + w*((t : ℝ)*(t-1 : ℝ)) + l*X + d*M < 1 ∧
      ∀ b : ℕ, 2 ≤ b → b < t → b + 2*(n-1) ≤ m → m ≤ b+(t-1)*(n-1) →
        let Z := if b = 2 then z else z/N
        ∀ j : ℕ, 1 ≤ j →
          let A := (j : ℝ)*Z
          let B := if b = 2 then A else A+Z
          z ≤ A → ∀ a : ℝ, z ≤ a → a ≤ u → A ≤ a →
            min (ColoringRational.upper (X-b*a+(b-1 : ℝ)*A) / (s+a)^b) (min (1/(ColoringInteger.W s z a)^b) (1/D)) ≤
              r*(b/a) + w*((b : ℝ)*(b-1 : ℝ)/B) + l + d*b

namespace ColoringRational

lemma chord_comparison {s z D : ℝ} {t m v : ℕ}
    (hs : 0 < s) (hz : 0 < z) (hv : 0 < v) (hD : 0 < D)
    (hpow : D^v*s^m ≤ (s^t)^v*(s+v*z)^m) :
    D ≤ Real.exp ((t : ℝ)*Real.log s +
      (m : ℝ)*z*((Real.log (s+v*z)-Real.log s)/(v*z))) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at h
  rw [← Real.log_le_log_iff hD (Real.exp_pos _),Real.log_exp]
  apply le_of_mul_le_mul_left _ hv'
  rw [mul_add,show (v : ℝ)*((m : ℝ)*z*((Real.log (s+v*z)-Real.log s)/(v*z))) =
    (m : ℝ)*(Real.log (s+v*z)-Real.log s) by field_simp]
  linarith only [h]

lemma band {b N : ℕ} {y z : ℝ} (hn : 1 ≤ N) (hz : 0 < z) (hy : z ≤ y)
    (hj : b = 2 → ∃ j : ℕ, y = j*z) :
    let Z := if b = 2 then z else z/N
    ∃ j : ℕ, 1 ≤ j ∧ z ≤ (j : ℝ)*Z ∧ (j : ℝ)*Z ≤ y ∧ y ≤ (if b = 2 then j*Z else j*Z+Z) := by
  intro Z
  by_cases hb : b = 2
  · obtain ⟨j,rfl⟩ := hj hb
    have hj' : 1 ≤ j := by
      by_contra! h
      rw [show j = 0 by omega,Nat.cast_zero,zero_mul] at hy
      exact hz.not_ge hy
    exact ⟨j,hj',by simpa [Z,hb] using hy,by simp [Z,hb],by simp [Z,hb]⟩
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hZ : 0 < Z := by
    rw [show Z = z/N by simp [Z,hb]]
    exact div_pos hz (zero_lt_one.trans_le hn')
  have hzy : Z ≤ y := by
    rw [show Z = z/N by simp [Z,hb]]
    exact (div_le_self hz.le hn').trans hy
  have h1 : 1 ≤ y/Z := (one_le_div hZ).mpr hzy
  have he : (N : ℝ)*Z = z := by
    have hn0 : (0 : ℝ) < N := zero_lt_one.trans_le hn'
    rw [show Z = z/N by simp [Z,hb]]
    field_simp
  have hN : N ≤ ⌊y/Z⌋₊ := Nat.le_floor ((le_div_iff₀ hZ).mpr (he.trans_le hy))
  have hNz := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN : (N : ℝ) ≤ (⌊y/Z⌋₊ : ℝ)) hZ.le
  refine ⟨⌊y/Z⌋₊,hn.trans hN,he.symm.trans_le hNz,
    (le_div_iff₀ hZ).mp (Nat.floor_le (zero_le_one.trans h1)),?_⟩
  rw [if_neg hb]
  simpa only [add_mul,one_mul] using
    ((div_lt_iff₀ hZ).mp (Nat.lt_floor_add_one (y/Z))).le

end ColoringRational

theorem coloring_profile_dual_of_algebraic {t c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : c*z < 1)
    (htest : coloring_profile_algebraic_test t c z) :
    coloring_profile_integer_dual_test t c z := by
  intro k n m hk hn hm hm' hm'' s X M u E
  let v := min (c-k) n
  have hv : 0 < v := lt_min (Nat.sub_pos_of_lt hk) hn
  have hs : 0 < s := by
    unfold s
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hz.le]
  have hu : u = (v : ℝ)*z := by
    unfold u X v
    rw [Nat.cast_min,Nat.cast_sub hk.le,min_mul_of_nonneg _ _ hz.le]
  obtain ⟨N,D,r,w,l,d,hN,hD,hpow,hr,hw,hsum,hbound⟩ := htest k n m hk hn hm hm' hm''
  have hDE : D ≤ E := by
    unfold E M
    rw [hu]
    exact ColoringRational.chord_comparison hs hz hv hD hpow
  refine ⟨r,w,l,d,hr,hw,?_,?_⟩
  · have hcore : (k : ℝ)*z/E ≤ (k : ℝ)*z/D :=
      div_le_div_of_nonneg_left (by positivity) hD hDE
    exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add (add_le_add hcore le_rfl) le_rfl) le_rfl) le_rfl) hsum
  intro b hb hb' hb1 hb2 a y hy hya ha hj
  let Z := if b = 2 then z else z/N
  obtain ⟨j,hj',hzlo,hlo,hhi⟩ := ColoringRational.band hN hz hy hj
  let A := (j : ℝ)*Z
  let B := if b = 2 then A else A+Z
  have hA : A ≤ y := hlo
  have hB : y ≤ B := hhi
  have h1 := hbound b hb hb' hb1 hb2 j hj' hzlo a (hy.trans hya) (by rwa [← hu]) (hA.trans hya)
  have hb0 : (0 : ℝ) ≤ b-1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have ha' := hz.trans_le (hy.trans hya)
  have hcost : ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y) ≤
      ColoringRational.upper (X-b*a+(b-1 : ℝ)*A) :=
    (ColoringPairs.anti (add_le_add (le_refl (X-b*a))
      (mul_le_mul_of_nonneg_left hA hb0))).trans (coloring_profile_rational_discount _)
  have hright : (b : ℝ)*(b-1 : ℝ)/B ≤ (b : ℝ)*(b-1 : ℝ)/y :=
    div_le_div_of_nonneg_left (by positivity) (hz.trans_le hy) hB
  exact le_trans (min_le_min (div_le_div_of_nonneg_right hcost (by positivity))
    (min_le_min le_rfl (one_div_le_one_div_of_le hD hDE))) (le_trans h1
      (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hright hw))
        le_rfl) le_rfl))
