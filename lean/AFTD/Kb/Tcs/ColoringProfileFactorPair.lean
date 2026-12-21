import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorDiscount
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_factor_pair

Topic: information   Node: 6e48278b0261

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For a letter of support size b≥2 let s+a be the harmonic mean of the factors s+R_i on its support, where R_i is z times the row count. Assume s,z,a>0 and the factors on the support are at most one. The harmonic mean y of ordered pair loads lies between z and a and is an integer multiple of z at b=2. With X the total letter activity, the actual count discount divided by the product is at most φ(X−ba+(b−1)y)/(s+a)^b.
-/

namespace ColoringFactor
open Finset

lemma inverse_line {s a x : ℝ} (hs : 0 < s) (ha : 0 < a) (hx : 0 < x) :
    a⁻¹ + ((s+a)/a)^2*((s+x)⁻¹-(s+a)⁻¹) ≤ x⁻¹ := by
  have h : x⁻¹-(a⁻¹+((s+a)/a)^2*((s+x)⁻¹-(s+a)⁻¹)) =
      s*(x-a)^2/(a^2*x*(s+x)) := by field_simp; ring
  rw [← sub_nonneg,h]
  positivity

lemma weighted_line {ι : Type} (B : Finset ι) (x : ι → ℝ) {s a C p : ℝ}
    (ha : 0 < s+a) (hmean : (∑ i ∈ B, (s+x i)⁻¹)*(s+a) = B.card)
    (f : ι → ℝ)
    (h : ∀ i ∈ B, C+p*((s+x i)⁻¹-(s+a)⁻¹) ≤ f i) :
    (B.card : ℝ)*C ≤ ∑ i ∈ B, f i := by
  have h1 := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    (eq_div_iff ha.ne').mpr hmean,div_eq_mul_inv,sub_self,mul_zero,add_zero] at h1
  exact h1

end ColoringFactor

open Finset in
theorem coloring_profile_factor_pair
    {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q)) (B : Fin q → Finset ι)
    (x : Fin q) (hx : x ∈ A) (hb : 2 ≤ (B x).card)
    {s z a : ℝ} (hs : 0 < s) (hz : 0 < z) (ha : 0 < a) :
    let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
    let P (pair : ι × ι) := ((A.filter (fun y => pair ∈ (B y).offDiag)).card : ℝ)*z
    let b := (B x).card
    let X := (A.card : ℝ)*z
    let D := ((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z
    (∀ i ∈ B x, s+R i ≤ 1) →
    (∑ i ∈ B x, (s+R i)⁻¹)*(s+a) = b →
    ∃ y : ℝ, z ≤ y ∧ y ≤ a ∧ (b = 2 → ∃ j : ℕ, y = j*z) ∧
      (∑ pair ∈ (B x).offDiag, (P pair)⁻¹)*y = (b : ℝ)*(b-1 : ℝ) ∧
      ColoringHarmonic.phi D / (∏ i ∈ B x, (s+R i)) ≤
      ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y) / (s+a)^b := by
  intro R P b X D hlim hmean
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : 0 < (b : ℝ)-1 := by linarith
  have hcap (i) (hi : i ∈ B x) : R i ≤ 1-s := by linarith only [hlim _ hi]
  obtain ⟨a',y,hzy,hya,_,hint,ha',hy,_⟩ := coloring_profile_pair_charge A B x hx hb hs hz
    (show s+(1-s) ≤ 1 by linarith) hcap
  have hpos (i) (hi : i ∈ B x) : z ≤ R i :=
    le_mul_of_one_le_left hz.le (by exact_mod_cast
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ : 0 < (A.filter (fun y => i ∈ B y)).card))
  have hpos' (i) (hi : i ∈ B x) := hz.trans_le (hpos i hi)
  have haa : a' ≤ a := by
    have hi := ColoringFactor.weighted_line (B x) R (add_pos hs ha) hmean (fun i => (R i)⁻¹)
      (fun i h => ColoringFactor.inverse_line hs ha (hpos' i h))
    change (b : ℝ)*a⁻¹ ≤ ∑ i ∈ B x, (R i)⁻¹ at hi
    rw [← div_eq_mul_inv,div_le_iff₀ ha] at hi
    have hs' : 0 < ∑ i ∈ B x, (R i)⁻¹ :=
      sum_pos (fun i h => inv_pos.mpr (hpos' i h)) (card_pos.mp (by omega))
    apply le_of_mul_le_mul_left _ hs'
    rw [ha']
    exact hi
  have hpp (pair) (hi : pair ∈ (B x).offDiag) : z ≤ P pair :=
    le_mul_of_one_le_left hz.le (by exact_mod_cast
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ :
        0 < (A.filter (fun y => pair ∈ (B y).offDiag)).card))
  have hoff : 0 < (B x).offDiag.card := by
    have : (0 : ℝ) < (B x).offDiag.card := by
      rw [ColoringPairs.off_card]; exact mul_pos hb0 hb1
    exact_mod_cast this
  have hPR (p) (_ : p ∈ (B x).offDiag) : P p ≤ R p.1 := by
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact_mod_cast card_le_card (show A.filter (fun y => p ∈ (B y).offDiag) ⊆
      A.filter (fun y => p.1 ∈ B y) from fun y hy => mem_filter.mpr
      ⟨(mem_filter.mp hy).1,(mem_offDiag.mp (mem_filter.mp hy).2).1⟩)
  obtain ⟨y',_,_,hy',hpy⟩ := ColoringPairs.average (B x).offDiag hoff P hz hpp
    (fun p hp => (hPR p hp).trans (hcap p.1 (mem_offDiag.mp hp).1))
  rw [ColoringPairs.off_card] at hy' hpy
  have hps : 0 < ∑ p ∈ (B x).offDiag, (P p)⁻¹ :=
    sum_pos (fun p hp => inv_pos.mpr (hz.trans_le (hpp p hp))) (card_pos.mp hoff)
  have hyy : y' = y := mul_left_cancel₀ hps.ne' (hy'.trans hy.symm)
  rw [hyy] at hpy
  have hrep : X - (∑ i ∈ B x, R i) +
      (∑ p ∈ (B x).offDiag, P p)/(b : ℝ) ≤ D :=
    coloring_profile_repeated_incidence A B (B x) hb hz
  have hgap : X+(b-1 : ℝ)*y - (∑ i ∈ B x, R i) ≤ D := by
    have hlo : ((b : ℝ)-1)*y ≤ (∑ p ∈ (B x).offDiag, P p)/(b : ℝ) := by
      rw [le_div_iff₀ hb0]
      change (b : ℝ)*((b : ℝ)-1)*y ≤ _ at hpy
      linarith only [hpy]
    linarith only [hrep,hlo]
  refine ⟨y,hzy,hya.trans haa,hint,hy,?_⟩
  rw [show X-b*a+(b-1 : ℝ)*y = X+(b-1 : ℝ)*y - b*a by ring]
  exact coloring_profile_factor_discount (B x) (by omega) R hs ha hpos' hlim hmean hgap
