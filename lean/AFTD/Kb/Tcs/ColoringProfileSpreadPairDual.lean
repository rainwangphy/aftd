import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileSpreadProduct
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct

/-!
# coloring_profile_spread_pair_dual

Topic: information   Node: 6b4c6d2310a3

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For supports of size b≥2 in a finite row family F, let x have price z/product(s+R_i) and discount φ at z times its count of disjoint supports. Here R_i is the row count times z, bounded by u≤v with s+u≤1. Let X be the total letter activity and M total incidence activity. Each product is at least D>0. If rb/a+wb(b−1)/y+l+mb majorizes the stated minimum of the harmonic price, the integer cap and the cap from D and outside load at every z≤y≤a≤u with y integral in units z when b=2, the sum of discounted prices is at most r|F|+w|F|(|F|−1)+lX+mM. The row and pair charges r,w are nonnegative.
-/

open Finset in
theorem coloring_profile_spread_pair_dual
    {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q)) (B : Fin q → Finset ι)
    (F : Finset ι) (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card)
    {s z u D : ℝ} (hs : 0 < s) (hz : 0 < z) (hu : s+u ≤ 1) (hd : 0 < D)
    (hcap : ∀ i ∈ F, ((A.filter (fun y => i ∈ B y)).card : ℝ)*z ≤ u)
    (v : ℝ) (hv : u ≤ v) (p : Fin q → ℝ)
    (hprice : ∀ x ∈ A, p x = z / ∏ i ∈ B x, (s + ((A.filter (fun y => i ∈ B y)).card : ℝ)*z))
    (hD : ∀ x ∈ A, D ≤ ∏ i ∈ B x, (s + ((A.filter (fun y => i ∈ B y)).card : ℝ)*z))
    (r w l m : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    let X := (A.card : ℝ)*z
    let M := ∑ x ∈ A, ((B x).card : ℝ)*z
    let cost := ∑ x ∈ A, p x * ColoringHarmonic.phi
      (((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z)
    (∀ x ∈ A, ∀ a y : ℝ, z ≤ y → y ≤ a → a ≤ u → ((B x).card = 2 → ∃ j : ℕ, y = j*z) →
      let b := (B x).card
      min (ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y) / (s+a)^b) (min (1/(ColoringInteger.W s z a)^b) (1/max D ((ColoringSpread.W s a F.card b M v)^b))) ≤
        r*(b/a) + w*((b : ℝ)*(b-1 : ℝ)/y) + l + m*b) →
      cost ≤ r*F.card + w*((F.card : ℝ)*(F.card-1 : ℝ)) + l*X + m*M := by
  intro X M cost htest
  let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
  let P (pair : ι × ι) := ((A.filter (fun y => pair ∈ (B y).offDiag)).card : ℝ)*z
  let f (x) := z * ∑ i ∈ B x, (R i)⁻¹
  let g (x) := z * ∑ p ∈ (B x).offDiag, (P p)⁻¹
  have h1 : ∑ x ∈ A, f x ≤ F.card := ColoringPairs.spend A B F hf hz
  have h2 : ∑ x ∈ A, g x ≤ (F.card : ℝ)*(F.card-1 : ℝ) := by
    rw [← ColoringPairs.off_card]
    exact ColoringPairs.spend A (fun x => (B x).offDiag) F.offDiag
      (fun x hx => offDiag_mono (hf x hx)) hz
  have hpoint (x) (hx : x ∈ A) :
      p x * ColoringHarmonic.phi (((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z) ≤
        r*f x + w*g x + l*z + m*((B x).card*z) := by
    let C := A.filter (fun y => Disjoint (B x) (B y))
    let den := ∏ i ∈ B x, (s+R i)
    have hden : 0 < den := hd.trans_le (hD x hx)
    obtain ⟨a,y,hzy,hya,hau,hint,ha,hy,hbound⟩ := coloring_profile_pair_charge A B x hx
      (hb x hx) hs hz hu (fun i hi => hcap i (hf x hx hi))
    have hval : ColoringHarmonic.phi ((C.card : ℝ)*z) ≤ 1 :=
      (ColoringPairs.anti (show 0 ≤ (C.card : ℝ)*z by positivity)).trans
        (by simp [ColoringHarmonic.phi])
    have hpos (i) (hi : i ∈ B x) : 0 < R i :=
      mul_pos (by exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ :
        0 < (A.filter (fun y => i ∈ B y)).card)) hz
    have hlim (i) (hi : i ∈ B x) : s+R i ≤ 1 :=
      (add_le_add_right (hcap i (hf x hx hi)) s).trans hu
    have haa := hz.trans_le (hzy.trans hya)
    have hprod := coloring_profile_integer_row_product (B x) R hs hz haa hpos hlim
      (fun i _ => ⟨_,rfl⟩) ha
    have hM : ∑ i ∈ F, R i = M := by
      unfold R M
      rw [ColoringPairs.count]
      exact sum_congr rfl fun x hx => by rw [inter_eq_right.mpr (hf _ hx)]
    have hspr := coloring_profile_spread_product (hf x hx)
      (card_pos.mp (by have := hb x hx; omega)) R hs haa hpos hlim
      (fun i hi => (hcap i hi).trans hv) ha
    rw [hM] at hspr
    have hcost1 : ColoringHarmonic.phi ((C.card : ℝ)*z)/den ≤
        r*((B x).card/a) + w*((B x).card*((B x).card-1 : ℝ)/y) + l + m*(B x).card := by
      apply le_trans _ (htest x hx a y hzy hya hau hint)
      exact le_min hbound (le_min
          (div_le_div₀ zero_le_one hval (pow_pos (ColoringInteger.pos hs z haa) _) hprod)
          (div_le_div₀ zero_le_one hval (hd.trans_le (le_max_left _ _)) (max_le (hD x hx) hspr)))
    have hF : f x = z*((B x).card/a) := by
      unfold f
      congr 1
      exact (eq_div_iff (hz.trans_le (hzy.trans hya)).ne').mpr ha
    have hG : g x = z*((B x).card*((B x).card-1 : ℝ)/y) := by
      unfold g
      congr 1
      exact (eq_div_iff (hz.trans_le hzy).ne').mpr hy
    rw [hF,hG,hprice x hx]
    change z/den * ColoringHarmonic.phi ((C.card : ℝ)*z) ≤ _
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hcost1 hz.le]
  refine (sum_le_sum hpoint).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold X M
  linarith only [mul_le_mul_of_nonneg_left h1 hr,mul_le_mul_of_nonneg_left h2 hw]
