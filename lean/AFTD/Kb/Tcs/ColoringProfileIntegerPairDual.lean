import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_integer_pair_dual

Topic: information   Node: a2ca1443d827

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let A ⊆ Fin q have supports B(x) of size b≥2 inside t=|F| rows. Give each letter activity z>0 and let R(i) be the total activity in row i, with R(i)≤u, s>0 and s+u≤1. Let p(x)=z divided by the product of s+R(i) over B(x), suppose z≤p(x) and each product is at least D>0. Let X=z|A|, M=z times total incidences and φ(v)=(1−exp(−v))/v for positive v and 1 otherwise. For real r,w≥0 and real l,m suppose for each support size b occurring and z≤y≤a≤u with y an integer multiple of z when b=2, the minimum of φ(X−ba+(b−1)y)/(s+a)^b, (s+a+s max(0,3z−a−2z²/a))^(−b) and 1/D is at most rb/a + wb(b−1)/y + l + mb. Then the sum over x of p(x) times φ of the total price on supports disjoint from B(x) is at most rt + wt(t−1)+lX+mM.
-/

open Finset in
theorem coloring_profile_integer_pair_dual
    {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q)) (B : Fin q → Finset ι)
    (F : Finset ι) (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card)
    {s z u D : ℝ} (hs : 0 < s) (hz : 0 < z) (hu : s+u ≤ 1) (hd : 0 < D)
    (hcap : ∀ i ∈ F, ((A.filter (fun y => i ∈ B y)).card : ℝ)*z ≤ u)
    (p : Fin q → ℝ) (hp : ∀ x ∈ A, z ≤ p x)
    (hprice : ∀ x ∈ A, p x = z / ∏ i ∈ B x, (s + ((A.filter (fun y => i ∈ B y)).card : ℝ)*z))
    (hD : ∀ x ∈ A, D ≤ ∏ i ∈ B x, (s + ((A.filter (fun y => i ∈ B y)).card : ℝ)*z))
    (r w l m : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    let X := (A.card : ℝ)*z
    let M := ∑ x ∈ A, ((B x).card : ℝ)*z
    let cost := ∑ x ∈ A, p x * ColoringHarmonic.phi
      (∑ y ∈ A.filter (fun y => Disjoint (B x) (B y)), p y)
    (∀ x ∈ A, ∀ a y : ℝ, z ≤ y → y ≤ a → a ≤ u → ((B x).card = 2 → ∃ j : ℕ, y = j*z) →
      let b := (B x).card
      min (ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y) / (s+a)^b) (min (1/(ColoringInteger.W s z a)^b) (1/D)) ≤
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
      p x * ColoringHarmonic.phi (∑ y ∈ A.filter (fun y => Disjoint (B x) (B y)), p y) ≤
        r*f x + w*g x + l*z + m*((B x).card*z) := by
    let C := A.filter (fun y => Disjoint (B x) (B y))
    let den := ∏ i ∈ B x, (s+R i)
    have hden : 0 < den := hd.trans_le (hD x hx)
    obtain ⟨a,y,hzy,hya,hau,hint,ha,hy,hbound⟩ := coloring_profile_pair_charge A B x hx
      (hb x hx) hs hz hu (fun i hi => hcap i (hf x hx hi))
    have hsum : (C.card : ℝ)*z ≤ ∑ y ∈ C, p y := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun y hy => hp y (mem_filter.mp hy).1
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
    have hcost1 : ColoringHarmonic.phi (∑ y ∈ C, p y)/den ≤
        r*((B x).card/a) + w*((B x).card*((B x).card-1 : ℝ)/y) + l + m*(B x).card := by
      apply le_trans _ (htest x hx a y hzy hya hau hint)
      exact (div_le_div_of_nonneg_right (ColoringPairs.anti hsum) hden.le).trans
        (le_min hbound (le_min
          (div_le_div₀ zero_le_one hval (pow_pos (ColoringInteger.pos hs z haa) _) hprod)
          (div_le_div₀ zero_le_one hval hd (hD x hx))))
    have hF : f x = z*((B x).card/a) := by
      unfold f
      congr 1
      exact (eq_div_iff (hz.trans_le (hzy.trans hya)).ne').mpr ha
    have hG : g x = z*((B x).card*((B x).card-1 : ℝ)/y) := by
      unfold g
      congr 1
      exact (eq_div_iff (hz.trans_le hzy).ne').mpr hy
    rw [hF,hG,hprice x hx]
    change z/den * ColoringHarmonic.phi (∑ y ∈ C, p y) ≤ _
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left hcost1 hz.le]
  refine (sum_le_sum hpoint).trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold X M
  linarith only [mul_le_mul_of_nonneg_left h1 hr,mul_le_mul_of_nonneg_left h2 hw]
