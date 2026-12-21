import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileRepeatedIncidence
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# coloring_profile_pair_charge

Topic: information   Node: cdc59549687e

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Assign a finite set of rows B(x) to each letter and let x belong to A ⊆ Fin q with b=|B(x)|≥2. Write R and P for row and distinct ordered row-pair loads in A at activity z>0. Let s>0 and suppose R≤u on B(x) with s+u≤1. Let X=z|A| and D=z times the count of letters of A with support disjoint from B(x). There exist harmonic means a and y of the row and ordered pair loads on B(x), so multiplying each sum of inverse loads by its mean gives b and b(b−1) respectively. They satisfy z≤y≤a≤u, and for b=2 the pair load y is an integer multiple of z. With φ(v)=(1−exp(−v))/v for v>0 and 1 otherwise, φ(D) divided by the product over B(x) of s+R is at most φ(X−ba+(b−1)y)/(s+a)^b.
-/

namespace ColoringPairs
open Finset

lemma average {ι : Type} (S : Finset ι) (hs : 0 < S.card) (a : ι → ℝ)
    {z M : ℝ} (hz : 0 < z) (ha : ∀ i ∈ S, z ≤ a i) (hm : ∀ i ∈ S, a i ≤ M) :
    ∃ H : ℝ, z ≤ H ∧ H ≤ M ∧ (∑ i ∈ S, (a i)⁻¹)*H = S.card ∧
      (S.card : ℝ)*H ≤ ∑ i ∈ S, a i := by
  let V := ∑ i ∈ S, (a i)⁻¹
  have hpos (i) (hi : i ∈ S) := hz.trans_le (ha i hi)
  have hv : 0 < V := sum_pos (fun i hi => inv_pos.mpr (hpos i hi)) (card_pos.mp hs)
  let H := (S.card : ℝ) / V
  have he : (∑ i ∈ S, (a i)⁻¹)*H = S.card := mul_div_cancel₀ _ hv.ne'
  refine ⟨H,?_,?_,he,?_⟩
  · apply le_of_mul_le_mul_left _ hv
    unfold V
    rw [he,sum_mul]
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans (by simp)
    intro i hi
    exact (inv_mul_le_iff₀ (hpos i hi)).mpr (by simpa using ha i hi)
  · apply le_of_mul_le_mul_left _ hv
    unfold V
    rw [he,sum_mul]
    refine le_trans (show (S.card : ℝ) ≤ (∑ _i ∈ S, (1 : ℝ)) by simp)
      (sum_le_sum (fun i hi => ?_))
    exact (le_inv_mul_iff₀ (hpos i hi)).mpr (by simpa using hm i hi)
  have hh (i) (hi : i ∈ S) : 2*H ≤ a i + (a i)⁻¹*H^2 := by
    have := hpos i hi
    field_simp
    nlinarith [sq_nonneg (a i-H)]
  have hl := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul,sq,← mul_assoc _ H H,he] at hl
  linarith only [hl]

lemma harmonic_on {ι : Type} (S : Finset ι) (hs : 0 < S.card) (a : ι → ℝ) (s X H : ℝ)
    (hs0 : 0 < s) (ha : ∀ i ∈ S, 0 < a i) (hmax : ∀ i ∈ S, s+a i ≤ 1)
    (hH : 0 < H) (hmean : (∑ i ∈ S, (a i)⁻¹)*H = S.card) :
    ColoringHarmonic.phi (X - ∑ i ∈ S, a i) / (∏ i ∈ S, (s+a i)) ≤
      ColoringHarmonic.phi (X - S.card*H) / (s+H)^S.card := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hadd (f : ι → ℝ) : (∑ j, f (e j)) = ∑ i ∈ S, f i := by
    simpa [sum_attach] using e.sum_comp (fun i : S => f i)
  have hmul (f : ι → ℝ) : (∏ j, f (e j)) = ∏ i ∈ S, f i := by
    simpa [prod_attach] using e.prod_comp (fun i : S => f i)
  have hu := coloring_profile_harmonic_charge hs (fun j => a (e j)) s X H hs0
    (fun j => ha _ (e j).property) (fun j => hmax _ (e j).property) hH
    (by rw [hadd (fun i => (a i)⁻¹),hmean])
  dsimp only at hu
  rw [hadd a,hmul (fun i => s+a i)] at hu
  exact hu

lemma anti : Antitone ColoringHarmonic.phi := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [ColoringHarmonic.phi,ColoringHarmonic.phi,if_pos hx]
    split
    · exact le_rfl
    next hy =>
      rw [div_le_iff₀ (by linarith : 0 < y)]
      linarith only [Real.add_one_le_exp (-y)]
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hxy
  rw [ColoringHarmonic.phi,if_neg hy'.not_ge,ColoringHarmonic.phi,if_neg hx]
  have hh := convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ (-y))
      (Set.mem_univ (-x)) (by linarith) (by linarith) (by linarith)
  simp only [Real.exp_zero,sub_zero,div_neg,← neg_div,neg_sub] at hh
  exact hh

end ColoringPairs

namespace ColoringPairs
open Finset

lemma two {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q)) (B : Fin q → Finset ι)
    (U : Finset ι) (hu : U.card = 2) {z y : ℝ} (hy : 0 < y)
    (hmean : (∑ p ∈ U.offDiag, (((A.filter (fun x => p ∈ (B x).offDiag)).card : ℝ)*z)⁻¹)*y
      = (U.card : ℝ)*(U.card-1 : ℝ)) :
    ∃ j : ℕ, y = j*z := by
  obtain ⟨i,j,hij,hU⟩ := card_eq_two.mp hu
  let V := A.filter (fun x => i ∈ B x ∧ j ∈ B x)
  refine ⟨V.card,?_⟩
  have he (p) (hp : p ∈ U.offDiag) :
      A.filter (fun x => p ∈ (B x).offDiag) = V := by
    obtain ⟨k,l⟩ := p
    rw [hU] at hp
    simp only [mem_offDiag,mem_insert,mem_singleton] at hp
    ext x
    simp only [V,mem_filter,mem_offDiag]
    grind
  rw [sum_congr rfl (fun p hp => congrArg (fun S : Finset (Fin q) => ((S.card : ℝ)*z)⁻¹)
      (he p hp)),sum_const,nsmul_eq_mul,off_card,hu] at hmean
  push_cast at hmean
  have hh : ((V.card : ℝ)*z)⁻¹ * y = 1 := by linarith only [hmean]
  have hne : (V.card : ℝ)*z ≠ 0 := by
    intro h
    simp [h] at hh
  have hq := congrArg (fun v : ℝ => (V.card : ℝ)*z*v) hh
  rwa [← mul_assoc,mul_inv_cancel₀ hne,one_mul,mul_one] at hq

end ColoringPairs

open Finset in
theorem coloring_profile_pair_charge
    {q : ℕ} {ι : Type} [DecidableEq ι] (A : Finset (Fin q)) (B : Fin q → Finset ι)
    (x : Fin q) (hx : x ∈ A) (hb : 2 ≤ (B x).card)
    {s z u : ℝ} (hs : 0 < s) (hz : 0 < z) (hu : s+u ≤ 1)
    (hcap : ∀ i ∈ B x, ((A.filter (fun y => i ∈ B y)).card : ℝ)*z ≤ u) :
    let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
    let P (pair : ι × ι) := ((A.filter (fun y => pair ∈ (B y).offDiag)).card : ℝ)*z
    let b := (B x).card
    let X := (A.card : ℝ)*z
    let D := ((A.filter (fun y => Disjoint (B x) (B y))).card : ℝ)*z
    ∃ a y : ℝ, z ≤ y ∧ y ≤ a ∧ a ≤ u ∧ (b = 2 → ∃ j : ℕ, y = j*z) ∧
      (∑ i ∈ B x, (R i)⁻¹)*a = b ∧ (∑ pair ∈ (B x).offDiag, (P pair)⁻¹)*y = (b : ℝ)*(b-1 : ℝ) ∧
      ColoringHarmonic.phi D / (∏ i ∈ B x, (s+R i)) ≤
      ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y) / (s+a)^b := by
  intro R P b X D
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : 0 < (b : ℝ)-1 := by linarith
  have hpos (i) (hi : i ∈ B x) : z ≤ R i :=
    le_mul_of_one_le_left hz.le (by exact_mod_cast
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ : 0 < (A.filter (fun y => i ∈ B y)).card))
  have hpp (pair) (hi : pair ∈ (B x).offDiag) : z ≤ P pair :=
    le_mul_of_one_le_left hz.le (by exact_mod_cast
      (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ :
        0 < (A.filter (fun y => pair ∈ (B y).offDiag)).card))
  have hPR (p) (_ : p ∈ (B x).offDiag) : P p ≤ R p.1 := by
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact_mod_cast card_le_card (show A.filter (fun y => p ∈ (B y).offDiag) ⊆
      A.filter (fun y => p.1 ∈ B y) from fun y hy => mem_filter.mpr
      ⟨(mem_filter.mp hy).1,(mem_offDiag.mp (mem_filter.mp hy).2).1⟩)
  have hoff : 0 < (B x).offDiag.card := by
    have : (0 : ℝ) < (B x).offDiag.card := by
      rw [ColoringPairs.off_card]; exact mul_pos hb0 hb1
    exact_mod_cast this
  obtain ⟨a,hza,hau,ha,_⟩ := ColoringPairs.average (B x) (by omega) R hz hpos hcap
  obtain ⟨y,hzy,_,hy,hya⟩ := ColoringPairs.average (B x).offDiag hoff P hz hpp
    (fun p hp => (hPR p hp).trans (hcap p.1 (mem_offDiag.mp hp).1))
  rw [ColoringPairs.off_card] at hy hya
  have hle : y ≤ a := by
    have hsum : ((b : ℝ)-1) * (∑ i ∈ B x, (R i)⁻¹) ≤
        ∑ p ∈ (B x).offDiag, (P p)⁻¹ := by
      rw [← ColoringPairs.off_sum (B x) (fun i => (R i)⁻¹)]
      exact sum_le_sum fun p hp => inv_anti₀ (hz.trans_le (hpp p hp)) (hPR p hp)
    apply le_of_mul_le_mul_left _ (mul_pos hb0 hb1)
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum
      (hz.le.trans hzy)) (hz.le.trans hza),congrArg (fun v : ℝ => v*y*((b : ℝ)-1)) ha,
        congrArg (fun v : ℝ => v*a) hy]
  have hrep : X - (∑ i ∈ B x, R i) +
      (∑ p ∈ (B x).offDiag, P p)/(b : ℝ) ≤ D :=
    coloring_profile_repeated_incidence A B (B x) hb hz
  have hgap : X+(b-1 : ℝ)*y - (∑ i ∈ B x, R i) ≤ D := by
    have hlo : ((b : ℝ)-1)*y ≤ (∑ p ∈ (B x).offDiag, P p)/(b : ℝ) := by
      rw [le_div_iff₀ hb0]
      change (b : ℝ)*((b : ℝ)-1)*y ≤ _ at hya
      linarith only [hya]
    linarith only [hrep,hlo]
  have hpos' (i) (hi : i ∈ B x) := hz.trans_le (hpos i hi)
  have hf := ColoringPairs.harmonic_on (B x) (by omega) R s (X+(b-1 : ℝ)*y) a hs
    hpos' (fun i hi => by linarith [show R i ≤ u from hcap i hi]) (hz.trans_le hza) ha
  refine ⟨a,y,hzy,hle,hau,fun hu' => ColoringPairs.two A B (B x) hu' (hz.trans_le hzy) hy,ha,hy,?_⟩
  rw [show X-b*a+(b-1 : ℝ)*y = X+(b-1 : ℝ)*y - b*a by ring]
  exact (div_le_div_of_nonneg_right (ColoringPairs.anti hgap)
    (prod_nonneg fun i hi => (add_pos hs (hpos' i hi)).le)).trans hf
