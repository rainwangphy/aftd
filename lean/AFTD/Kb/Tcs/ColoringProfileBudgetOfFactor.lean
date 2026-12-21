import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorCount
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileDualRadial

/-!
# coloring_profile_budget_of_factor

Topic: information   Node: be82d46b9ae8

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For 4≤t<256 and c≥2 with a proper shared letter in t rows of c letters, assume that at a tight integer radius Z the effective mass is at most 51/50 or satisfies the factor test. At every 0<z≤Z the sum of shared prices discounted by actual disjoint mass is strictly below one.
-/

open Finset in
theorem coloring_profile_budget_of_factor
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z Z : ℝ}
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hzZ : z ≤ Z) (hcZ : c*Z < 1)
    (ht : 4 ≤ t) (hc : 2 ≤ c) (ht' : t < 256)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*Z ≤ (1-((c : ℝ)-x)*Z)^t)
    (heq : ∃ x : ℕ, x < c ∧ (x : ℝ)*Z = (1-((c : ℝ)-x)*Z)^t)
    (hcrit : coloring_profile_factor_mass F Z ≤ 51/50 ∨
      coloring_profile_factor_test t c Z (coloring_profile_factor_mass F Z))
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
    (∑ x ∈ L, p x * (let d := ∑ y ∈ L \ (B x).biUnion id, p y
                     if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1 := by
  classical
  intro B L S p

  let d (r : ℝ) (I : Finset (Fin q)) := 1-((S ∩ I).card : ℝ)*r
  let P (x) := Z / ∏ I ∈ B x, d Z I
  let u := Z/z
  have hZ := hz.trans_le hzZ
  have hu : 1 ≤ u := (one_le_div hz).mpr hzZ
  have hprice := coloring_profile_factor_count ht hsize hcard hZ hcZ hcore hc ht' heq hcrit hproper
  refine lt_of_le_of_lt (sum_le_sum ?_) hprice
  intro x hx
  have hd (y : Fin q) (I) (hi : I ∈ B y) : 0 < d Z I ∧ d Z I ≤ d z I ∧ d z I ≤ 1 := by
    have h1 : ((S ∩ I).card : ℝ) ≤ c := by
      exact_mod_cast (card_le_card inter_subset_right).trans (hsize _ (mem_filter.mp hi).1).le
    exact ⟨sub_pos.mpr ((mul_le_mul_of_nonneg_right h1 hZ.le).trans_lt hcZ),
      sub_le_sub_left (mul_le_mul_of_nonneg_left hzZ (Nat.cast_nonneg _)) _,
      sub_le_self _ (by positivity)⟩
  have hprod (y) : 0 < ∏ I ∈ B y, d z I :=
    prod_pos fun I hi => (hd y I hi).1.trans_le (hd y I hi).2.1
  have hp (y) : z ≤ p y :=
    (le_div_iff₀ (hprod y)).mpr (mul_le_of_le_one_right hz.le
      (prod_le_one (fun I hi => ((hd y I hi).1.trans_le (hd y I hi).2.1).le)
        (fun I hi => (hd y I hi).2.2)))
  have hmul : p x * u ≤ P x := by
    change z/(∏ I ∈ B x, d z I)*(Z/z) ≤ Z/(∏ I ∈ B x, d Z I)
    rw [div_mul_div_comm,mul_comm z,mul_div_mul_right _ _ hz.ne']
    exact div_le_div_of_nonneg_left hZ.le (prod_pos fun I hi => (hd x I hi).1)
      (prod_le_prod (fun I hi => (hd x I hi).1.le) (fun I hi => (hd x I hi).2.1))
  let C := L \ (B x).biUnion id
  let v := (C.card : ℝ)*z
  let Q := ∑ y ∈ C, p y
  have hsum : v ≤ Q := by
    unfold v Q
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun y _ => hp y
  have hQ : 0 ≤ Q := (show 0 ≤ v by unfold v; positivity).trans hsum
  have hphi : (if Q = 0 then (1 : ℝ) else (1-Real.exp (-Q))/Q) = ColoringHarmonic.phi Q := by
    rw [ColoringHarmonic.phi]
    exact if_congr ⟨fun h => h.le,fun h => le_antisymm h hQ⟩ rfl rfl
  change p x * (if Q = 0 then (1 : ℝ) else (1-Real.exp (-Q))/Q) ≤
    P x * ColoringHarmonic.phi ((C.card : ℝ)*Z)
  rw [hphi,show (C.card : ℝ)*Z = v*u by unfold v u; rw [mul_assoc,mul_div_cancel₀ _ hz.ne']]
  refine (mul_le_mul_of_nonneg_left ((ColoringPairs.anti hsum).trans
    (ColoringRadial.phi_mul hu)) (hz.le.trans (hp x))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul (ColoringRadial.phi_nonneg _)
