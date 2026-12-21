import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorBudget
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfilePairCharge

/-!
# coloring_profile_factor_count

Topic: information   Node: 3a5daa05d21f

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

At the tight integer radius for 4≤t<256 and c≥2, for t rows of c letters with a proper shared letter, the shared price sum with count discount is strictly below one if the effective mass is at most 51/50 or its factor test holds.
-/

open Finset in
noncomputable def coloring_profile_factor_mass {q : ℕ} (F : Finset (Finset (Fin q))) (z : ℝ) :=
  let L := univ.filter (fun x => 2 ≤ (F.filter (fun I => x ∈ I)).card)
  let S := univ \ L
  ∑ I ∈ F, ((L ∩ I).card : ℝ)*z/(1-((S ∩ I).card : ℝ)*z)

open Finset in
theorem coloring_profile_factor_count
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    (ht : 4 ≤ t) (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (hc2 : 2 ≤ c) (ht' : t < 256)
    (heq : ∃ x : ℕ, x < c ∧ (x : ℝ)*z = (1-((c : ℝ)-x)*z)^t)
    (hcrit : coloring_profile_factor_mass F z ≤ 51/50 ∨
      coloring_profile_factor_test t c z (coloring_profile_factor_mass F z))
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let d (I) := 1-((S ∩ I).card : ℝ)*z
    (∑ x ∈ L, (z/∏ I ∈ B x, d I) * ColoringHarmonic.phi (((L \ (B x).biUnion id).card : ℝ)*z)) < 1 := by
  classical
  intro B L S d
  let s := 1-(c : ℝ)*z
  have hs : 0 < s := sub_pos.mpr hcz
  let X (I) := ((L.filter (fun x => I ∈ B x)).card : ℝ)*z
  have hx (I) (hi : I ∈ F) : X I = ((L ∩ I).card : ℝ)*z := by
    have h : L.filter (fun x => I ∈ B x) = L ∩ I := by ext x; simp [B,hi]
    unfold X
    rw [h]
  have hd (I) (hi : I ∈ F) : s+X I = d I := by
    have he : S ∩ I = I \ L := by ext x; simp [S,and_comm]
    have h : ((L ∩ I).card : ℝ)+(S ∩ I).card = c := by
      rw [he,inter_comm L]
      exact_mod_cast (card_inter_add_card_sdiff I L).trans (hsize I hi)
    rw [hx I hi]
    unfold s d
    linarith only [congrArg (fun x : ℝ => x*z) h]
  have hsub (x) : B x ⊆ F := filter_subset ..
  have hp : ∃ x ∈ L, (B x).card < t := by
    obtain ⟨x,hx,hx'⟩ := hproper
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,hx'⟩
  have hlim (I) (hi : I ∈ F) : s+X I ≤ 1 := by
    rw [hd I hi]
    exact sub_le_self _ (by positivity)
  have hplain : (∑ x ∈ L, (z/∏ I ∈ B x, d I) * ColoringHarmonic.phi
      (((L \ (B x).biUnion id).card : ℝ)*z)) ≤ ∑ x ∈ L, z/∏ I ∈ B x, d I := by
    refine sum_le_sum fun x hx => mul_le_of_le_one_right (div_nonneg hz.le
      (prod_nonneg fun i hi => (hd i (hsub x hi)) ▸
        show 0 ≤ s+X i by unfold X; positivity)) ?_
    exact (ColoringPairs.anti (show 0 ≤ ((L \ (B x).biUnion id).card : ℝ)*z by positivity)).trans
      (by simp [ColoringHarmonic.phi])
  rcases hcrit with hm|hcrit
  · exact hplain.trans_lt (coloring_profile_factor_budget ht hsize hcard hz hcz hcore hc2 ht' heq hproper hm)
  by_cases hn : 2 ≤ L.card
  · have hcap (i) (hi : i ∈ F) : (L.filter (fun x => i ∈ B x)).card ≤ c := by
      have h : L.filter (fun x => i ∈ B x) = L ∩ i := by ext x; simp [B,hi]
      rw [h]
      exact (card_le_card inter_subset_right).trans (hsize i hi).le
    have hme : coloring_profile_factor_mass F z = (∑ i ∈ F, X i/(s+X i)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hd i hi,hx i hi]
    rw [hme] at hcrit
    refine lt_of_eq_of_lt ?_ (coloring_profile_factor_dual L B F (fun x _ => hsub x)
      (fun x h => (mem_filter.mp h).2) hp hcard hn hcap hz hcz hcrit)
    refine sum_congr rfl fun x hx => ?_
    have he : L \ (B x).biUnion id = L.filter (fun y => Disjoint (B x) (B y)) := by
      ext y
      have hoff : y ∉ (B x).biUnion id ↔ Disjoint (B x) (B y) := by
        rw [disjoint_left]
        exact ⟨fun h J hj hyj => h (mem_biUnion.mpr ⟨J,hj,(mem_filter.mp hyj).2⟩),fun h hu => by
          obtain ⟨J,hj,hyj⟩ := mem_biUnion.mp hu
          exact h hj (mem_filter.mpr ⟨hsub x hj,hyj⟩)⟩
      simp only [mem_sdiff,mem_filter,hoff]
    have hv : (∏ i ∈ B x, d i) = ∏ i ∈ B x, (s+X i) :=
      prod_congr rfl fun i hi => (hd i (hsub x hi)).symm
    rw [hv,he]
  refine hplain.trans_lt ?_
  obtain ⟨x,hx,hb⟩ := hp
  have hsingle : L = {x} := by
    have hne : 0 < L.card := card_pos.mpr ⟨x,hx⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton]; omega)).symm
  have h1 := hcore 1 (by omega)
  rw [Nat.cast_one,one_mul,show 1-((c : ℝ)-1)*z=s+z by unfold s; ring] at h1
  have hd' (i) (hi : i ∈ B x) : d i = s+z := by
    rw [← hd i (hsub x hi)]
    unfold X
    rw [hsingle]
    rw [filter_singleton,if_pos hi,card_singleton,Nat.cast_one,one_mul]
  have hq : s+z < 1 := by
    have hc' : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
    unfold s
    linarith only [mul_lt_mul_of_pos_right hc' hz]
  rw [hsingle,sum_singleton,prod_congr rfl hd',prod_const,div_lt_one (by positivity)]
  exact h1.trans_lt (pow_lt_pow_right_of_lt_one₀ (add_pos hs hz) hq hb)
