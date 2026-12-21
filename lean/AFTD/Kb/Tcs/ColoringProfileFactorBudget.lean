import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorPayment
import AFTD.Kb.Tcs.ColoringProfileFactorWindow
import AFTD.Kb.Tcs.ColoringProfileFactorSlopeExists
import AFTD.Kb.Tcs.ColoringProfileFactorFull

/-!
# coloring_profile_factor_budget

Topic: information   Node: 27dcd57dacab

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

At a tight integer core radius z for 4≤t<256 and c≥2, consider t rows of c letters and a proper shared letter. Let L be all shared letters and d_i be one minus z times the number of private letters in row i. If the sum of z times the shared count divided by d_i over rows is at most 51/50, the sum over L of z divided by the product of d_i on the support is strictly below one.
-/

open Finset in
theorem coloring_profile_factor_budget
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    (ht : 4 ≤ t) (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (hc2 : 2 ≤ c) (ht' : t < 256)
    (heq : ∃ x : ℕ, x < c ∧ (x : ℝ)*z = (1-((c : ℝ)-x)*z)^t)
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let d (I) := 1-((S ∩ I).card : ℝ)*z
    (∑ I ∈ F, ((L ∩ I).card : ℝ)*z/d I) ≤ 51/50 →
    (∑ x ∈ L, z/∏ I ∈ B x, d I) < 1 := by
  classical
  intro B L S d hm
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
  have hfull (I) (hi : I ∈ F) : X I ≤ (s+X I)^t := by
    rw [hx I hi]
    have hc : (L ∩ I).card ≤ c := (card_le_card inter_subset_right).trans (hsize I hi).le
    unfold s
    rw [show 1-(c : ℝ)*z+((L ∩ I).card : ℝ)*z = 1-((c : ℝ)-(L ∩ I).card)*z by ring]
    rcases hc.eq_or_lt with he|he
    · rw [he,sub_self,zero_mul,sub_zero,one_pow]
      exact hcz.le
    exact hcore _ he
  have hm' : (∑ I ∈ F, X I/(s+X I)) ≤ 51/50 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hm
    intro I hi
    rw [hd I hi,hx I hi]
  obtain ⟨k,hk⟩ : ∃ k : ℝ, coloring_profile_factor_slope t (1-s) k ∨
      (k = 50/51 ∧ 51/50*(s+z) ≤ t*(s+z)^t) := by
    rcases lt_or_ge ((t : ℝ)*z) (51/50*(s+z)) with hu|hu
    · obtain ⟨j,hj,he⟩ := heq
      have hjc : (j : ℝ) < c := by exact_mod_cast hj
      let Q := 1-((c : ℝ)-j)*z
      have hQ : 0 < Q := by unfold Q; linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hz.le]
      have hQ1 : Q ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hjc.le) hz.le)
      have hT := ColoringFactor.above_two ht hQ hQ1
      unfold Q at hT
      rw [← he,show 1-(1-((c : ℝ)-j)*z)+j*z=c*z by ring] at hT
      obtain ⟨k,hk⟩ := coloring_profile_factor_slope_exists ht ht' hz hcz hT hu hcore
      exact ⟨k,Or.inl (by simpa [s] using hk)⟩
    have h1 := hcore 1 (by omega)
    rw [Nat.cast_one,one_mul,show 1-((c : ℝ)-1)*z=s+z by unfold s; ring] at h1
    exact ⟨50/51,Or.inr ⟨rfl,hu.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))⟩⟩
  refine lt_of_eq_of_lt ?_ (coloring_profile_factor_payment L B F ht hcard (fun x _ => hsub x)
    (fun x h => (mem_filter.mp h).2) hp hz hs (k := k) hk hlim hfull hm')
  refine sum_congr rfl fun x _ => congrArg (fun y : ℝ => z/y) ?_
  exact prod_congr rfl fun I hi => (hd _ (hsub x hi)).symm
