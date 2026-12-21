import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileBudgetOfFactor
import AFTD.Kb.Tcs.ColoringProfileFactorCount
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfileIntegerRadius

/-!
# coloring_profile_factor_reduction

Topic: information   Node: 6d6b2d645338

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For 4≤t<256 and c≥2, suppose the factor test holds at each tight integer radius Z for every 51/50<M≤tcZ. Then at every admissible z the shared budget holds for all t rows of size c with a proper shared letter.
-/

open Finset in
theorem coloring_profile_factor_reduction
    {t c q : ℕ} {F : Finset (Finset (Fin q))} {z : ℝ}
    (ht : 4 ≤ t) (ht' : t < 256) (hc : 2 ≤ c)
    (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t)
    (hhigh : ∀ Z : ℝ, 0 < Z → c*Z < 1 →
      (∀ x : ℕ, x < c → (x : ℝ)*Z ≤ (1-((c : ℝ)-x)*Z)^t) →
      (∃ x : ℕ, x < c ∧ (x : ℝ)*Z = (1-((c : ℝ)-x)*Z)^t) →
      ∀ M : ℝ, 51/50 < M → M ≤ t*(c*Z) → coloring_profile_factor_test t c Z M)
    (hproper : ∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    let B (x : Fin q) := F.filter (fun I => x ∈ I)
    let L := univ.filter (fun x => 2 ≤ (B x).card)
    let S := univ \ L
    let p (x : Fin q) := z / ∏ I ∈ B x, (1 - ((S ∩ I).card : ℝ)*z)
    (∑ x ∈ L, p x * (let d := ∑ y ∈ L \ (B x).biUnion id, p y
                     if d = 0 then 1 else (1-Real.exp (-d))/d)) < 1 := by
  classical
  obtain ⟨Z,hZ,hcZ,hcores,heq⟩ := coloring_profile_integer_radius t c (by omega) hc
  have hle : z ≤ Z := by
    by_contra! hu
    obtain ⟨x,hx,he⟩ := heq
    have hxc : (x : ℝ) < c := by exact_mod_cast hx
    have hp : 0 ≤ 1-((c : ℝ)-x)*z := by
      linarith only [hcz,mul_nonneg (Nat.cast_nonneg (α := ℝ) x) hz.le]
    have hh := pow_lt_pow_left₀ (sub_lt_sub_left (mul_lt_mul_of_pos_left hu
      (sub_pos.mpr hxc)) 1) hp (show t ≠ 0 by omega)
    exact hh.not_ge (he.ge.trans ((mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hcore x hx)))
  refine coloring_profile_budget_of_factor hsize hcard hz hle hcZ ht hc ht' hcores heq ?_ hproper
  rcases le_or_gt (coloring_profile_factor_mass F Z) (51/50) with h|h
  · exact Or.inl h
  refine Or.inr (hhigh Z hZ hcZ hcores heq _ h ?_)
  let L := univ.filter (fun x => 2 ≤ (F.filter (fun I => x ∈ I)).card)
  let S := univ \ L
  have hpt (I) (hi : I ∈ F) :
      ((L ∩ I).card : ℝ)*Z/(1-((S ∩ I).card : ℝ)*Z) ≤ c*Z := by
    have he : S ∩ I = I \ L := by ext x; simp [S,and_comm]
    have h : ((L ∩ I).card : ℝ)+(S ∩ I).card = c := by
      rw [he,inter_comm L]
      exact_mod_cast (card_inter_add_card_sdiff I L).trans (hsize I hi)
    have hp : 0 ≤ ((L ∩ I).card : ℝ)*Z := by positivity
    have hb : 0 < 1-((S ∩ I).card : ℝ)*Z := by
      linarith only [hp,hcZ,congrArg (fun x : ℝ => x*Z) h]
    rw [div_le_iff₀ hb]
    linarith only [congrArg (fun x : ℝ => x*Z) h,
      mul_le_mul_of_nonneg_right hcZ.le (show 0 ≤ ((S ∩ I).card : ℝ)*Z by positivity)]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_const,nsmul_eq_mul,hcard]
