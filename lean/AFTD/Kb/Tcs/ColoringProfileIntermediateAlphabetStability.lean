import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileCutComparison
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_intermediate_alphabet_stability

Topic: information   Node: 0817f7c8ef91

Provenance: helper lemma. step towards coloring_profile_intermediate_alphabet_cut_law

For any real ε > 0, there exist δ > 0 and N ≥ 1 such that for all positive integers q, t, c ≥ 3 in the intermediate alphabet regime (Nq ≤ ct, N c² t ≤ q², and t ≤ Nat.choose q c), every profile F of t rows of size c and independence radius r with B r exp(qr) ≤ (1+δ)q satisfies the cut law (1-ε)B ≤ |H|q, where H is the set of vertices x with (q - |N[x]|)r ≤ ε.
-/

/-- Stability of intermediate alphabet coloring profiles near the optimal independence radius. -/
theorem coloring_profile_intermediate_alphabet_stability :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ q t c : ℕ, 0 < q → 0 < t → 3 ≤ c → t ≤ Nat.choose q c →
        N * q ≤ c * t → N * c ^ 2 * t ≤ q ^ 2 →
        let B : ℝ := ((c ^ 2 / 4 * t : ℕ) : ℝ)
        ∀ F : Finset (Finset (Fin q)), F.card = t → (∀ I ∈ F, I.card = c) →
          ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph F) r →
          B * r * Real.exp (q * r) ≤ (1 + δ) * q →
            let H := Finset.univ.filter (fun x : Fin q =>
              ((q : ℝ) - ((F.filter (fun I => x ∈ I)).biUnion id).card) * r ≤ ε)
            (1 - ε) * B ≤ (H.card : ℝ) * q := by
  intro ε hp
  let e := min ε 1
  let a := e / 4
  let θ := a*e / 16
  have ep : 0 < e := lt_min hp zero_lt_one
  have e1 : e ≤ 1 := min_le_right _ _
  have ee : e ≤ ε := min_le_left _ _
  have ap : 0 < a := by unfold a; positivity
  have a1 : a ≤ 1/2 := by unfold a; linarith
  have ae : 4*a ≤ ε := by unfold a; linarith
  have ht : 0 < θ := by unfold θ; positivity
  have hte : θ ≤ ε/2 := by
    unfold θ
    linarith only [mul_le_mul_of_nonneg_right a1 ep.le,ee,hp]
  have ht1 : θ ≤ 1 := by
    unfold θ
    linarith only [mul_le_mul_of_nonneg_right a1 ep.le,e1]
  obtain ⟨n,hn,cmp⟩ := coloring_profile_cut_comparison ε θ ht ht1 hte
  refine ⟨θ,ht,n,hn,?_⟩
  intro q t c hq _ hc _ big small B F ft fc r rad hs G
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have two := hs.trans (mul_le_mul_of_nonneg_right (show 1+θ ≤ 2 by linarith only [ht1]) qp.le)
  have l : (1-4*θ)*q ≤ ((1-a)*B + a*((G.card : ℝ)*q))*r*Real.exp (q*r) :=
    cmp q t c hq hc big small F ft fc r rad two a ap.le a1 ae
  have bp : 0 ≤ B := by unfold B; positivity
  have pos : 0 ≤ 1-a*e := by
    linarith only [mul_le_mul_of_nonneg_right a1 ep.le,e1]
  by_contra! bad
  have cut : (1-a)*B + a*((G.card : ℝ)*q) ≤ (1-a*e)*B := by
    have g := bad.le.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ee 1) bp)
    linarith only [mul_le_mul_of_nonneg_left g ap.le]
  have upper : (1-4*θ)*q ≤ (1-a*e)*((1+θ)*q) := by
    refine l.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cut rad.1.le) (Real.exp_pos _).le).trans ?_)
    rw [mul_assoc (1-a*e) B, mul_assoc (1-a*e)]
    exact mul_le_mul_of_nonneg_left hs pos
  have h := le_of_mul_le_mul_right (by rw [mul_assoc]; exact upper :
    (1-4*θ)*(q:ℝ) ≤ ((1-a*e)*(1+θ))*(q:ℝ)) qp
  have h16 : a*e = 16*θ := by unfold θ; ring
  rw [h16] at h
  nlinarith only [h,ht,sq_nonneg θ]
