import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

open Finset

-- KB declarations start

/-- The 0/1 matrix `e` of arXiv:2209.01146, Section 5.3 (taken from the maximum-independent-set
instances of the cited convex-maximisation lemma): `e i j = 1` iff `i` and `j` are adjacent. -/
noncomputable def gpa_adjMat {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (i j : Fin k) : ℝ :=
  if G.Adj i j then 1 else 0

/-- The principal's utility of arXiv:2209.01146, Section 5.3:
`u*(σ) = Σ_i max{σ_i - Σ_j e_{ij} σ_j, 0}` for a 0/1 matrix `e`. -/
noncomputable def gpa_uStar {k : ℕ} (e : Fin k → Fin k → ℝ) (σ : Fin k → ℝ) : ℝ :=
  ∑ i, max (σ i - ∑ j, e i j * σ j) 0

/-- The convex signal cost of arXiv:2209.01146, Section 5.3:
`h(σ) = max{‖σ‖_∞ - 1/k, 0}` (the norm on `Fin k → ℝ` is the sup norm). -/
noncomputable def gpa_cost {k : ℕ} (σ : Fin k → ℝ) : ℝ :=
  max (‖σ‖ - 1 / (k : ℝ)) 0

/-- The probability simplex `Δ_k`. -/
def gpa_simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {σ | (∀ i, 0 ≤ σ i) ∧ ∑ i, σ i = 1}

/-- The unit cube `[0,1]^k`. -/
def gpa_cube (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The set of values `u*(σ) - h(σ)` over the simplex (left side of Eq. (5.4)). -/
def gpa_lhsSet {k : ℕ} (e : Fin k → Fin k → ℝ) : Set ℝ :=
  (fun σ => gpa_uStar e σ - gpa_cost σ) '' gpa_simplex k

/-- The set of values `u*(x)` over the cube (right side of Eq. (5.4), before dividing by `k`). -/
def gpa_rhsSet {k : ℕ} (e : Fin k → Fin k → ℝ) : Set ℝ :=
  gpa_uStar e '' gpa_cube k

/-- The adjacency matrix is a 0/1 matrix, as required in Section 5.3 of arXiv:2209.01146. -/
lemma gpa_adjMat_zero_one {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (i j : Fin k) :
    gpa_adjMat G i j = 0 ∨ gpa_adjMat G i j = 1 := by
  unfold gpa_adjMat
  split_ifs <;> simp

/-- An independent set of the graph `G`. -/
def gpa_indep {k : ℕ} (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j

/-- Neighbour sums are nonnegative for nonnegative vectors. -/
lemma gpa_nbr_nonneg {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (σ : Fin k → ℝ) (hσ : ∀ i, 0 ≤ σ i) (i : Fin k) :
    0 ≤ ∑ j, gpa_adjMat G i j * σ j := by
  apply Finset.sum_nonneg
  intro j _
  unfold gpa_adjMat
  split_ifs <;> nlinarith [hσ j]

/-- A single neighbour's coordinate is bounded by the neighbour sum. -/
lemma gpa_nbr_ge {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (σ : Fin k → ℝ) (hσ : ∀ i, 0 ≤ σ i) (i j : Fin k) (hij : G.Adj i j) :
    σ j ≤ ∑ l, gpa_adjMat G i l * σ l := by
  have h1 : gpa_adjMat G i j * σ j = σ j := by simp [gpa_adjMat, hij]
  rw [← h1]
  apply Finset.single_le_sum (f := fun l => gpa_adjMat G i l * σ l)
  · intro l _
    unfold gpa_adjMat
    split_ifs <;> nlinarith [hσ l]
  · exact Finset.mem_univ j

/-- Key structural lemma: for a nonnegative vector, the coordinates with a positive term of `u*`
form an independent set `P`, and `u*(σ) ≤ Σ_{i ∈ P} σ_i`. -/
lemma gpa_uStar_le_indep {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (σ : Fin k → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    ∃ P : Finset (Fin k), gpa_indep G P ∧
      gpa_uStar (gpa_adjMat G) σ ≤ ∑ i ∈ P, σ i := by
  classical
  let P : Finset (Fin k) := univ.filter (fun i => 0 < σ i - ∑ j, gpa_adjMat G i j * σ j)
  refine ⟨P, ?_, ?_⟩
  · intro i hi j hj hadj
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have a1 := gpa_nbr_ge G σ hσ i j hadj
    have a2 := gpa_nbr_ge G σ hσ j i hadj.symm
    linarith
  · unfold gpa_uStar
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun i => 0 < σ i - ∑ j, gpa_adjMat G i j * σ j)]
    have h2 : ∑ i ∈ univ.filter (fun i => ¬ (0 < σ i - ∑ j, gpa_adjMat G i j * σ j)),
        max (σ i - ∑ j, gpa_adjMat G i j * σ j) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact max_eq_right hi
    rw [h2, add_zero]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [max_eq_left hi.le]
    have := gpa_nbr_nonneg G σ hσ i
    linarith

/-- Upper bound on the cube: `u*(x) ≤ α(G)` for every `x ∈ [0,1]^k`. -/
lemma gpa_rhs_upper {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (a : ℕ) (hα : ∀ S, gpa_indep G S → S.card ≤ a)
    (x : Fin k → ℝ) (hx : x ∈ gpa_cube k) :
    gpa_uStar (gpa_adjMat G) x ≤ a := by
  obtain ⟨P, hP, hle⟩ := gpa_uStar_le_indep G x (fun i => (hx i).1)
  have h1 : ∑ i ∈ P, x i ≤ ∑ _i ∈ P, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hx i).2)
  have h2 : (P.card : ℝ) ≤ a := by exact_mod_cast hα P hP
  simp at h1
  linarith

/-- The value `α(G)` is attained on the cube, at the indicator vector of a maximum independent
set. -/
lemma gpa_rhs_attain {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (I : Finset (Fin k)) (hI : gpa_indep G I) :
    (fun i => if i ∈ I then (1 : ℝ) else 0) ∈ gpa_cube k ∧
      gpa_uStar (gpa_adjMat G) (fun i => if i ∈ I then (1 : ℝ) else 0) = I.card := by
  classical
  refine ⟨fun i => by dsimp only; constructor <;> split_ifs <;> norm_num, ?_⟩
  unfold gpa_uStar
  have hterm : ∀ i, max ((if i ∈ I then (1 : ℝ) else 0) -
      ∑ j, gpa_adjMat G i j * (if j ∈ I then (1 : ℝ) else 0)) 0 =
      if i ∈ I then 1 else 0 := by
    intro i
    by_cases hi : i ∈ I
    · have hz : ∑ j, gpa_adjMat G i j * (if j ∈ I then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ I
        · have : ¬ G.Adj i j := hI i hi j hj
          simp [gpa_adjMat, this]
        · simp [hj]
      rw [hz]; simp [hi]
    · have hnn := gpa_nbr_nonneg G (fun j => if j ∈ I then (1 : ℝ) else 0)
        (fun j => by split_ifs <;> norm_num) i
      simp only [hi, if_false]
      exact max_eq_right (by linarith)
  simp_rw [hterm]
  simp

/-- Upper bound on the simplex: `u*(σ) - h(σ) ≤ 1 - 1/α + 1/k` for every `σ ∈ Δ_k`, where `α ≥ 1`
bounds every independent set. -/
lemma gpa_lhs_upper {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (a : ℕ) (ha : 1 ≤ a) (hα : ∀ S, gpa_indep G S → S.card ≤ a)
    (σ : Fin k → ℝ) (hσ : σ ∈ gpa_simplex k) :
    gpa_uStar (gpa_adjMat G) σ - gpa_cost σ ≤ 1 - 1 / (a : ℝ) + 1 / (k : ℝ) := by
  obtain ⟨hnn, hsum⟩ := hσ
  obtain ⟨P, hP, hle⟩ := gpa_uStar_le_indep G σ hnn
  set M := ‖σ‖ with hM
  have hcoord : ∀ i, σ i ≤ M := fun i => by
    have := norm_le_pi_norm σ i
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)] at this
    exact this
  -- Σ_P σ ≤ 1
  have hP1 : ∑ i ∈ P, σ i ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
      (fun i _ _ => hnn i)
  -- Σ_P σ ≤ a M
  have hM0 : 0 ≤ M := norm_nonneg σ
  have hPa : ∑ i ∈ P, σ i ≤ (a : ℝ) * M := by
    have h1 : ∑ i ∈ P, σ i ≤ ∑ _i ∈ P, M := Finset.sum_le_sum (fun i _ => hcoord i)
    have h2 : (P.card : ℝ) ≤ a := by exact_mod_cast hα P hP
    simp at h1
    nlinarith
  have hcost : M - 1 / (k : ℝ) ≤ gpa_cost σ := le_max_left _ _
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hapos : (0 : ℝ) < a := by linarith
  by_cases hcase : 1 ≤ (a : ℝ) * M
  · -- M ≥ 1/a
    have hMa : 1 / (a : ℝ) ≤ M := by
      rw [div_le_iff₀ hapos]; linarith
    linarith
  · replace hcase := not_le.mp hcase
    -- u* - h ≤ aM - M + 1/k = (a-1)M + 1/k ≤ (a-1)/a + 1/k
    have hkey : ((a : ℝ) - 1) * M ≤ 1 - 1 / (a : ℝ) := by
      have hMlt : M < 1 / (a : ℝ) := by
        rw [lt_div_iff₀ hapos]; linarith
      have : ((a : ℝ) - 1) * M ≤ ((a : ℝ) - 1) * (1 / a) :=
        mul_le_mul_of_nonneg_left hMlt.le (by linarith)
      have e : ((a : ℝ) - 1) * (1 / a) = 1 - 1 / (a : ℝ) := by field_simp
      linarith
    nlinarith

/-- The bound `1 - 1/α + 1/k` is attained on the simplex, by the uniform distribution on a maximum
independent set `I` (`1 ≤ |I| ≤ k`). -/
lemma gpa_lhs_attain {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (I : Finset (Fin k)) (hI : gpa_indep G I) (hne : 1 ≤ I.card) (hk : I.card ≤ k) :
    ∃ σ ∈ gpa_simplex k,
      gpa_uStar (gpa_adjMat G) σ - gpa_cost σ = 1 - 1 / (I.card : ℝ) + 1 / (k : ℝ) := by
  classical
  set a : ℝ := (I.card : ℝ) with ha_def
  have haR : (1 : ℝ) ≤ a := by rw [ha_def]; exact_mod_cast hne
  have hapos : (0 : ℝ) < a := by linarith
  have hkR : a ≤ (k : ℝ) := by rw [ha_def]; exact_mod_cast hk
  let σ : Fin k → ℝ := fun i => if i ∈ I then 1 / a else 0
  have hσnn : ∀ i, 0 ≤ σ i := fun i => by
    simp only [σ]; split_ifs
    · exact div_nonneg zero_le_one hapos.le
    · exact le_refl 0
  have hσsum : ∑ i, σ i = 1 := by
    simp only [σ]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← ha_def]; field_simp
  refine ⟨σ, ⟨hσnn, hσsum⟩, ?_⟩
  -- u*(σ) = 1
  have hu : gpa_uStar (gpa_adjMat G) σ = 1 := by
    unfold gpa_uStar
    have hterm : ∀ i, max (σ i - ∑ j, gpa_adjMat G i j * σ j) 0 = σ i := by
      intro i
      by_cases hi : i ∈ I
      · have hz : ∑ j, gpa_adjMat G i j * σ j = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          by_cases hj : j ∈ I
          · have : ¬ G.Adj i j := hI i hi j hj
            simp [gpa_adjMat, this]
          · simp [σ, hj]
        rw [hz, sub_zero]; exact max_eq_left (hσnn i)
      · have hnn := gpa_nbr_nonneg G σ hσnn i
        have h0 : σ i = 0 := by simp [σ, hi]
        rw [h0]
        exact max_eq_right (by linarith)
    simp_rw [hterm]
    exact hσsum
  -- ‖σ‖ = 1/a
  have hnorm : ‖σ‖ = 1 / a := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one hapos.le)).2
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hσnn i)]
      simp only [σ]; split_ifs
      · exact le_refl _
      · exact div_nonneg zero_le_one hapos.le
    · obtain ⟨i0, hi0⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
      have := norm_le_pi_norm σ i0
      rw [Real.norm_eq_abs, abs_of_nonneg (hσnn i0)] at this
      simpa [σ, hi0] using this
  have hcost : gpa_cost σ = 1 / a - 1 / (k : ℝ) := by
    unfold gpa_cost
    rw [hnorm]
    apply max_eq_left
    have hkpos : (0 : ℝ) < k := by linarith
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hapos hkR
  rw [hu, hcost]
  ring

/-- Exact value of the left side of Eq. (5.4) of arXiv:2209.01146 on the independent-set
instances: `max_{σ ∈ Δ_k} u*(σ) - h(σ) = 1 - 1/α(G) + 1/k`. -/
theorem gpa_lhs_isGreatest {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (I : Finset (Fin k)) (hI : gpa_indep G I) (hmax : ∀ S, gpa_indep G S → S.card ≤ I.card)
    (hne : 1 ≤ I.card) (hk : I.card ≤ k) :
    IsGreatest (gpa_lhsSet (gpa_adjMat G)) (1 - 1 / (I.card : ℝ) + 1 / (k : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, hval⟩ := gpa_lhs_attain G I hI hne hk
    exact ⟨σ, hσ, hval⟩
  · rintro v ⟨σ, hσ, rfl⟩
    exact gpa_lhs_upper G I.card hne hmax σ hσ

/-- Exact value of the right side of Eq. (5.4) of arXiv:2209.01146 (before the factor `1/k`):
`max_{x ∈ [0,1]^k} u*(x) = α(G)`. -/
theorem gpa_rhs_isGreatest {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (I : Finset (Fin k)) (hI : gpa_indep G I) (hmax : ∀ S, gpa_indep G S → S.card ≤ I.card) :
    IsGreatest (gpa_rhsSet (gpa_adjMat G)) (I.card : ℝ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hmem, hval⟩ := gpa_rhs_attain G I hI
    exact ⟨_, hmem, hval⟩
  · rintro v ⟨x, hx, rfl⟩
    exact gpa_rhs_upper G I.card hmax x hx

/-- Eq. (5.4) of arXiv:2209.01146 (`max_{Δ_k} (u* - h) = (1/k) max_{[0,1]^k} u*`) fails on every
graph whose independence number `α` satisfies `2 ≤ α < k`: the two sides are
`1 - 1/α + 1/k` and `α/k`, and the first is strictly larger. -/
theorem gpa_eq54_fails_of_indep {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (I : Finset (Fin k)) (hI : gpa_indep G I) (hmax : ∀ S, gpa_indep G S → S.card ≤ I.card)
    (h2 : 2 ≤ I.card) (hk : I.card < k) (L R : ℝ)
    (hL : IsGreatest (gpa_lhsSet (gpa_adjMat G)) L)
    (hR : IsGreatest (gpa_rhsSet (gpa_adjMat G)) R) :
    R / (k : ℝ) < L := by
  have hL' := gpa_lhs_isGreatest G I hI hmax (by omega) hk.le
  have hR' := gpa_rhs_isGreatest G I hI hmax
  rw [hL.unique hL', hR.unique hR']
  have haR : (2 : ℝ) ≤ I.card := by exact_mod_cast h2
  have hkR : (I.card : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hapos : (0 : ℝ) < I.card := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  rw [div_lt_iff₀ hkpos]
  have e : (1 - 1 / (I.card : ℝ) + 1 / (k : ℝ)) * k
      = k - k / (I.card : ℝ) + 1 := by field_simp
  rw [e]
  -- need: a < k - k/a + 1, i.e. (a-1)(k-a) > 0 after multiplying by a
  rw [← sub_pos]
  have : (k : ℝ) - k / (I.card : ℝ) + 1 - I.card
      = ((I.card : ℝ) - 1) * ((k : ℝ) - I.card) / I.card := by field_simp; ring
  rw [this]
  apply div_pos _ hapos
  apply mul_pos <;> linarith

/-- The path `0 - 2 - 1` on three vertices. -/
def gpa_path3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun i j => (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2))

instance gpa_path3_adj_decidable : DecidableRel gpa_path3.Adj := by
  unfold gpa_path3
  infer_instance

/-- In the path `0 - 2 - 1`, `{0, 1}` is a maximum independent set. -/
lemma gpa_path3_indep : gpa_indep gpa_path3 {0, 1} ∧
    ∀ S, gpa_indep gpa_path3 S → S.card ≤ ({0, 1} : Finset (Fin 3)).card := by
  refine ⟨by unfold gpa_indep gpa_path3; decide, ?_⟩
  intro S hS
  have : S ≠ Finset.univ := by
    rintro rfl
    exact hS 0 (Finset.mem_univ _) 2 (Finset.mem_univ _) (by unfold gpa_path3; decide)
  have hlt : S.card < 3 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 this)
    simpa using this
  have : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  omega

/-- Eq. (5.4) in the proof of Theorem 5 (hardness of costly information acquisition) of
arXiv:2209.01146 is false: it is not true that for every 0/1 matrix `e` the maximum of
`u*(σ) - h(σ)` over the simplex equals `(1/k)` times the maximum of `u*` over the cube.
On the path with three vertices the left side is `5/6` and the right side is `2/3`. -/
theorem gpa_eq54_false :
    ¬ (∀ (k : ℕ) (e : Fin k → Fin k → ℝ), (∀ i j, e i j = 0 ∨ e i j = 1) → ∀ (L R : ℝ),
        IsGreatest (gpa_lhsSet e) L → IsGreatest (gpa_rhsSet e) R → L = R / (k : ℝ)) := by
  intro h
  obtain ⟨hI, hmax⟩ := gpa_path3_indep
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hL := gpa_lhs_isGreatest gpa_path3 {0, 1} hI hmax (by rw [hc]; norm_num)
    (by rw [hc]; norm_num)
  have hR := gpa_rhs_isGreatest gpa_path3 {0, 1} hI hmax
  have hlt := gpa_eq54_fails_of_indep gpa_path3 {0, 1} hI hmax (by rw [hc]) (by rw [hc]; norm_num)
    _ _ hL hR
  have := h 3 (gpa_adjMat gpa_path3) (gpa_adjMat_zero_one gpa_path3) _ _ hL hR
  linarith

/-- The auxiliary claim `max_{x ∈ [0,1]^k} u*(x) ≤ 1` used in the proof of Eq. (5.4) of
arXiv:2209.01146 is false: on the path with three vertices the maximum is `2`. -/
theorem gpa_cube_max_le_one_false :
    ¬ (∀ (k : ℕ) (e : Fin k → Fin k → ℝ), (∀ i j, e i j = 0 ∨ e i j = 1) →
        ∀ x : Fin k → ℝ, x ∈ gpa_cube k → gpa_uStar e x ≤ 1) := by
  intro h
  obtain ⟨hI, _⟩ := gpa_path3_indep
  obtain ⟨hmem, hval⟩ := gpa_rhs_attain gpa_path3 {0, 1} hI
  have := h 3 (gpa_adjMat gpa_path3) (gpa_adjMat_zero_one gpa_path3) _ hmem
  rw [hval] at this
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hc] at this
  norm_num at this

#print axioms gpa_eq54_false
#print axioms gpa_eq54_fails_of_indep
#print axioms gpa_cube_max_le_one_false
