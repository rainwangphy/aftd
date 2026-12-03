import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.WeakDuality
import AFTD.Kb.Tcs.M

/-!
# single_game_reduction_lp_zero_sum

Topic: lp_duality   Node: 7a31b636b3fd

Provenance: formalization of a published result. Source: arXiv:2612.00930 Theorem 4 (Simplified Equivalence of Linear Programming and Zero-Sum Games)

Let m and n be finite types, A a real matrix of dimension m × n, b a real vector of dimension m, and c a real vector of dimension n. Let C be the block matrix fromBlocks 0 A (-Aᵀ) 0 of dimension (m ⊕ n) × (m ⊕ n), and let d = Sum.elim b (-c) be the vector of dimension m ⊕ n. Let M > 0 be a real bound such that if the system Cz ≤ d, d ⬝ᵥ z ≤ 0, z ≥ 0 is feasible in (m ⊕ n) → ℝ, then it has a solution z with ∑ i, z i ≤ M, and if infeasible, then there exists u ≥ 0 in (m ⊕ n) → ℝ with 0 ≤ Cᵀ *ᵥ u, d ⬝ᵥ u = -1, and ∑ i, u i ≤ M. Let η = 1 / (M + 1), and let G_M be the augmented payoff matrix of dimension (((m ⊕ n) ⊕ Unit) ⊕ Unit) × ((m ⊕ n) ⊕ Unit) formed by stacking the block matrix [C, -d; dᵀ, 0] with the row [dᵀ + η 1ᵀ, -η M]. Let p : (m ⊕ n) → ℝ and t : ℝ satisfy 0 ≤ p, 0 ≤ t, (∑ i, p i) + t = 1, and G_M *ᵥ (Sum.elim p (fun _ => t)) ≤ 0. Then: (i) the game has value zero in that there exist a row strategy q ≥ 0 on ((m ⊕ n) ⊕ Unit) ⊕ Unit with sum 1 guaranteeing 0 ≤ G_Mᵀ *ᵥ q, and a column strategy w ≥ 0 on (m ⊕ n) ⊕ Unit with sum 1 guaranteeing G_M *ᵥ w ≤ 0; (ii) if t > 0, then defining y = (1 / t) • (p ∘ Sum.inl) and x = (1 / t) • (p ∘ Sum.inr), x is an optimal solution to the primal linear program max c ⬝ᵥ x subject to Ax ≤ b, x ≥ 0, and y is an optimal solution to the dual linear program min b ⬝ᵥ y subject to Aᵀy ≥ c, y ≥ 0; (iii) if t = 0, then p satisfies 0 ≤ p, 0 ≤ Cᵀ *ᵥ p, and d ⬝ᵥ p < 0, certifying that the primal and dual linear programs cannot both be feasible.
-/

open Matrix

private lemma single_game_reduction_lp_zero_sum.C_transpose {m n : Type*} (A : Matrix m n ℝ) :
    (fromBlocks (0 : Matrix m m ℝ) A (-Aᵀ) (0 : Matrix n n ℝ))ᵀ =
    -(fromBlocks (0 : Matrix m m ℝ) A (-Aᵀ) (0 : Matrix n n ℝ)) := by
  rw [fromBlocks_transpose, fromBlocks_neg]; simp

private lemma single_game_reduction_lp_zero_sum.C_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (z : m ⊕ n → ℝ) :
    (fromBlocks (0 : Matrix m m ℝ) A (-Aᵀ) (0 : Matrix n n ℝ)) *ᵥ z =
      Sum.elim (A *ᵥ (z ∘ Sum.inr)) (fun j => -((Aᵀ) *ᵥ (z ∘ Sum.inl)) j) := by
  rw [fromBlocks_mulVec]; ext k; rcases k with k | k <;> simp [Matrix.neg_mulVec]

private lemma single_game_reduction_lp_zero_sum.d_dot {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (c : n → ℝ) (z : m ⊕ n → ℝ) :
    (Sum.elim b (-c)) ⬝ᵥ z = b ⬝ᵥ (z ∘ Sum.inl) - c ⬝ᵥ (z ∘ Sum.inr) := by
  rw [dotProduct_block]; simp [dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma single_game_reduction_lp_zero_sum.K_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m ⊕ n) (m ⊕ n) ℝ) (d : m ⊕ n → ℝ) (w : (m ⊕ n) ⊕ Unit → ℝ) :
    (fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ)))) *ᵥ w =
      Sum.elim (fun i => (C *ᵥ (w ∘ Sum.inl)) i + (-d i) * w (Sum.inr ())) (fun _ => d ⬝ᵥ (w ∘ Sum.inl)) := by
  rw [fromBlocks_mulVec]; ext k; rcases k with k | k <;> simp [Matrix.mulVec, dotProduct]

private lemma single_game_reduction_lp_zero_sum.K_transpose {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m ⊕ n) (m ⊕ n) ℝ) (d : m ⊕ n → ℝ) (hC : Cᵀ = -C) :
    (fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))ᵀ
      = -(fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ)))) := by
  ext i j; rcases i with (i | u) <;> rcases j with (j | v)
  · simpa using congr_fun (congr_fun hC i) j
  · simp
  · simp
  · simp

private lemma single_game_reduction_lp_zero_sum.fromRows_transpose {m1 m2 n : Type*}
    (A1 : Matrix m1 n ℝ) (A2 : Matrix m2 n ℝ) :
    (fromRows A1 A2)ᵀ = fromCols A1ᵀ A2ᵀ := by
  ext i j; rcases j with j | j <;> simp [Matrix.transpose_apply]

private lemma single_game_reduction_lp_zero_sum.row2_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (d : m ⊕ n → ℝ) (η M : ℝ) (w : (m ⊕ n) ⊕ Unit → ℝ) :
    (fromCols (Matrix.of (fun (_ : Unit) j => d j + η)) (Matrix.of (fun (_ : Unit) (_ : Unit) => -η * M))) *ᵥ w =
      (fun (_ : Unit) => d ⬝ᵥ (w ∘ Sum.inl) + η * (∑ j, w (Sum.inl j)) + (-η * M) * w (Sum.inr ())) := by
  rw [fromCols_mulVec]; funext u
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Fintype.sum_unique, Function.comp_apply]

private lemma single_game_reduction_lp_zero_sum.G_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m ⊕ n) (m ⊕ n) ℝ) (d : m ⊕ n → ℝ) (η M : ℝ) (w : (m ⊕ n) ⊕ Unit → ℝ)
    (hK : (fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))ᵀ
        = -(fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))) :
    (fromRows (fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))
        (fromCols (Matrix.of (fun (_ : Unit) j => d j + η)) (Matrix.of (fun (_ : Unit) (_ : Unit) => -η * M))))ᵀ
      *ᵥ (Sum.elim w (fun _ => (0:ℝ)))
      = -((fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ)))) *ᵥ w) := by
  rw [fromRows_transpose, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  change ((fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))ᵀ *ᵥ w
      + ((fromCols (Matrix.of (fun (_ : Unit) j => d j + η)) (Matrix.of (fun (_ : Unit) (_ : Unit) => -η * M)))ᵀ) *ᵥ (0 : Unit → ℝ)) = _
  rw [Matrix.mulVec_zero, add_zero, hK, Matrix.neg_mulVec]

private lemma single_game_reduction_lp_zero_sum.dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]; congr 1; ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

private lemma single_game_reduction_lp_zero_sum.dotProduct_smul_right {m : Type*} [Fintype m] (b y : m → ℝ) (t : ℝ) :
    b ⬝ᵥ (t • y) = t * (b ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private lemma single_game_reduction_lp_zero_sum.weak_duality {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {x : n → ℝ} {y : m → ℝ} (hx0 : 0 ≤ x) (hAx : A *ᵥ x ≤ b) (hy0 : 0 ≤ y) (hAy : c ≤ Aᵀ *ᵥ y) :
    c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  have h1 : c ⬝ᵥ x ≤ (Aᵀ *ᵥ y) ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAy j) (hx0 j)
  have h2 : (Aᵀ *ᵥ y) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_comm (Aᵀ *ᵥ y) x]; exact (single_game_reduction_lp_zero_sum.dotProduct_mulVec_transpose A x y).symm
  have h3 : (A *ᵥ x) ⬝ᵥ y ≤ b ⬝ᵥ y := by
    simp only [dotProduct]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAx i) (hy0 i)
  linarith

private lemma single_game_reduction_lp_zero_sum.aux
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (M : ℝ)
    (hM : 0 < M ∧
      ((∃ z : m ⊕ n → ℝ, 0 ≤ z ∧ (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧ (Sum.elim b (-c)) ⬝ᵥ z ≤ 0) →
        ∃ z : m ⊕ n → ℝ, 0 ≤ z ∧ (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧ (Sum.elim b (-c)) ⬝ᵥ z ≤ 0 ∧ (∑ i, z i) ≤ M) ∧
      ((¬ ∃ z : m ⊕ n → ℝ, 0 ≤ z ∧ (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧ (Sum.elim b (-c)) ⬝ᵥ z ≤ 0) →
        ∃ u : m ⊕ n → ℝ, 0 ≤ u ∧ 0 ≤ (fromBlocks 0 A (-Aᵀ) 0)ᵀ *ᵥ u ∧ (Sum.elim b (-c)) ⬝ᵥ u = -1 ∧ (∑ i, u i) ≤ M))
    (p : m ⊕ n → ℝ) (t : ℝ) (hp_nonneg : 0 ≤ p) (ht_nonneg : 0 ≤ t) (h_sum : (∑ i, p i) + t = 1)
    (h_col_eq : let C : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 A (-Aᵀ) 0
      let d : m ⊕ n → ℝ := Sum.elim b (-c)
      let η : ℝ := 1 / (M + 1)
      let G_M : Matrix (((m ⊕ n) ⊕ Unit) ⊕ Unit) ((m ⊕ n) ⊕ Unit) ℝ :=
        fromRows (fromBlocks C (Matrix.of (fun i _ => -d i)) (Matrix.of (fun _ j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))
          (fromCols (Matrix.of (fun _ j => d j + η)) (Matrix.of (fun _ _ => -η * M)))
      G_M *ᵥ (Sum.elim p (fun _ => t)) ≤ 0) :
    let C : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 A (-Aᵀ) 0
    let d : m ⊕ n → ℝ := Sum.elim b (-c)
    let η : ℝ := 1 / (M + 1)
    let G_M : Matrix (((m ⊕ n) ⊕ Unit) ⊕ Unit) ((m ⊕ n) ⊕ Unit) ℝ :=
      fromRows (fromBlocks C (Matrix.of (fun i _ => -d i)) (Matrix.of (fun _ j => d j)) (Matrix.of (fun _ _ => (0:ℝ))))
        (fromCols (Matrix.of (fun _ j => d j + η)) (Matrix.of (fun _ _ => -η * M)))
    ((∃ q : ((m ⊕ n) ⊕ Unit) ⊕ Unit → ℝ, 0 ≤ q ∧ (∑ i, q i = 1) ∧ 0 ≤ G_Mᵀ *ᵥ q) ∧
      (∃ w : (m ⊕ n) ⊕ Unit → ℝ, 0 ≤ w ∧ (∑ j, w j = 1) ∧ G_M *ᵥ w ≤ 0)) ∧
    (0 < t →
      let y := fun i => (1 / t) * p (Sum.inl i)
      let x := fun j => (1 / t) * p (Sum.inr j)
      (A *ᵥ x ≤ b ∧ 0 ≤ x ∧ (∀ x', A *ᵥ x' ≤ b → 0 ≤ x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x)) ∧
      (c ≤ Aᵀ *ᵥ y ∧ 0 ≤ y ∧ (∀ y', c ≤ Aᵀ *ᵥ y' → 0 ≤ y' → b ⬝ᵥ y ≤ b ⬝ᵥ y'))) ∧
    (t = 0 →
      (0 ≤ p ∧ 0 ≤ Cᵀ *ᵥ p ∧ d ⬝ᵥ p < 0) ∧
      ¬ ((∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) ∧ (∃ y, 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y))) := by
  dsimp only at h_col_eq ⊢
  set C : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 A (-Aᵀ) 0 with hCdef
  set d : m ⊕ n → ℝ := Sum.elim b (-c) with hddef
  set η : ℝ := 1 / (M + 1) with hηdef
  set K : Matrix ((m ⊕ n) ⊕ Unit) ((m ⊕ n) ⊕ Unit) ℝ :=
    fromBlocks C (Matrix.of (fun i (_ : Unit) => -d i)) (Matrix.of (fun (_ : Unit) j => d j)) (Matrix.of (fun _ _ => (0:ℝ))) with hKdef
  set row2 : Matrix Unit ((m ⊕ n) ⊕ Unit) ℝ :=
    fromCols (Matrix.of (fun (_ : Unit) j => d j + η)) (Matrix.of (fun (_ : Unit) (_ : Unit) => -η * M)) with hrow2def
  set G : Matrix (((m ⊕ n) ⊕ Unit) ⊕ Unit) ((m ⊕ n) ⊕ Unit) ℝ := fromRows K row2 with hGdef
  obtain ⟨hMpos, hMfeas, hMinfeas⟩ := hM
  have hC : Cᵀ = -C := by rw [hCdef]; exact single_game_reduction_lp_zero_sum.C_transpose A
  have hηpos : 0 < η := by rw [hηdef]; exact div_pos one_pos (by linarith)
  have hqformula : ∀ w : (m ⊕ n) ⊕ Unit → ℝ,
      Gᵀ *ᵥ (Sum.elim w (fun _ => (0:ℝ))) = -(K *ᵥ w) := by
    intro w; rw [hGdef, hKdef, hrow2def]
    exact single_game_reduction_lp_zero_sum.G_transpose_mulVec C d η M w (single_game_reduction_lp_zero_sum.K_transpose C d hC)
  have hCmv : C *ᵥ p = Sum.elim (A *ᵥ (p ∘ Sum.inr)) (fun j => -((Aᵀ) *ᵥ (p ∘ Sum.inl)) j) := by
    rw [hCdef]; exact single_game_reduction_lp_zero_sum.C_mulVec A p
  have hKform : K *ᵥ (Sum.elim p (fun _ => t)) = Sum.elim (fun i => (C *ᵥ p) i + (-d i) * t) (fun _ => d ⬝ᵥ p) := by
    rw [hKdef, single_game_reduction_lp_zero_sum.K_mulVec C d (Sum.elim p (fun _ => t))]; simp only [Sum.elim_comp_inl, Sum.elim_inr]
  have hr2form : row2 *ᵥ (Sum.elim p (fun _ => t)) = (fun _ => d ⬝ᵥ p + η * (∑ j, p j) + (-η * M) * t) := by
    rw [hrow2def, single_game_reduction_lp_zero_sum.row2_mulVec d η M (Sum.elim p (fun _ => t))]
    simp only [Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl]
  have hcol : G *ᵥ (Sum.elim p (fun _ => t)) ≤ 0 := h_col_eq
  rw [hGdef, fromRows_mulVec] at hcol
  have hKrow : K *ᵥ (Sum.elim p (fun _ => t)) ≤ 0 := fun k => hcol (Sum.inl k)
  have hr2row : row2 *ᵥ (Sum.elim p (fun _ => t)) ≤ 0 := fun u => hcol (Sum.inr u)
  have hbase : ∀ i : m ⊕ n, (C *ᵥ p) i + (-d i) * t ≤ 0 := by
    intro i; have h := hKrow (Sum.inl i); rw [hKform] at h; simpa using h
  have hd_dot : d ⬝ᵥ p ≤ 0 := by
    have h := hKrow (Sum.inr ()); rw [hKform] at h; simpa using h
  have hrow2_le : d ⬝ᵥ p + η * (∑ j, p j) + (-η * M) * t ≤ 0 := by
    have h := hr2row (); rw [hr2form] at h; simpa using h
  have finish : ∀ (w : (m ⊕ n) ⊕ Unit → ℝ), 0 ≤ w → (∑ j, w j = 1) → K *ᵥ w ≤ 0 → row2 *ᵥ w ≤ 0 →
      (∃ q : ((m ⊕ n) ⊕ Unit) ⊕ Unit → ℝ, 0 ≤ q ∧ (∑ i, q i = 1) ∧ 0 ≤ Gᵀ *ᵥ q) ∧
      (∃ w' : (m ⊕ n) ⊕ Unit → ℝ, 0 ≤ w' ∧ (∑ j, w' j = 1) ∧ G *ᵥ w' ≤ 0) := by
    intro w hw0 hws hKw hrw
    constructor
    · refine ⟨Sum.elim w (fun _ => (0:ℝ)), ?_, ?_, ?_⟩
      · intro k; rcases k with k | u
        · exact hw0 k
        · exact le_refl 0
      · rw [Fintype.sum_sum_type]; simp [hws]
      · rw [hqformula w]; exact neg_nonneg.mpr hKw
    · refine ⟨w, hw0, hws, ?_⟩
      rw [hGdef, fromRows_mulVec]; intro k; rcases k with k | u
      · exact hKw k
      · exact hrw u
  refine ⟨?_, ?_, ?_⟩
  · by_cases hfeas : ∃ z : m ⊕ n → ℝ, 0 ≤ z ∧ (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧ (Sum.elim b (-c)) ⬝ᵥ z ≤ 0
    · obtain ⟨z, hz0, hzC, hzd, hzsum⟩ := hMfeas hfeas
      have hzC' : C *ᵥ z ≤ d := hzC
      have hzd' : d ⬝ᵥ z ≤ 0 := hzd
      set S : ℝ := ∑ i, z i with hSdef
      have hS0 : 0 ≤ S := hSdef ▸ Finset.sum_nonneg (fun i _ => hz0 i)
      have hSM : S ≤ M := hSdef ▸ hzsum
      set v : (m ⊕ n) ⊕ Unit → ℝ := Sum.elim z (fun _ => (1:ℝ)) with hvdef
      have hvil : (v ∘ Sum.inl) = z := by rw [hvdef]; rfl
      have hvir : v (Sum.inr ()) = 1 := by rw [hvdef]; rfl
      have hsumv' : (∑ j : m ⊕ n, v (Sum.inl j)) = S := by rw [hvdef]; simp [hSdef]
      have hv0 : 0 ≤ v := by
        rw [hvdef]; intro k; rcases k with k | u
        · exact hz0 k
        · exact zero_le_one
      have hKv : K *ᵥ v ≤ 0 := by
        rw [hKdef, single_game_reduction_lp_zero_sum.K_mulVec C d v]; intro k; simp only [Pi.zero_apply]; rcases k with k | u
        · simp only [Sum.elim_inl]; rw [hvil, hvir, mul_one]; linarith [hzC' k]
        · simp only [Sum.elim_inr]; rw [hvil]; exact hzd'
      have hr2v : row2 *ᵥ v ≤ 0 := by
        rw [hrow2def, single_game_reduction_lp_zero_sum.row2_mulVec d η M v]; intro u; simp only [Pi.zero_apply]
        change d ⬝ᵥ (v ∘ Sum.inl) + η * (∑ j, v (Sum.inl j)) + (-η * M) * v (Sum.inr ()) ≤ 0
        rw [hvil, hsumv', hvir, mul_one]
        have hle : η * (S - M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hηpos) (by linarith)
        have hb : η * S + (-η * M) = η * (S - M) := by ring
        linarith [hzd', hle, hb]
      have h1S : 0 < 1 + S := by linarith
      have hc0 : (0:ℝ) ≤ 1 / (1 + S) := le_of_lt (div_pos one_pos h1S)
      have hw0 : 0 ≤ (1 / (1 + S)) • v := by intro k; exact mul_nonneg hc0 (hv0 k)
      have hvsum : (∑ j : (m ⊕ n) ⊕ Unit, v j) = S + 1 := by rw [hvdef, Fintype.sum_sum_type]; simp [hSdef]
      have hws : (∑ j, ((1 / (1 + S)) • v) j) = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, hvsum]
        have hne : (1:ℝ) + S ≠ 0 := ne_of_gt h1S
        field_simp; ring
      have hKw : K *ᵥ ((1 / (1 + S)) • v) ≤ 0 := by
        rw [Matrix.mulVec_smul]; intro k; exact mul_nonpos_of_nonneg_of_nonpos hc0 (by simpa using hKv k)
      have hroww : row2 *ᵥ ((1 / (1 + S)) • v) ≤ 0 := by
        rw [Matrix.mulVec_smul]; intro k; exact mul_nonpos_of_nonneg_of_nonpos hc0 (by simpa using hr2v k)
      exact finish _ hw0 hws hKw hroww
    · obtain ⟨u, hu0, huC, hud, husum⟩ := hMinfeas hfeas
      have huC' : 0 ≤ Cᵀ *ᵥ u := huC
      have hud' : d ⬝ᵥ u = -1 := hud
      have huCneg : C *ᵥ u ≤ 0 := by
        have h := huC'; rw [hC, Matrix.neg_mulVec] at h; exact neg_nonneg.mp h
      set U : ℝ := ∑ i, u i with hUdef
      have hUge : 0 ≤ U := hUdef ▸ Finset.sum_nonneg (fun i _ => hu0 i)
      have hUM : U ≤ M := hUdef ▸ husum
      have hUpos : 0 < U := by
        refine lt_of_le_of_ne hUge (Ne.symm ?_)
        intro hU0
        have huz : u = 0 := by
          funext i
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu0 j)).mp (hUdef ▸ hU0) i (Finset.mem_univ i)
        have hd0 : d ⬝ᵥ u = 0 := by rw [huz]; simp
        rw [hud'] at hd0; norm_num at hd0
      set v : (m ⊕ n) ⊕ Unit → ℝ := Sum.elim u (fun _ => (0:ℝ)) with hvdef
      have hvil : (v ∘ Sum.inl) = u := by rw [hvdef]; rfl
      have hvir : v (Sum.inr ()) = 0 := by rw [hvdef]; rfl
      have hsumv' : (∑ j : m ⊕ n, v (Sum.inl j)) = U := by rw [hvdef]; simp [hUdef]
      have hv0 : 0 ≤ v := by
        rw [hvdef]; intro k; rcases k with k | u'
        · exact hu0 k
        · exact le_refl 0
      have hKv : K *ᵥ v ≤ 0 := by
        rw [hKdef, single_game_reduction_lp_zero_sum.K_mulVec C d v]; intro k; simp only [Pi.zero_apply]; rcases k with k | u'
        · simp only [Sum.elim_inl]; rw [hvil, hvir, mul_zero, add_zero]; exact huCneg k
        · simp only [Sum.elim_inr]; rw [hvil]; rw [hud']; norm_num
      have hr2v : row2 *ᵥ v ≤ 0 := by
        rw [hrow2def, single_game_reduction_lp_zero_sum.row2_mulVec d η M v]; intro u'; simp only [Pi.zero_apply]
        change d ⬝ᵥ (v ∘ Sum.inl) + η * (∑ j, v (Sum.inl j)) + (-η * M) * v (Sum.inr ()) ≤ 0
        rw [hvil, hsumv', hvir, mul_zero, add_zero]
        have hηM : η * M < 1 := by
          rw [hηdef]; have hpos : (0:ℝ) < M + 1 := by linarith
          rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]; linarith
        have hle : η * U ≤ η * M := mul_le_mul_of_nonneg_left hUM (le_of_lt hηpos)
        rw [hud']; linarith
      have hUi : 0 < 1 / U := div_pos one_pos hUpos
      have hc0 : (0:ℝ) ≤ 1 / U := le_of_lt hUi
      have hw0 : 0 ≤ (1 / U) • v := by intro k; exact mul_nonneg hc0 (hv0 k)
      have hvsum : (∑ j : (m ⊕ n) ⊕ Unit, v j) = U := by rw [hvdef, Fintype.sum_sum_type]; simp [hUdef]
      have hws : (∑ j, ((1 / U) • v) j) = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, hvsum]; field_simp
      have hKw : K *ᵥ ((1 / U) • v) ≤ 0 := by
        rw [Matrix.mulVec_smul]; intro k; exact mul_nonpos_of_nonneg_of_nonpos hc0 (by simpa using hKv k)
      have hroww : row2 *ᵥ ((1 / U) • v) ≤ 0 := by
        rw [Matrix.mulVec_smul]; intro k; exact mul_nonpos_of_nonneg_of_nonpos hc0 (by simpa using hr2v k)
      exact finish _ hw0 hws hKw hroww
  · intro ht
    set y : m → ℝ := fun i => (1 / t) * p (Sum.inl i) with hydef
    set x : n → ℝ := fun j => (1 / t) * p (Sum.inr j) with hxdef
    have hxi : ∀ i, (A *ᵥ x) i = (1/t) * ((C *ᵥ p) (Sum.inl i)) := by
      intro i
      rw [show x = (1/t) • (p ∘ Sum.inr) from rfl, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, hCmv, Sum.elim_inl]
    have hAx : A *ᵥ x ≤ b := by
      intro i
      have hdi : d (Sum.inl i) = b i := by rw [hddef]; rfl
      have hbi : (C *ᵥ p) (Sum.inl i) ≤ b i * t := by
        have h := hbase (Sum.inl i); rw [hdi] at h; linarith
      rw [hxi i]
      have ht1 : 0 < 1/t := div_pos one_pos ht
      calc (1/t) * (C *ᵥ p) (Sum.inl i) ≤ (1/t) * (b i * t) := mul_le_mul_of_nonneg_left hbi (le_of_lt ht1)
        _ = b i := by field_simp
    have hx0 : 0 ≤ x := by intro j; rw [hxdef]; exact mul_nonneg (le_of_lt (div_pos one_pos ht)) (hp_nonneg _)
    have hyj : ∀ j, (Aᵀ *ᵥ y) j = (1/t) * (-((C *ᵥ p) (Sum.inr j))) := by
      intro j
      rw [show y = (1/t) • (p ∘ Sum.inl) from rfl, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, hCmv, Sum.elim_inr]; ring
    have hAy : c ≤ Aᵀ *ᵥ y := by
      intro j
      have hdj : d (Sum.inr j) = - c j := by rw [hddef]; rfl
      have hbj : c j * t ≤ -((C *ᵥ p) (Sum.inr j)) := by
        have h := hbase (Sum.inr j); rw [hdj] at h; linarith
      rw [hyj j]
      have ht1 : 0 < 1/t := div_pos one_pos ht
      have h := mul_le_mul_of_nonneg_left hbj (le_of_lt ht1)
      rwa [show (1/t) * (c j * t) = c j from by field_simp] at h
    have hy0 : 0 ≤ y := by intro i; rw [hydef]; exact mul_nonneg (le_of_lt (div_pos one_pos ht)) (hp_nonneg _)
    have hpinl : p ∘ Sum.inl = t • y := by
      funext i; simp only [Function.comp_apply, hydef, Pi.smul_apply, smul_eq_mul]; field_simp
    have hpinr : p ∘ Sum.inr = t • x := by
      funext j; simp only [Function.comp_apply, hxdef, Pi.smul_apply, smul_eq_mul]; field_simp
    have hbp : b ⬝ᵥ (p ∘ Sum.inl) = t * (b ⬝ᵥ y) := by rw [hpinl, single_game_reduction_lp_zero_sum.dotProduct_smul_right]
    have hcp : c ⬝ᵥ (p ∘ Sum.inr) = t * (c ⬝ᵥ x) := by rw [hpinr, single_game_reduction_lp_zero_sum.dotProduct_smul_right]
    have hdcomp : d ⬝ᵥ p = t * (b ⬝ᵥ y - c ⬝ᵥ x) := by
      rw [hddef, single_game_reduction_lp_zero_sum.d_dot b c p, hbp, hcp]; ring
    have hweak : c ⬝ᵥ x ≤ b ⬝ᵥ y := single_game_reduction_lp_zero_sum.weak_duality A b c hx0 hAx hy0 hAy
    have hbdiff : 0 ≤ b ⬝ᵥ y - c ⬝ᵥ x := by linarith
    have hcomp0 : t * (b ⬝ᵥ y - c ⬝ᵥ x) = 0 := by
      apply le_antisymm _ (mul_nonneg (le_of_lt ht) hbdiff)
      rw [← hdcomp]; exact hd_dot
    have hbceq : b ⬝ᵥ y = c ⬝ᵥ x := by
      have ht0 : t ≠ 0 := ne_of_gt ht
      have := (mul_eq_zero.mp hcomp0).resolve_left ht0
      linarith
    refine ⟨⟨hAx, hx0, ?_⟩, ⟨hAy, hy0, ?_⟩⟩
    · intro x' hAx' hx0'
      have := single_game_reduction_lp_zero_sum.weak_duality A b c hx0' hAx' hy0 hAy
      linarith
    · intro y' hAy' hy0'
      have := single_game_reduction_lp_zero_sum.weak_duality A b c hx0 hAx hy0' hAy'
      linarith
  · intro ht0
    have hsum1 : (∑ i, p i) = 1 := by linarith [h_sum, ht0]
    have hCp : C *ᵥ p ≤ 0 := by
      intro i; have h := hbase i; rw [ht0] at h; simpa using h
    have hCt : 0 ≤ Cᵀ *ᵥ p := by
      rw [hC, Matrix.neg_mulVec]; exact neg_nonneg.mpr hCp
    have hdp_neg : d ⬝ᵥ p < 0 := by
      have h := hrow2_le; rw [ht0, hsum1] at h; linarith [hηpos]
    have hAp : A *ᵥ (p ∘ Sum.inr) ≤ 0 := by
      intro i; have h := hCp (Sum.inl i); rw [hCmv] at h; simpa using h
    have hAtp : 0 ≤ Aᵀ *ᵥ (p ∘ Sum.inl) := by
      intro j; have h := hCp (Sum.inr j); rw [hCmv] at h
      simp only [Sum.elim_inr, Pi.zero_apply] at h
      show 0 ≤ (Aᵀ *ᵥ (p ∘ Sum.inl)) j; linarith
    refine ⟨⟨hp_nonneg, hCt, hdp_neg⟩, ?_⟩
    rintro ⟨⟨x, hx0, hAx⟩, ⟨y, hy0, hAy⟩⟩
    have hb0 : 0 ≤ b ⬝ᵥ (p ∘ Sum.inl) := by
      have hp0 : 0 ≤ (p ∘ Sum.inl) := fun i => hp_nonneg (Sum.inl i)
      have h1 : (A *ᵥ x) ⬝ᵥ (p ∘ Sum.inl) ≤ b ⬝ᵥ (p ∘ Sum.inl) := by
        simp only [dotProduct]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAx i) (hp0 i)
      have h2 : (A *ᵥ x) ⬝ᵥ (p ∘ Sum.inl) = x ⬝ᵥ (Aᵀ *ᵥ (p ∘ Sum.inl)) := single_game_reduction_lp_zero_sum.dotProduct_mulVec_transpose A x (p ∘ Sum.inl)
      have h3 : 0 ≤ x ⬝ᵥ (Aᵀ *ᵥ (p ∘ Sum.inl)) := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hx0 i) (hAtp i)
      linarith
    have hc0 : c ⬝ᵥ (p ∘ Sum.inr) ≤ 0 := by
      have hp0 : 0 ≤ (p ∘ Sum.inr) := fun j => hp_nonneg (Sum.inr j)
      have h1 : c ⬝ᵥ (p ∘ Sum.inr) ≤ (Aᵀ *ᵥ y) ⬝ᵥ (p ∘ Sum.inr) := by
        simp only [dotProduct]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAy j) (hp0 j)
      have h2 : (Aᵀ *ᵥ y) ⬝ᵥ (p ∘ Sum.inr) = (A *ᵥ (p ∘ Sum.inr)) ⬝ᵥ y := by
        rw [dotProduct_comm (Aᵀ *ᵥ y) (p ∘ Sum.inr)]; exact (single_game_reduction_lp_zero_sum.dotProduct_mulVec_transpose A (p ∘ Sum.inr) y).symm
      have h3 : (A *ᵥ (p ∘ Sum.inr)) ⬝ᵥ y ≤ 0 := by
        simp only [dotProduct]; exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hAp i) (hy0 i)
      linarith
    have hd0 : 0 ≤ d ⬝ᵥ p := by rw [hddef, single_game_reduction_lp_zero_sum.d_dot b c p]; linarith
    linarith

open Matrix in
/-- Single-game reduction of linear programming to a zero-sum game via augmented payoff matrix (arXiv:2612.00930 Theorem 4). -/
theorem single_game_reduction_lp_zero_sum
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (M : ℝ)
    (hM : 0 < M ∧
      ((∃ z : m ⊕ n → ℝ, 0 ≤ z ∧
          (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧
          (Sum.elim b (-c)) ⬝ᵥ z ≤ 0) →
        ∃ z : m ⊕ n → ℝ, 0 ≤ z ∧
          (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧
          (Sum.elim b (-c)) ⬝ᵥ z ≤ 0 ∧
          (∑ i, z i) ≤ M) ∧
      ((¬ ∃ z : m ⊕ n → ℝ, 0 ≤ z ∧
          (fromBlocks 0 A (-Aᵀ) 0) *ᵥ z ≤ Sum.elim b (-c) ∧
          (Sum.elim b (-c)) ⬝ᵥ z ≤ 0) →
        ∃ u : m ⊕ n → ℝ, 0 ≤ u ∧
          0 ≤ (fromBlocks 0 A (-Aᵀ) 0)ᵀ *ᵥ u ∧
          (Sum.elim b (-c)) ⬝ᵥ u = -1 ∧
          (∑ i, u i) ≤ M))
    (p : m ⊕ n → ℝ) (t : ℝ)
    (hp_nonneg : 0 ≤ p) (ht_nonneg : 0 ≤ t)
    (h_sum : (∑ i, p i) + t = 1)
    (h_col_eq :
      let C : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 A (-Aᵀ) 0
      let d : m ⊕ n → ℝ := Sum.elim b (-c)
      let η : ℝ := 1 / (M + 1)
      let G_M : Matrix (((m ⊕ n) ⊕ Unit) ⊕ Unit) ((m ⊕ n) ⊕ Unit) ℝ :=
        fromRows
          (fromBlocks C (fun i _ => -d i) (fun _ j => d j) (fun _ _ => 0))
          (fromCols (fun _ j => d j + η) (fun _ _ => -η * M))
      G_M *ᵥ (Sum.elim p (fun _ => t)) ≤ 0) :
    let C : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 0 A (-Aᵀ) 0
    let d : m ⊕ n → ℝ := Sum.elim b (-c)
    let η : ℝ := 1 / (M + 1)
    let G_M : Matrix (((m ⊕ n) ⊕ Unit) ⊕ Unit) ((m ⊕ n) ⊕ Unit) ℝ :=
      fromRows
        (fromBlocks C (fun i _ => -d i) (fun _ j => d j) (fun _ _ => 0))
        (fromCols (fun _ j => d j + η) (fun _ _ => -η * M))
    ((∃ q : ((m ⊕ n) ⊕ Unit) ⊕ Unit → ℝ, 0 ≤ q ∧ (∑ i, q i = 1) ∧ 0 ≤ G_Mᵀ *ᵥ q) ∧
      (∃ w : (m ⊕ n) ⊕ Unit → ℝ, 0 ≤ w ∧ (∑ j, w j = 1) ∧ G_M *ᵥ w ≤ 0)) ∧
    (0 < t →
      let y := fun i => (1 / t) * p (Sum.inl i)
      let x := fun j => (1 / t) * p (Sum.inr j)
      (A *ᵥ x ≤ b ∧ 0 ≤ x ∧ (∀ x', A *ᵥ x' ≤ b → 0 ≤ x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x)) ∧
      (c ≤ Aᵀ *ᵥ y ∧ 0 ≤ y ∧ (∀ y', c ≤ Aᵀ *ᵥ y' → 0 ≤ y' → b ⬝ᵥ y ≤ b ⬝ᵥ y'))) ∧
    (t = 0 →
      (0 ≤ p ∧ 0 ≤ Cᵀ *ᵥ p ∧ d ⬝ᵥ p < 0) ∧
      ¬ ((∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) ∧ (∃ y, 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y))) := by
  exact single_game_reduction_lp_zero_sum.aux A b c M hM p t hp_nonneg ht_nonneg h_sum h_col_eq
