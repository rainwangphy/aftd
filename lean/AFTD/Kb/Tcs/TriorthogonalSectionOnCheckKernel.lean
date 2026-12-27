import AFTD.Prelude
import AFTD.Kb.Tcs.FiveEdgeConnectedBalancedModSixFlowHasBinarySolution
import AFTD.Kb.Tcs.IsTriorthogonalMatrix

/-!
# triorthogonal_section_on_check_kernel

Topic: information   Node: 7b79c399651d

Provenance: helper lemma. arXiv:2612.41005 Section III, Proposition 2 proof

Let B be an h by n binary check matrix with even-weight rows and L a k by n binary logical matrix with odd-weight rows such that the vertical block matrix [B; L] is triorthogonal. For any check vector e in the row space of B, the column restrictions B_A and L_A to the set of coordinates A = {i : Fin n | e i = 0} where e vanishes satisfy B_A * L_Aᵀ = 0 and L_A * L_Aᵀ = 1.
-/

lemma triorthogonal_section_on_check_kernel_zmod2_sq (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma triorthogonal_section_on_check_kernel_sum_sub_mul {n : ℕ} (e : Fin n → ZMod 2) (f : Fin n → ZMod 2) :
    let A := { i : Fin n // e i = 0 }
    (∑ a : A, f a.val) = ∑ c : Fin n, f c * (1 - e c) := by
  intro A
  have h1 : (∑ a : A, f a.val) = ∑ c : Fin n, if e c = 0 then f c else 0 :=
    in1734_sum_sub (fun c => e c = 0) f
  rw [h1]
  apply Finset.sum_congr rfl
  intro c _
  have h2 : ∀ (x : ZMod 2) (y : ZMod 2), (if x = 0 then y else 0) = y * (1 - x) := by
    decide
  exact h2 (e c) (f c)

lemma triorthogonal_section_on_check_kernel_triple_inl {h k n : ℕ}
    (B : Matrix (Fin h) (Fin n) (ZMod 2)) (L : Matrix (Fin k) (Fin n) (ZMod 2))
    (h_tri : is_triorthogonal_matrix (Matrix.fromRows B L))
    (h_B : ∀ i : Fin h, ∑ c : Fin n, B i c = 0)
    (l : Fin h) (r s : Sum (Fin h) (Fin k)) :
    ∑ c : Fin n, Matrix.fromRows B L (Sum.inl l) c * Matrix.fromRows B L r c * Matrix.fromRows B L s c = 0 := by
  let M := Matrix.fromRows B L
  have h1 := h_tri.1
  have h2 := h_tri.2
  change ∑ c : Fin n, M (Sum.inl l) c * M r c * M s c = 0
  by_cases hlr : Sum.inl l = r
  · by_cases hrs : r = s
    · have hr : r = Sum.inl l := hlr.symm
      have hs : s = Sum.inl l := hrs ▸ hr
      have hrew : (fun c => M (Sum.inl l) c * M r c * M s c) = fun c => B l c := by
        funext c
        rw [hr, hs]
        have hm : M (Sum.inl l) c = B l c := by simp [M]
        rw [hm, triorthogonal_section_on_check_kernel_zmod2_sq, triorthogonal_section_on_check_kernel_zmod2_sq]
      rw [hrew]
      exact h_B l
    · have hrew : (fun c => M (Sum.inl l) c * M r c * M s c) = fun c => M r c * M s c := by
        funext c
        rw [← hlr]
        have : M (Sum.inl l) c * M (Sum.inl l) c * M s c = (M (Sum.inl l) c * M (Sum.inl l) c) * M s c := by ring
        rw [this, triorthogonal_section_on_check_kernel_zmod2_sq, hlr]
      rw [hrew]
      exact h1 r s hrs
  · by_cases hls : Sum.inl l = s
    · have hrew : (fun c => M (Sum.inl l) c * M r c * M s c) = fun c => M r c * M (Sum.inl l) c := by
        funext c
        rw [← hls]
        have : M (Sum.inl l) c * M r c * M (Sum.inl l) c = M r c * (M (Sum.inl l) c * M (Sum.inl l) c) := by ring
        rw [this, triorthogonal_section_on_check_kernel_zmod2_sq]
      rw [hrew]
      have : (∑ c : Fin n, M r c * M (Sum.inl l) c) = ∑ c : Fin n, M (Sum.inl l) c * M r c := by
        apply Finset.sum_congr rfl
        intro c _
        ring
      rw [this]
      exact h1 (Sum.inl l) r hlr
    · by_cases hrs : r = s
      · have hrew : (fun c => M (Sum.inl l) c * M r c * M s c) = fun c => M (Sum.inl l) c * M r c := by
          funext c
          rw [← hrs]
          have : M (Sum.inl l) c * M r c * M r c = M (Sum.inl l) c * (M r c * M r c) := by ring
          rw [this, triorthogonal_section_on_check_kernel_zmod2_sq]
        rw [hrew]
        exact h1 (Sum.inl l) r hlr
      · exact h2 (Sum.inl l) r s hlr hls hrs

lemma triorthogonal_section_on_check_kernel_triple_span {h k n : ℕ}
    (B : Matrix (Fin h) (Fin n) (ZMod 2)) (L : Matrix (Fin k) (Fin n) (ZMod 2))
    (h_tri : is_triorthogonal_matrix (Matrix.fromRows B L))
    (h_B : ∀ i : Fin h, ∑ c : Fin n, B i c = 0)
    (e : Fin n → ZMod 2) (he : e ∈ Submodule.span (ZMod 2) (Set.range B))
    (r s : Sum (Fin h) (Fin k)) :
    ∑ c : Fin n, e c * Matrix.fromRows B L r c * Matrix.fromRows B L s c = 0 := by
  induction he using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l, rfl⟩
    have h := triorthogonal_section_on_check_kernel_triple_inl B L h_tri h_B l r s
    have : (fun c => B l c * Matrix.fromRows B L r c * Matrix.fromRows B L s c) =
        fun c => Matrix.fromRows B L (Sum.inl l) c * Matrix.fromRows B L r c * Matrix.fromRows B L s c := by
      funext c
      simp
    rw [← this] at h
    exact h
  | zero =>
    simp
  | add x y hx hy ihx ihy =>
    have : (fun c => (x + y) c * Matrix.fromRows B L r c * Matrix.fromRows B L s c) =
        fun c => (x c * Matrix.fromRows B L r c * Matrix.fromRows B L s c +
                 y c * Matrix.fromRows B L r c * Matrix.fromRows B L s c) := by
      funext c
      simp only [Pi.add_apply]
      ring
    rw [this, Finset.sum_add_distrib, ihx, ihy, add_zero]
  | smul a x hx ih =>
    have : (fun c => (a • x) c * Matrix.fromRows B L r c * Matrix.fromRows B L s c) =
        fun c => a * (x c * Matrix.fromRows B L r c * Matrix.fromRows B L s c) := by
      funext c
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, ← Finset.mul_sum, ih, mul_zero]

/-- The transpose of the column restriction of the logical matrix L to the zero-support of a check vector forms an exact section of the restricted check matrix and logical matrix. -/
theorem triorthogonal_section_on_check_kernel {h k n : ℕ}
    (B : Matrix (Fin h) (Fin n) (ZMod 2)) (L : Matrix (Fin k) (Fin n) (ZMod 2))
    (h_tri : is_triorthogonal_matrix (Matrix.fromRows B L))
    (h_B : ∀ i : Fin h, ∑ c : Fin n, B i c = 0)
    (h_L : ∀ j : Fin k, ∑ c : Fin n, L j c = 1)
    (e : Fin n → ZMod 2) (he : e ∈ Submodule.span (ZMod 2) (Set.range B)) :
    let A := { i : Fin n // e i = 0 }
    let BA : Matrix (Fin h) A (ZMod 2) := Matrix.of fun i j => B i j.val
    let LA : Matrix (Fin k) A (ZMod 2) := Matrix.of fun i j => L i j.val
    BA * Matrix.transpose LA = 0 ∧ LA * Matrix.transpose LA = 1 := by
  intro A BA LA
  have h_orth : ∀ (r s : Sum (Fin h) (Fin k)), r ≠ s → ∑ c : Fin n, Matrix.fromRows B L r c * Matrix.fromRows B L s c = 0 :=
    h_tri.1
  have h_BA_LA : BA * Matrix.transpose LA = 0 := by
    ext i j
    simp only [BA, LA, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    have hsum := triorthogonal_section_on_check_kernel_sum_sub_mul e (fun c => B i c * L j c)
    change (∑ a : A, B i a.val * L j a.val) = 0
    rw [hsum]
    have hsplit : (∑ c : Fin n, (B i c * L j c) * (1 - e c)) =
        (∑ c : Fin n, B i c * L j c) - ∑ c : Fin n, (B i c * L j c) * e c := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hsplit]
    have h_prod_zero : (∑ c : Fin n, B i c * L j c) = 0 := by
      have : (fun c => B i c * L j c) = fun c => Matrix.fromRows B L (Sum.inl i) c * Matrix.fromRows B L (Sum.inr j) c := by
        funext c; simp
      rw [this]
      exact h_orth (Sum.inl i) (Sum.inr j) (by intro h; cases h)
    have h_triple_zero : (∑ c : Fin n, (B i c * L j c) * e c) = 0 := by
      have : (fun c => (B i c * L j c) * e c) = fun c => e c * Matrix.fromRows B L (Sum.inl i) c * Matrix.fromRows B L (Sum.inr j) c := by
        funext c; simp; ring
      rw [this]
      exact triorthogonal_section_on_check_kernel_triple_span B L h_tri h_B e he (Sum.inl i) (Sum.inr j)
    rw [h_prod_zero, h_triple_zero, sub_zero]
  refine ⟨h_BA_LA, ?_⟩
  ext j1 j2
  simp only [LA, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum := triorthogonal_section_on_check_kernel_sum_sub_mul e (fun c => L j1 c * L j2 c)
  change (∑ a : A, L j1 a.val * L j2 a.val) = if j1 = j2 then 1 else 0
  rw [hsum]
  have hsplit : (∑ c : Fin n, (L j1 c * L j2 c) * (1 - e c)) =
      (∑ c : Fin n, L j1 c * L j2 c) - ∑ c : Fin n, (L j1 c * L j2 c) * e c := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hsplit]
  have h_triple_zero : (∑ c : Fin n, (L j1 c * L j2 c) * e c) = 0 := by
    have : (fun c => (L j1 c * L j2 c) * e c) = fun c => e c * Matrix.fromRows B L (Sum.inr j1) c * Matrix.fromRows B L (Sum.inr j2) c := by
      funext c; simp; ring
    rw [this]
    exact triorthogonal_section_on_check_kernel_triple_span B L h_tri h_B e he (Sum.inr j1) (Sum.inr j2)
  rw [h_triple_zero, sub_zero]
  split_ifs with hj
  · subst hj
    have : (fun c => L j1 c * L j1 c) = fun c => L j1 c := by
      funext c
      exact triorthogonal_section_on_check_kernel_zmod2_sq (L j1 c)
    rw [this]
    exact h_L j1
  · have : (fun c => L j1 c * L j2 c) = fun c => Matrix.fromRows B L (Sum.inr j1) c * Matrix.fromRows B L (Sum.inr j2) c := by
      funext c; simp
    rw [this]
    apply h_orth (Sum.inr j1) (Sum.inr j2)
    intro h
    cases h
    exact hj rfl
