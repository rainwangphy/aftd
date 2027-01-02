import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GoodsCountsEfxPo

/-!
# goods_counts_efx_po_of_bivalued_prices

Topic: fair_division   Node: 1fc927d947c3

Provenance: helper lemma. IN-3834, OP-4779. For bivalued_binary_efx_po_polytime. Count-matrix adaptation of Lemma 2 and Proposition 3 of arXiv:2612.48002. The multiplicities, original scales, Boolean high flags and type prices are explicit.

Let x be complete for m. Let each row have positive scale a and values a times either 1 or r, with the high entries specified by the Boolean matrix b. For auxiliary high values 1 ≤ p ≤ r suppose each row with p < r receives strictly fewer than p low goods. Suppose the auxiliary value of every type is bounded above by a common type price P, with equality wherever x assigns a positive count. Assume each bundle has price at least z and every removal of one held item leaves price at most z. Then goods_counts_efx_po m v x holds.
-/

theorem goods_counts_efx_po_of_bivalued_prices {n k : ℕ}
    (m : Fin k → ℕ) (v : Fin n → Fin k → ℚ) (x : Fin n → Fin k → ℕ)
    (b : Fin n → Fin k → Bool) (a r p : Fin n → ℚ) (P : Fin k → ℚ) (z : ℚ)
    (hc : ∀ j, ∑ i, x i j = m j)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ r i)
    (hv : ∀ i j, v i j = a i * (if b i j then r i else 1))
    (he : ∀ i, p i < r i → ((∑ j, if b i j then 0 else x i j : ℕ) : ℚ) < p i)
    (hw : ∀ i j, (if b i j then p i else 1) ≤ P j)
    (ho : ∀ i j, 0 < x i j → (if b i j then p i else 1) = P j)
    (hz : ∀ i, z ≤ ∑ j, P j * (x i j : ℚ))
    (hd : ∀ i j, 0 < x i j → (∑ t, P t * (x i t : ℚ)) - P j ≤ z) :
    goods_counts_efx_po m v x := by
  let H (i : Fin n) (y : Fin k → ℕ) := ∑ j, if b i j then y j else 0
  let L (i : Fin n) (y : Fin k → ℕ) := ∑ j, if b i j then 0 else y j
  let V (i : Fin n) (y : Fin k → ℕ) := ∑ j, v i j * (y j : ℚ)
  let W (i : Fin n) (y : Fin k → ℕ) := ∑ j, (if b i j then p i else 1) * (y j : ℚ)
  let C (y : Fin k → ℕ) := ∑ j, P j * (y j : ℚ)
  have val (i y) : V i y = a i * (r i * (H i y : ℚ) + L i y) := by
    simp only [V,H,L,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hv]
    cases b i j <;> simp [mul_assoc]
  have aux (i y) : W i y = p i * (H i y : ℚ) + L i y := by
    simp only [W,H,L,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases b i j <;> simp
  have compareRow (i y) : (V i (x i) ≤ V i y → W i (x i) ≤ C y) ∧
      (V i (x i) < V i y → W i (x i) < C y) := by
    have ub : W i y ≤ C y := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hw i j) (Nat.cast_nonneg _)
    suffices (V i (x i) ≤ V i y → W i (x i) ≤ W i y) ∧
        (V i (x i) < V i y → W i (x i) < W i y) from
      ⟨fun h => (this.1 h).trans ub,fun h => (this.2 h).trans_le ub⟩
    rw [val,val,aux,aux,mul_le_mul_iff_right₀ (ha i),mul_lt_mul_iff_right₀ (ha i)]
    rcases (hp i).2.eq_or_lt with eq|lt
    · simp [eq]
    by_cases loss : H i y ≤ H i (x i)
    · have diff := mul_nonneg (sub_nonneg.mpr (hp i).2)
        (sub_nonneg.mpr (show (H i y : ℚ) ≤ H i (x i) by exact_mod_cast loss))
      constructor <;> intro h <;> linarith only [diff,h]
    have gap : (H i (x i) : ℚ) + 1 ≤ H i y := by exact_mod_cast Nat.lt_of_not_ge loss
    have ee : (L i (x i) : ℚ) < p i := he i lt
    have diff := mul_le_mul_of_nonneg_left gap (show 0 ≤ p i by linarith [(hp i).1])
    constructor <;> intro h <;> linarith only [diff,ee,Nat.cast_nonneg (α:=ℚ) (L i y)]
  have own (i) : W i (x i) = C (x i) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases Nat.eq_zero_or_pos (x i j) with e|e
    · simp [e]
    · rw [ho i j e]
  refine ⟨hc,?_,?_⟩
  · intro i h _ j hj
    let y := Function.update (x h) j (x h j - 1)
    have del (u : Fin k → ℚ) :
        (∑ t, u t * (y t : ℚ)) = (∑ t, u t * (x h t : ℚ)) - u j := by
      have unit : (∑ t, if t = j then u t else 0) = u j := by simp
      rw [eq_sub_iff_add_eq, ← unit, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases eq : t = j
      · subst t
        simp [y,Nat.cast_sub hj]
        ring
      · simp [y,eq]
    have a1 : C y ≤ z := (del P).trans_le (hd h j hj)
    have a2 : z ≤ W i (x i) := (own i).symm ▸ hz i
    change V i (x h) - v i j ≤ V i (x i)
    rw [show V i (x h) - v i j = V i y from (del (v i)).symm]
    exact le_of_not_gt fun h' => (compareRow i y).2 h' |>.not_ge (a1.trans a2)
  · rintro ⟨y,hy,weak,i,strict⟩
    have cost (u : Fin n → Fin k → ℕ) (hu : ∀ j, ∑ t, u t j = m j) :
        (∑ t, C (u t)) = ∑ j, P j * (m j : ℚ) := by
      unfold C
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← Nat.cast_sum,hu]
    have g : (∑ t, C (x t)) < ∑ t, C (y t) := by
      apply Finset.sum_lt_sum
      · intro t _
        rw [← own]
        exact (compareRow t (y t)).1 (weak t)
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [← own]
        exact (compareRow i (y i)).2 strict
    rw [cost _ hc,cost _ hy] at g
    exact lt_irrefl _ g
