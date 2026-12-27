import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_sparse_select

Topic: combinatorics   Node: e0f0773e0e61

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

From a grid of m by t positions with m at least 4(b+1)^2 and t positive, choose b positions in distinct rows so that no ordered selection of k of them with distinct indices belongs to a prescribed forbidden family of density at most 1/(2(b+1)^k).
-/

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_sparse_select {m t k b : ℕ} (ht : 0 < t) (hm : 4*(b+1)^2 ≤ m)
    (bad : Finset (Fin k → Fin m × Fin t)) (rare : 2*(b+1)^k * bad.card ≤ (m*t)^k) :
    ∃ x : Fin b → Fin m × Fin t, Function.Injective (fun i => (x i).1) ∧
      ∀ f : Fin k ↪ Fin b, (fun i => x (f i)) ∉ bad := by
  classical
  let X := (univ : Finset (Fin b → Fin m × Fin t))
  let Z := (univ : Finset (Fin k → Fin m × Fin t))
  have mpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have xcard : X.card = (m*t)^b := by
    simp only [X, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have zcard : Z.card = (m*t)^k := by
    simp only [Z, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have xp : 0 < X.card := by rw [xcard]; positivity
  have zp : 0 < Z.card := by rw [zcard]; positivity
  have bound {ι : Type} [Fintype ι] (E : ι → Finset (Fin b → Fin m × Fin t))
      (d a : ℕ) (h : ∀ i, (E i).card * d ≤ a) :
      (univ.biUnion E).card * d ≤ Fintype.card ι * a := by
    calc
      _ ≤ (∑ i, (E i).card) * d := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i, (E i).card * d := sum_mul _ _ _
      _ ≤ ∑ _i : ι, a := sum_le_sum fun i _ => h i
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  -- A collision lets us overwrite one first coordinate with an arbitrary label.
  let C := fun p : Fin b × Fin b =>
    X.filter fun x => p.1 ≠ p.2 ∧ (x p.1).1 = (x p.2).1
  have oneC (p : Fin b × Fin b) : (C p).card * m ≤ X.card := by
    let put : (Fin b → Fin m × Fin t) × Fin m → Fin b → Fin m × Fin t :=
      fun q i => if i = p.1 then (q.2, (q.1 i).2) else q.1 i
    have aux : (C p ×ˢ (univ : Finset (Fin m))).card ≤ X.card := by
      apply card_le_card_of_injOn put
      · intro q _
        exact mem_univ _
      · rintro ⟨x,a⟩ hx ⟨y,c⟩ hy eq
        have ex : p.1 ≠ p.2 ∧ (x p.1).1 = (x p.2).1 :=
          (mem_filter.mp (mem_product.mp hx).1).2
        have ey : p.1 ≠ p.2 ∧ (y p.1).1 = (y p.2).1 :=
          (mem_filter.mp (mem_product.mp hy).1).2
        have off (i : Fin b) (hi : i ≠ p.1) : x i = y i := by
          simpa only [put, if_neg hi] using congrFun eq i
        have atp : (a, (x p.1).2) = (c, (y p.1).2) := by
          simpa only [put, if_pos (Eq.refl p.1)] using congrFun eq p.1
        refine Prod.ext ?_ (congrArg Prod.fst atp)
        change x = y
        funext i
        by_cases hi : i = p.1
        · subst i
          exact Prod.ext (ex.2.trans ((congrArg Prod.fst (off p.2 ex.1.symm)).trans ey.2.symm))
            ((Prod.mk.inj atp).2)
        · exact off _ hi
    rwa [card_product, card_univ, Fintype.card_fin] at aux
  have smallC : 4 * (univ.biUnion C).card ≤ X.card := by
    have allC := bound C m X.card oneC
    rw [Fintype.card_prod, Fintype.card_fin] at allC
    have size : 4 * (b*b) ≤ m := le_trans (by nlinarith) hm
    apply Nat.le_of_mul_le_mul_right _ mpos
    calc
      _ = 4 * ((univ.biUnion C).card * m) := by rw [mul_assoc]
      _ ≤ 4 * ((b*b) * X.card) := Nat.mul_le_mul_left _ allC
      _ = X.card * (4 * (b*b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  -- Save the forbidden restriction, then write an arbitrary word on its positions.
  let D := fun f : Fin k ↪ Fin b => X.filter fun x => (fun i => x (f i)) ∈ bad
  have oneD (f : Fin k ↪ Fin b) : (D f).card * Z.card ≤ X.card * bad.card := by
    let put : (Fin b → Fin m × Fin t) × (Fin k → Fin m × Fin t) →
        (Fin b → Fin m × Fin t) × (Fin k → Fin m × Fin t) :=
      fun q => (Function.extend f q.2 q.1, fun i => q.1 (f i))
    rw [← card_product, ← card_product]
    apply card_le_card_of_injOn put
    · intro q hq
      exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp hq).1).2⟩
    · rintro ⟨x,a⟩ _ ⟨y,c⟩ _ eq
      have first : Function.extend f a x = Function.extend f c y := congrArg Prod.fst eq
      have second : (fun i => x (f i)) = (fun i => y (f i)) := congrArg Prod.snd eq
      apply Prod.ext
      · change x = y
        funext j
        by_cases hj : ∃ i, f i = j
        · obtain ⟨i,rfl⟩ := hj
          exact congrFun second i
        · simpa only [Function.extend_apply' a x j hj, Function.extend_apply' c y j hj] using congrFun first j
      · change a = c
        funext i
        simpa only [f.injective.extend_apply] using congrFun first (f i)
  have smallD : 2 * (univ.biUnion D).card ≤ X.card := by
    have allD := bound D Z.card (X.card * bad.card) oneD
    have count : Fintype.card (Fin k ↪ Fin b) ≤ (b+1)^k := by
      calc
        _ ≤ Fintype.card (Fin k → Fin b) :=
          Fintype.card_le_of_injective _ Function.Embedding.coe_injective
        _ = b^k := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) k
    apply Nat.le_of_mul_le_mul_right _ zp
    calc
      _ = 2 * ((univ.biUnion D).card * Z.card) := by rw [mul_assoc]
      _ ≤ 2 * ((b+1)^k * (X.card * bad.card)) :=
        Nat.mul_le_mul_left _ (allD.trans (Nat.mul_le_mul_right _ count))
      _ = X.card * (2 * (b+1)^k * bad.card) := by ring
      _ ≤ X.card * Z.card := Nat.mul_le_mul_left _ (rare.trans_eq zcard.symm)
  have small : (univ.biUnion C ∪ univ.biUnion D).card < X.card :=
    lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨x,hx,free⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    by_contra ne
    exact free (mem_union.mpr (Or.inl (mem_biUnion.mpr
      ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hx,ne,hij⟩⟩)))
  · intro f hf
    exact free (mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨f,mem_univ _,mem_filter.mpr ⟨hx,hf⟩⟩)))
